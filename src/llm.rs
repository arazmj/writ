//! The model engine: asks a language model for a function body.
//!
//! The model is treated as an untrusted oracle. It sees one function's spec
//! and returns text. That text is parsed as Writ, type-checked under the
//! rules for derived bodies (pure; only the listed helpers), and verified
//! against the spec. Rejections go back to the model as compiler feedback,
//! a bounded number of times. What survives is pinned in the lock file, so
//! the model is consulted once per spec and never again.

use crate::ast::*;
use crate::builtins::BUILTINS;
use crate::check::ModuleEnv;
use crate::driver::Rejection;
use crate::json::Json;
use crate::parser::{parse_body, parse_module};
use crate::printer::{body_pretty, fn_clauses};
use crate::spec::{helpers, law_text, laws_about, signature_text, type_def_text, types_involved};
use crate::verify::Checked;
use std::io::{Read, Write};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

pub struct Turn {
    pub from_model: bool,
    pub text: String,
}

pub struct Reply {
    pub text: String,
    pub tokens_in: u64,
    pub tokens_out: u64,
    /// True when the token counts are estimates rather than the provider's figures.
    pub estimated: bool,
}

/// Something that completes a conversation: a model behind an HTTP endpoint or a command.
pub trait Oracle {
    /// Recorded in the lock file next to the bodies this oracle produced.
    fn label(&self) -> String;
    fn complete(&mut self, system: &str, turns: &[Turn]) -> Result<Reply, String>;
}

/// What the model engine has cost so far.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Usage {
    pub calls: u32,
    pub tokens_in: u64,
    pub tokens_out: u64,
    pub estimated: bool,
}

/// Decides whether a body is acceptable: it must type-check as a derived body
/// and pass the spec. On success it returns the body as checked.
pub type Accept<'a> = dyn FnMut(&Expr) -> Result<(Expr, Checked), Rejection> + 'a;

pub struct Derived {
    pub body: Expr,
    pub checked: Checked,
    pub attempts: u32,
}

/// The fixed part of every prompt: the language in brief. It never varies, so
/// providers that cache prompt prefixes charge for it once.
pub fn system_prompt() -> String {
    let mut out = String::from(
        r#"You write function bodies in Writ, a small pure functional language. You are given a function's signature, intent and checks. Reply with the body only, in one ```writ code block, with no explanation.

A body is an expression, optionally preceded by `let` bindings, one per line. Writ is pure: there is no mutation, no loop, no `return` and no `null`. The function may call itself.

Syntax
  let x = expr                         bind a name; names cannot be reassigned
  { let y = f(x); y + 1 }              a block: bindings, then its value; a lambda or branch that uses `let` needs one
  if cond { a } else { b }             `else` is required; chain with `else if`
  match v { Some(x) => a, None => b }  patterns: Ctor(p, …), numbers, "text", true, false, name, _
  x => expr      (a, b) => expr        lambdas
  f(a, b)        x.f(a)                calls; `x.f(a)` means `f(x, a)`
  record.field                         field access: records and Pair only
  Name(field: value, …)                build a record; `Case(value, …)` builds an enum case
  record with (field: value)           copy of a record with fields replaced
  [a, b, c]      xs[i]                 list literal; indexing, which must be in range
  + - * / %   == != < <= > >=   && || !
  "text"                               double quotes; escapes \n \t \" \\; no interpolation

Types
  Int       64-bit; `/` truncates toward zero; overflow and division by zero are errors
  Float     finite; an integer literal is a Float where a Float is expected
  Bool, Text
  List<T>
  Option<T>      Some(x) or None
  Result<T, E>   Ok(x) or Err(e)
  Dict<K, V>
  Pair<A, B>     Pair(a, b), with .first and .second
  records and enums declared by the program, which may take type parameters: Tree<T>

A function may have type parameters, as in `fn first_or<T>(xs: List<T>, default: T) -> T`. A value whose type is a type parameter can be passed on, stored and compared with `==`, and nothing else.

There are no implicit conversions: use to_float, round, to_text. `+` adds numbers and joins two Texts or two Lists; `<` compares Int, Float and Text. Text is handled by character, and a character is a Text of length 1. A `match` must cover every case or end with `_ => …`.

Built-in functions
"#,
    );
    for b in BUILTINS.iter().filter(|b| b.effect.is_none()) {
        out.push_str(&format!("  {}: {} — {}\n", b.name, b.sigs.join("  |  "), b.doc));
    }
    out
}

/// The part of the prompt that describes one function.
pub fn user_prompt(env: &ModuleEnv, module: &Module, f: &FnDecl) -> String {
    let mut out = String::new();
    let types = types_involved(env, f);
    if !types.is_empty() {
        out.push_str("Types:\n");
        for name in &types {
            out.push_str(&format!("  {}\n", type_def_text(env, name)));
        }
        out.push('\n');
    }
    let helpers = helpers(env, f);
    if !helpers.is_empty() {
        out.push_str("Besides the built-ins you may call:\n");
        for h in &helpers {
            match module.find_fn(&h.name).and_then(|d| d.intent.as_deref()) {
                Some(intent) => out.push_str(&format!("  {} — {}\n", signature_text(h), intent)),
                None => out.push_str(&format!("  {}\n", signature_text(h))),
            }
        }
        out.push('\n');
    }
    out.push_str("Write the body of:\n\n");
    out.push_str(&signature_text(&env.fns[&f.name]));
    out.push('\n');
    for clause in fn_clauses(f) {
        if !clause.starts_with("calls ") {
            out.push_str(&format!("  {}\n", clause));
        }
    }
    let laws = laws_about(module, &f.name);
    if !laws.is_empty() {
        out.push_str("\nThese must hold for every input:\n");
        for law in laws {
            out.push_str(&format!("  {}\n", law_text(env, law)));
        }
    }
    out
}

/// Finds the code in a model's reply.
pub fn extract_body(reply: &str, fn_name: &str) -> String {
    let code = match reply.find("```") {
        Some(start) => {
            let after = &reply[start + 3..];
            // Skip a language tag such as `writ` on the fence line.
            let after = match after.find('\n') {
                Some(nl) if after[..nl].chars().all(|c| c.is_alphanumeric() || c == '_') => &after[nl + 1..],
                _ => after,
            };
            match after.find("```") {
                Some(end) => &after[..end],
                None => after,
            }
        }
        None => reply,
    };
    let code = code.trim();
    // A model that repeats the whole function has its body taken out.
    if code.starts_with("fn ") {
        if let Ok(module) = parse_module(code) {
            if let Some(body) = module.find_fn(fn_name).and_then(|f| f.body.as_ref()) {
                return body_pretty(body, 0);
            }
        }
    }
    code.to_string()
}

/// Asks the oracle for a body until one is accepted or the attempts run out.
pub fn derive(oracle: &mut dyn Oracle, env: &ModuleEnv, module: &Module, f: &FnDecl, max_attempts: u32, usage: &mut Usage, accept: &mut Accept) -> Result<Derived, String> {
    let system = system_prompt();
    let mut turns = vec![Turn { from_model: false, text: user_prompt(env, module, f) }];
    let mut last = String::new();
    for attempt in 1..=max_attempts {
        let reply = oracle.complete(&system, &turns)?;
        usage.calls += 1;
        usage.tokens_in += reply.tokens_in;
        usage.tokens_out += reply.tokens_out;
        usage.estimated |= reply.estimated;
        let source = extract_body(&reply.text, &f.name);
        let feedback = match parse_body(&source) {
            Err(d) => d.render(&source, "body"),
            Ok(body) => match accept(&body) {
                Ok((body, checked)) => return Ok(Derived { body, checked, attempts: attempt }),
                Err(rejection) => rejection.render(&source),
            },
        };
        last = feedback.trim_end().to_string();
        turns.push(Turn { from_model: true, text: reply.text });
        turns.push(Turn { from_model: false, text: format!("The compiler rejected that body:\n\n{}\n\nReply with a corrected body in one ```writ block.", last) });
    }
    let indented = last.lines().map(|l| format!("    {}", l)).collect::<Vec<_>>().join("\n");
    Err(format!("no acceptable body in {} attempt{}; the last one was rejected:\n{}", max_attempts, if max_attempts == 1 { "" } else { "s" }, indented))
}

fn estimate_tokens(text: &str) -> u64 {
    (text.len() as u64).div_ceil(4)
}

/// Stops a command and, where the system allows, everything it started: a
/// shell's children hold its pipes, and would keep a reader waiting.
fn stop(child: &mut Child) {
    #[cfg(unix)]
    {
        extern "C" {
            fn kill(pid: i32, signal: i32) -> i32;
        }
        // SAFETY: `kill` takes two integers and touches no memory of ours. The
        // child leads its own process group, so the negated id names that group.
        unsafe {
            kill(-(child.id() as i32), 9);
        }
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// Runs a command, feeding it `input`, and returns what it prints. The time
/// limit covers everything: the command, and whatever it leaves holding its output.
fn run(mut command: Command, input: &str, timeout: Duration) -> Result<String, String> {
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut command, 0);
    let mut child = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().map_err(|e| format!("could not be started: {}", e))?;
    let deadline = Instant::now() + timeout;
    // Feed and drain on separate threads so that a full pipe cannot stall the child.
    let mut stdin = child.stdin.take().expect("stdin is piped");
    let input = input.to_string();
    std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
    });
    let drain = |mut pipe: Box<dyn Read + Send>| {
        let (done, text) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let mut read = String::new();
            let _ = pipe.read_to_string(&mut read);
            let _ = done.send(read);
        });
        text
    };
    let stdout = drain(Box::new(child.stdout.take().expect("stdout is piped")));
    let stderr = drain(Box::new(child.stderr.take().expect("stderr is piped")));
    let left = || deadline.saturating_duration_since(Instant::now());
    let late = |child: &mut Child| {
        stop(child);
        Err(format!("did not finish within {} seconds", timeout.as_secs()))
    };
    let (Ok(stdout), Ok(stderr)) = (stdout.recv_timeout(left()), stderr.recv_timeout(left())) else { return late(&mut child) };
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if left().is_zero() => return late(&mut child),
            Ok(None) => std::thread::sleep(Duration::from_millis(20)),
            Err(e) => return Err(format!("could not be waited for: {}", e)),
        }
    };
    if !status.success() {
        let reason = stderr.trim().lines().last().unwrap_or("no error output").to_string();
        return Err(format!("failed ({}): {}", status, reason));
    }
    Ok(stdout)
}

/// The platform's shell, about to run `line`: `sh` where there is one, `cmd` on Windows.
fn shell(line: &str) -> Command {
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        // With /S, cmd drops the outer pair of quotes and takes the rest of the line as it is.
        let mut command = Command::new("cmd");
        command.args(["/D", "/S", "/C"]).raw_arg(format!("\"{}\"", line));
        command
    }
    #[cfg(not(windows))]
    {
        let mut command = Command::new("sh");
        command.arg("-c").arg(line);
        command
    }
}

/// A model reached through a command that reads a prompt on standard input
/// and prints the reply, e.g. a vendor's command-line client.
pub struct CommandOracle {
    pub command: String,
    pub label: String,
    pub timeout: Duration,
}

impl Oracle for CommandOracle {
    fn label(&self) -> String {
        self.label.clone()
    }

    fn complete(&mut self, system: &str, turns: &[Turn]) -> Result<Reply, String> {
        let mut prompt = format!("{}\n# Task\n\n", system);
        for (i, turn) in turns.iter().enumerate() {
            match (i, turn.from_model) {
                (0, _) => {}
                (_, true) => prompt.push_str("\n# Your previous answer\n\n"),
                (_, false) => prompt.push_str("\n# Compiler feedback\n\n"),
            }
            prompt.push_str(turn.text.trim_end());
            prompt.push('\n');
        }
        let text = run(shell(&self.command), &prompt, self.timeout).map_err(|e| format!("the command `{}` {}", self.command, e))?;
        Ok(Reply { tokens_in: estimate_tokens(&prompt), tokens_out: estimate_tokens(&text), text, estimated: true })
    }
}

/// A model behind an OpenAI-compatible chat completions endpoint, reached with `curl`.
pub struct HttpOracle {
    pub url: String,
    pub model: String,
    pub key: Option<String>,
    /// Extra request fields, as a JSON object. Defaults to deterministic sampling.
    pub params: Json,
    pub timeout: Duration,
}

impl Oracle for HttpOracle {
    fn label(&self) -> String {
        self.model.clone()
    }

    fn complete(&mut self, system: &str, turns: &[Turn]) -> Result<Reply, String> {
        let message = |role: &str, text: &str| Json::Obj(vec![("role".to_string(), Json::Str(role.to_string())), ("content".to_string(), Json::Str(text.to_string()))]);
        let mut messages = vec![message("system", system)];
        messages.extend(turns.iter().map(|t| message(if t.from_model { "assistant" } else { "user" }, &t.text)));
        let mut fields = vec![("model".to_string(), Json::Str(self.model.clone())), ("messages".to_string(), Json::Arr(messages))];
        if let Json::Obj(extra) = &self.params {
            fields.extend(extra.iter().cloned());
        }
        let body = Json::Obj(fields).render();

        // The request goes to curl as a config file on standard input, which
        // keeps the key out of the process list.
        let escape = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
        let mut config = format!("url = \"{}\"\nrequest = \"POST\"\nheader = \"Content-Type: application/json\"\n", escape(&self.url));
        if let Some(key) = &self.key {
            config.push_str(&format!("header = \"Authorization: Bearer {}\"\n", escape(key)));
        }
        config.push_str(&format!("data-binary = \"{}\"\n", escape(&body)));
        let mut command = Command::new("curl");
        command.args(["--silent", "--show-error", "--max-time", &self.timeout.as_secs().to_string(), "--config", "-"]);
        let text = run(command, &config, self.timeout + Duration::from_secs(5)).map_err(|e| format!("curl {}", e))?;

        let snippet: String = text.chars().take(200).collect();
        let json = Json::parse(&text).map_err(|_| format!("{} did not answer with JSON: {}", self.url, snippet))?;
        if let Some(error) = json.get("error") {
            let reason = error.get("message").and_then(Json::as_str).map(str::to_string).unwrap_or_else(|| error.render());
            return Err(format!("{} answered with an error: {}", self.url, reason));
        }
        let content = json.get("choices").and_then(|c| c.at(0)).and_then(|c| c.get("message")).and_then(|m| m.get("content"));
        let text = match content {
            Some(Json::Str(s)) => s.clone(),
            // Some providers return the content as a list of parts.
            Some(Json::Arr(parts)) => parts.iter().filter_map(|p| p.get("text").and_then(Json::as_str)).collect::<Vec<_>>().join(""),
            _ => return Err(format!("{} answered without a message: {}", self.url, snippet)),
        };
        let usage = |field: &str| json.get("usage").and_then(|u| u.get(field)).and_then(Json::as_u64);
        match (usage("prompt_tokens"), usage("completion_tokens")) {
            (Some(tokens_in), Some(tokens_out)) => Ok(Reply { text, tokens_in, tokens_out, estimated: false }),
            _ => Ok(Reply { tokens_in: estimate_tokens(&body), tokens_out: estimate_tokens(&text), text, estimated: true }),
        }
    }
}

/// Replies fixed in advance, for tests and demonstrations.
#[derive(Default)]
pub struct ScriptedOracle {
    pub replies: std::collections::VecDeque<String>,
    /// Every prompt the oracle was asked, flattened.
    pub asked: std::rc::Rc<std::cell::RefCell<Vec<String>>>,
}

impl Oracle for ScriptedOracle {
    fn label(&self) -> String {
        "scripted".to_string()
    }

    fn complete(&mut self, system: &str, turns: &[Turn]) -> Result<Reply, String> {
        let prompt = format!("{}\n{}", system, turns.iter().map(|t| t.text.as_str()).collect::<Vec<_>>().join("\n"));
        let tokens_in = estimate_tokens(&prompt);
        self.asked.borrow_mut().push(prompt);
        match self.replies.pop_front() {
            Some(text) => Ok(Reply { tokens_in, tokens_out: estimate_tokens(&text), text, estimated: true }),
            None => Err("the scripted oracle has no replies left".to_string()),
        }
    }
}

pub const CONFIG_HELP: &str = "the model engine is not configured; set either
  WRIT_LLM_CMD    a command that reads a prompt on standard input and prints the reply, or
  WRIT_LLM_URL    an OpenAI-compatible chat completions endpoint, with
  WRIT_LLM_MODEL  the model to ask and
  WRIT_LLM_KEY    the API key, if the endpoint needs one";

/// Builds the oracle described by the `WRIT_LLM_*` environment variables.
pub fn from_env() -> Result<Box<dyn Oracle>, String> {
    let var = |name: &str| std::env::var(name).ok().filter(|v| !v.trim().is_empty());
    let timeout = Duration::from_secs(var("WRIT_LLM_TIMEOUT").and_then(|t| t.parse().ok()).unwrap_or(120));
    if let Some(command) = var("WRIT_LLM_CMD") {
        let label = var("WRIT_LLM_MODEL").unwrap_or_else(|| "command".to_string());
        return Ok(Box::new(CommandOracle { command, label, timeout }));
    }
    let (Some(url), Some(model)) = (var("WRIT_LLM_URL"), var("WRIT_LLM_MODEL")) else {
        return Err(CONFIG_HELP.to_string());
    };
    // Both end up in a configuration file for curl, one setting per line.
    if [Some(&url), var("WRIT_LLM_KEY").as_ref()].into_iter().flatten().any(|v| v.chars().any(char::is_control)) {
        return Err("WRIT_LLM_URL and WRIT_LLM_KEY must not contain line breaks or other control characters".to_string());
    }
    let params = match var("WRIT_LLM_PARAMS") {
        Some(text) => match Json::parse(&text) {
            Ok(json @ Json::Obj(_)) => json,
            _ => return Err("WRIT_LLM_PARAMS must be a JSON object, such as {\"temperature\": 0}".to_string()),
        },
        None => Json::Obj(vec![("temperature".to_string(), Json::Num(0.0)), ("seed".to_string(), Json::Num(0.0))]),
    };
    Ok(Box::new(HttpOracle { url, model, key: var("WRIT_LLM_KEY"), params, timeout }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_the_code_in_a_reply() {
        assert_eq!(extract_body("```writ\nx + 1\n```", "f"), "x + 1");
        assert_eq!(extract_body("Here you go:\n```\nlet y = x\ny + 1\n```\nHope it helps!", "f"), "let y = x\ny + 1");
        assert_eq!(extract_body("x + 1", "f"), "x + 1");
        assert_eq!(extract_body("```x + 1```", "f"), "x + 1");
        assert_eq!(extract_body("```writ\nfn f(x: Int) -> Int {\n  let y = x\n  y + 1\n}\n```", "f"), "let y = x\ny + 1");
        assert_eq!(extract_body("```writ\nx + 1", "f"), "x + 1");
    }

    #[test]
    fn the_system_prompt_documents_every_pure_builtin() {
        let prompt = system_prompt();
        for b in BUILTINS {
            assert_eq!(prompt.contains(&format!("\n  {}: ", b.name)), b.effect.is_none(), "{}", b.name);
        }
        assert!(prompt.len() < 12_000, "the fixed prompt has grown to {} bytes", prompt.len());
    }

    #[test]
    fn a_command_can_serve_as_the_model() {
        // The same three commands, in the words of each platform's shell.
        let (answers, fails, sleeps) = if cfg!(windows) {
            ("echo x * 2", "echo nope 1>&2 & exit /b 3", "ping -n 6 127.0.0.1 >NUL")
        } else {
            ("cat >/dev/null; printf '```writ\\nx * 2\\n```'", "echo nope >&2; exit 3", "sleep 5")
        };
        let oracle = |command: &str, millis: u64| CommandOracle { command: command.to_string(), label: "x".to_string(), timeout: Duration::from_millis(millis) };
        let reply = oracle(answers, 10_000).complete("system", &[Turn { from_model: false, text: "task".to_string() }]).unwrap();
        assert_eq!(extract_body(&reply.text, "f"), "x * 2");
        assert!(reply.estimated && reply.tokens_in > 0);
        let err = oracle(fails, 10_000).complete("s", &[]).err().unwrap();
        assert!(err.contains("failed") && err.contains("nope"), "{err}");
        assert!(oracle(sleeps, 200).complete("s", &[]).err().unwrap().contains("did not finish"));
        // The limit also holds when the command exits and leaves something holding its output.
        #[cfg(unix)]
        {
            let started = Instant::now();
            assert!(oracle("sleep 5 & echo done", 300).complete("s", &[]).err().unwrap().contains("did not finish"));
            assert!(started.elapsed() < Duration::from_secs(3), "{:?}", started.elapsed());
        }
    }
}
