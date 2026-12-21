//! The build pipeline: parse, check, derive, verify.
//!
//! A build is a function of the source and the lock file. With a lock that is
//! up to date, a build derives nothing and consults no engine: it re-checks
//! the pinned bodies against the spec and reports. Bodies are derived only for
//! functions whose spec has no pinned body, and only when the build is not
//! frozen.
//!
//! A program of several files is built as a whole. Each file has a lock file
//! of its own, which holds the bodies of the functions that file declares, and
//! holds the same ones whichever program the file is built in.

use crate::ast::*;
use crate::check::{check_body, check_expr, check_module, ModuleEnv};
use crate::diag::{render_all, Diag, Span};
use crate::interp::{Host, Interp, Program};
use crate::lexer::{lex, Tok};
use crate::llm::{self, Oracle, Usage};
use crate::load::{in_memory, load, Read, Sources};
use crate::lock::{Entry, Lock};
use crate::parser::{normalize_body, parse_expr};
use crate::printer::{body_pretty, expr_flat, fn_clauses, fn_signature, import_decl, law_clauses, law_signature, type_decl};
use crate::search::{self, Budget, Searcher, Step};
use crate::spec::spec_of;
use crate::value::{Env, Value};
use crate::verify::{call_text, valid_inputs, verify_fn, verify_law, Checked, Failure, Limits};
use std::collections::{BTreeMap, BTreeSet};

pub struct Options {
    /// Derive nothing: a missing or outdated body is an error.
    pub frozen: bool,
    /// Build a second time from nothing and insist that the search engine
    /// arrives at the bodies the lock credits it with.
    pub reproduce: bool,
    /// Derive the search engine's bodies again, whatever the lock holds.
    pub fresh: bool,
    /// Accept a body even when the spec leaves a choice between bodies that
    /// behave differently; report the choice as a warning instead of an error.
    pub loose: bool,
    pub limits: Limits,
    pub budget: Budget,
    /// The model engine, when enabled.
    pub llm: Option<Box<dyn Oracle>>,
    pub llm_attempts: u32,
}

impl Default for Options {
    fn default() -> Options {
        Options { frozen: false, reproduce: false, fresh: false, loose: false, limits: Limits::default(), budget: Budget::default(), llm: None, llm_attempts: 3 }
    }
}

/// A coarse picture of values: the side of zero, empty or not, the variant.
fn shape(values: &[Value]) -> String {
    fn one(v: &Value) -> String {
        let sign = |positive: bool, zero: bool| {
            if zero {
                "0"
            } else if positive {
                "+"
            } else {
                "-"
            }
        };
        match v {
            Value::Int(n) => sign(*n > 0, *n == 0).to_string(),
            Value::Float(x) => sign(*x > 0.0, *x == 0.0).to_string(),
            Value::Text(s) => (if s.is_empty() { "\"\"" } else { "\"…\"" }).to_string(),
            Value::List(items) => format!("[{}]", items.iter().map(one).collect::<BTreeSet<_>>().into_iter().collect::<Vec<_>>().join(" ")),
            Value::Dict(d) => (if d.is_empty() { "{}" } else { "{…}" }).to_string(),
            Value::Data(d) => format!("{}({})", d.ctor.name, shape(&d.fields)),
            other => other.literal(),
        }
    }
    values.iter().map(one).collect::<Vec<_>>().join(" ")
}

/// How many neighbours of a derived body are tried against its spec.
const MAX_NEIGHBOURS: usize = 40;

/// Where the body of a function came from in this build.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Origin {
    Written,
    /// The lock held a body for exactly this spec.
    Locked,
    /// Only the checks changed, and the pinned body passes the new ones.
    Kept,
    /// Derived in this build.
    Derived,
}

/// How a law fared.
#[derive(Clone, Debug, PartialEq)]
pub struct LawReport {
    pub name: String,
    /// The file that declares it, as an index into the files of the program.
    pub file: usize,
    /// The inputs it was checked on.
    pub cases: usize,
    /// True when those are all the inputs there are.
    pub all: bool,
}

#[derive(Clone, Debug)]
pub struct FnReport {
    pub name: String,
    /// The file that declares it, as an index into the files of the program.
    pub file: usize,
    pub origin: Origin,
    /// The engine that produced the body; empty for written functions.
    pub engine: String,
    /// The body on one line; empty for written functions.
    pub body: String,
    pub checked: Checked,
    /// Why the body had to be derived again, if it was.
    pub notes: Vec<String>,
    /// For a newly derived body: what it does on inputs the spec does not
    /// mention, so that a wrong generalisation is easy to spot.
    pub samples: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    /// The files of the program, the root first.
    pub files: Vec<String>,
    pub fns: Vec<FnReport>,
    /// Each law and the number of inputs it was checked on.
    pub laws: Vec<LawReport>,
    pub warnings: Vec<String>,
    /// Candidates the search engine evaluated.
    pub searched: u64,
    pub llm: Usage,
}

/// The lock of one file of a program.
#[derive(Debug)]
pub struct FileLock {
    /// The path of the file whose derived bodies these are.
    pub path: String,
    pub lock: Lock,
    /// The text of its lock file as the build found it.
    pub before: Option<String>,
}

pub struct Built {
    pub module: Module,
    pub env: ModuleEnv,
    pub program: Program,
    /// Every derived body of the program.
    pub lock: Lock,
    /// The same bodies, file by file.
    pub locks: Vec<FileLock>,
    pub report: Report,
    pub sources: Sources,
}

/// A build that did not succeed.
#[derive(Debug)]
pub struct BuildError {
    /// What is wrong, rendered for the terminal.
    pub message: String,
    /// The bodies that are verified and worth keeping all the same: what was
    /// derived before the failure, plus the pinned bodies the build never got
    /// to. Empty when the build stopped before it derived anything.
    pub locks: Vec<FileLock>,
}

impl BuildError {
    fn plain(message: String) -> BuildError {
        BuildError { message, locks: Vec::new() }
    }
}

/// The derived bodies of each file of a program, as its lock file is to hold them.
fn file_locks(sources: &Sources, module: &Module, lock: &Lock) -> Vec<FileLock> {
    let home = |entry: &Entry| module.find_fn(&entry.name).map(|f| module.file_of(f.name_span));
    let of_file = |index: usize| Lock { entries: lock.entries.iter().filter(|entry| home(entry) == Some(index)).cloned().collect() };
    sources.files.iter().enumerate().map(|(index, file)| FileLock { path: file.path.clone(), lock: of_file(index), before: file.lock.clone() }).collect()
}

impl std::fmt::Display for BuildError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

/// Why a candidate body was turned down.
#[derive(Debug)]
pub enum Rejection {
    /// It does not type-check as a derived body.
    Ill(Vec<Diag>),
    /// It type-checks but fails the spec.
    Fails(Failure),
}

impl Rejection {
    /// The full explanation, with source excerpts from `body_source`.
    pub fn render(&self, body_source: &str) -> String {
        match self {
            Rejection::Ill(diags) => diags.iter().take(3).map(|d| d.render(body_source, "body")).collect::<Vec<_>>().join("\n"),
            Rejection::Fails(failure) => failure.render(),
        }
    }

    pub fn summary(&self) -> String {
        match self {
            Rejection::Ill(diags) => diags.first().map(|d| d.msg.clone()).unwrap_or_default(),
            Rejection::Fails(failure) => failure.render().replace("\n    ", "; "),
        }
    }
}

/// Installs `body` as the body of `f` if it is a legal derived body that
/// passes the spec: the function's own clauses, and every law in `laws`. On
/// rejection the function is left without a body.
fn try_body(env: &ModuleEnv, program: &mut Program, f: &FnDecl, allowed: &BTreeSet<String>, laws: &[&LawDecl], body: &Expr, limits: Limits) -> Result<(Expr, Checked), Rejection> {
    let mut body = normalize_body(body.clone());
    let checked = check_body(env, &env.fns[&f.name], &mut body, Some(allowed));
    if !checked.errors.is_empty() {
        return Err(Rejection::Ill(checked.errors));
    }
    program.set_body(&f.name, Some(body.clone()));
    let verified = verify_fn(env, program, f, limits).and_then(|checked| {
        for law in laws {
            // The failing input belongs to the law, not to the function.
            verify_law(env, program, law, limits).map_err(|failure| Failure { input: None, ..failure })?;
        }
        Ok(checked)
    });
    match verified {
        Ok(checked) => Ok((body, checked)),
        Err(failure) => {
            program.set_body(&f.name, None);
            Err(Rejection::Fails(failure))
        }
    }
}

/// For each function, the functions its body and clauses refer to.
pub(crate) fn references(module: &Module, env: &ModuleEnv) -> BTreeMap<String, BTreeSet<String>> {
    module.fns().map(|f| (f.name.clone(), f.references().into_iter().filter(|n| env.fns.contains_key(n)).collect())).collect()
}

/// Everything reachable from the given functions, themselves included.
fn reach(refs: &BTreeMap<String, BTreeSet<String>>, from: impl IntoIterator<Item = String>) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut todo: Vec<String> = from.into_iter().collect();
    while let Some(name) = todo.pop() {
        if seen.insert(name.clone()) {
            todo.extend(refs.get(&name).into_iter().flatten().cloned());
        }
    }
    seen
}

/// The derived functions, each after the derived functions it depends on.
fn derivation_order(module: &Module, refs: &BTreeMap<String, BTreeSet<String>>) -> Result<Vec<String>, Diag> {
    let mut derived: Vec<&FnDecl> = module.fns().filter(|f| f.is_derived()).collect();
    // Where nothing else decides, functions go in the order they are declared
    // in. Between files that must not be the order the files were read in,
    // which the root decides: a file is placed by the first function it declares.
    let first_of = |f: &&FnDecl| module.fns().find(|g| module.file_of(g.name_span) == module.file_of(f.name_span)).map(|g| g.name.as_str());
    derived.sort_by_key(first_of);
    let needs = |f: &FnDecl| -> Vec<String> {
        let reachable = reach(refs, refs[&f.name].iter().cloned());
        derived.iter().map(|d| d.name.clone()).filter(|d| *d != f.name && reachable.contains(d)).collect()
    };
    let mut order: Vec<String> = Vec::new();
    while order.len() < derived.len() {
        match derived.iter().find(|f| !order.contains(&f.name) && needs(f).iter().all(|d| order.contains(d))) {
            Some(f) => order.push(f.name.clone()),
            None => {
                let stuck: Vec<&FnDecl> = derived.iter().filter(|f| !order.contains(&f.name)).copied().collect();
                let names = stuck.iter().map(|f| format!("`{}`", f.name)).collect::<Vec<_>>().join(", ");
                return Err(Diag::new(stuck[0].name_span, format!("these functions can only be derived from one another: {}", names)).note("write the body of one of them"));
            }
        }
    }
    Ok(order)
}

/// Bodies one small step away from `body`: a number moved by one, or a
/// comparison turned strict or lax. A spec that such a body satisfies as well
/// does not say where a boundary lies.
fn neighbours(body: &Expr) -> Vec<(Expr, String)> {
    let text = expr_flat(body);
    let mut out = Vec::new();
    for token in lex(&text).unwrap_or_default() {
        let instead: Vec<String> = match token.tok {
            Tok::Int(n) => vec![(n as u128 + 1).to_string(), n.checked_sub(1).map_or("-1".to_string(), |m| m.to_string())],
            Tok::Lt => vec!["<=".to_string()],
            Tok::Le => vec!["<".to_string()],
            Tok::Gt => vec![">=".to_string()],
            Tok::Ge => vec![">".to_string()],
            _ => continue,
        };
        let (start, end) = (token.span.start as usize, token.span.end as usize);
        for new in instead {
            if let Ok(other) = parse_expr(&format!("{}{}{}", &text[..start], new, &text[end..])) {
                out.push((other, format!("`{}` changed to `{}`", &text[start..end], new)));
            }
        }
    }
    out
}

/// Another body that passes every check, and an input on which the two
/// return different results.
struct Rival {
    body: Expr,
    witness: Vec<Value>,
    first: Value,
    second: Value,
}

/// What the search engine came up with.
struct Found {
    body: Expr,
    checked: Checked,
    /// Another body of about the same cost that fits the spec but behaves differently.
    rival: Option<Rival>,
}

/// Where two bodies that both pass the checks part ways, and how to say which
/// is meant. `which` names the two.
fn settle(f: &FnDecl, rival: &Rival, which: [&str; 2]) -> Vec<String> {
    let call = call_text(&f.name, &rival.witness);
    let example = |result: &Value| match result {
        Value::Bool(true) => format!("    example {}", call),
        Value::Bool(false) => format!("    example !{}", call),
        other => format!("    example {} == {}", call, other.literal()),
    };
    vec![
        format!("they differ on {}: {} {}, {} {}", call, rival.first.literal(), which[0], rival.second.literal(), which[1]),
        "say which is meant by adding one of:".to_string(),
        example(&rival.first),
        example(&rival.second),
    ]
}

/// Explains a spec that two different bodies satisfy, and how to settle it.
fn dilemma(f: &FnDecl, body: &Expr, rival: &Rival) -> Vec<String> {
    let bodies = ["two bodies of similar simplicity fit it:".to_string(), format!("    {}", expr_flat(body.peel())), format!("    {}", expr_flat(rival.body.peel()))];
    bodies.into_iter().chain(settle(f, rival, ["with the first", "with the second"])).collect()
}

/// What a function that needs a body does while a law about it still waits
/// for another function to have one.
#[derive(Clone, Copy, PartialEq)]
enum Wait {
    /// It waits: the law may turn down the body its other checks settle on.
    Always,
    /// It waits if its other checks leave its body open, and goes ahead if
    /// they settle it. This is how two functions that a law ties to each
    /// other get started: the one that is settled without the law goes first.
    IfOpen,
    /// It goes ahead on the checks there are.
    Never,
}

struct Build<'a> {
    sources: &'a Sources,
    env: &'a ModuleEnv,
    module: &'a Module,
    refs: &'a BTreeMap<String, BTreeSet<String>>,
    opts: &'a mut Options,
    report: Report,
}

impl<'a> Build<'a> {
    fn error(&self, span: Span, headline: String, notes: Vec<String>) -> String {
        self.sources.render(&Diag { span, msg: headline, notes })
    }

    fn failure(&self, fallback: Span, failure: &Failure) -> String {
        self.error(failure.span.unwrap_or(fallback), failure.headline.clone(), failure.details.clone())
    }

    /// The laws a body for `f` can be held to right now: those that mention
    /// `f` and nothing that is still waiting for a body of its own.
    fn laws_for(&self, program: &Program, f: &FnDecl) -> Vec<&'a LawDecl> {
        let module: &'a Module = self.module;
        let ready = |law: &&LawDecl| {
            let mentioned = law.references().into_iter().filter(|n| self.env.fns.contains_key(n));
            reach(self.refs, mentioned).iter().all(|n| *n == f.name || program.fns.get(n).is_some_and(|d| d.body.is_some()))
        };
        crate::spec::laws_about(module, &f.name).into_iter().filter(ready).collect()
    }

    /// Runs the search engine on `f`. On success the body is installed.
    fn search(&mut self, program: &mut Program, f: &FnDecl, allowed: &BTreeSet<String>, laws: &[&LawDecl]) -> Result<Found, String> {
        let mut searcher = Searcher::new(self.env, program, f, self.opts.limits, self.opts.budget);
        let mut closest: Option<Rejection> = None;
        let found = loop {
            match searcher.next(program) {
                Step::Candidate(candidate) => match try_body(self.env, program, f, allowed, laws, &candidate, self.opts.limits) {
                    Ok(accepted) => break Ok(accepted),
                    Err(rejection) => {
                        let counterexample = match &rejection {
                            Rejection::Fails(failure) => failure.input.clone(),
                            Rejection::Ill(_) => None,
                        };
                        searcher.reject(program, &candidate, counterexample);
                        closest = Some(rejection);
                    }
                },
                Step::Done(why) => break Err(why),
            }
        };
        let result = match found {
            Ok((body, checked)) => {
                // Does another body of about this cost fit the spec yet behave differently?
                let mut rival = None;
                for _ in 0..3 {
                    let Some(other) = searcher.alternative(program) else { break };
                    if let Ok((checked_other, _)) = try_body(self.env, program, f, allowed, laws, &other.body, self.opts.limits) {
                        rival = self.tell_apart(program, f, &body, &checked_other, Some(other.input)).map(|rival| Rival { body: other.body, ..rival });
                        if rival.is_some() {
                            break;
                        }
                    }
                }
                // Or one that differs only in where it draws a line?
                let rival = rival.or_else(|| self.neighbour(program, f, allowed, laws, &body).map(|(other, _)| other));
                program.set_body(&f.name, Some(body.clone()));
                Ok(Found { body, checked, rival })
            }
            Err(why) => Err(match closest {
                Some(rejection) => format!("{}; the last candidate failed: {}", why, rejection.summary()),
                None => why,
            }),
        };
        self.report.searched += searcher.evals();
        result
    }

    /// An input the function accepts on which two bodies for it, both checked,
    /// return different results. The input the search engine pointed at is
    /// tried first; after it, the shortest of the generated ones to read.
    fn tell_apart(&self, program: &mut Program, f: &FnDecl, body: &Expr, other: &Expr, hint: Option<Vec<Value>>) -> Option<Rival> {
        let limits = self.opts.limits;
        program.set_body(&f.name, Some(body.clone()));
        let hinted = hint.is_some();
        let inputs: Vec<Vec<Value>> = hint.into_iter().chain(valid_inputs(self.env, program, f, limits)).collect();
        let results = |program: &Program| -> Vec<Option<Value>> {
            let mut it = Interp::new(program);
            let mut run = |args: &Vec<Value>| {
                it.set_fuel(limits.fuel);
                it.call_fn(&f.name, args.clone()).ok()
            };
            inputs.iter().map(&mut run).collect()
        };
        let first = results(program);
        program.set_body(&f.name, Some(other.clone()));
        let second = results(program);
        let differs = |i: &usize| first[*i].is_some() && second[*i].is_some() && first[*i] != second[*i];
        let at = if hinted && differs(&0) { Some(0) } else { (0..inputs.len()).filter(differs).min_by_key(|i| call_text(&f.name, &inputs[*i]).len()) }?;
        Some(Rival { body: other.clone(), witness: inputs[at].clone(), first: first[at].clone()?, second: second[at].clone()? })
    }

    /// A neighbour of `body` that passes every check and yet returns something
    /// else for an input the function accepts, and what sets it apart.
    fn neighbour(&self, program: &mut Program, f: &FnDecl, allowed: &BTreeSet<String>, laws: &[&LawDecl], body: &Expr) -> Option<(Rival, String)> {
        for (other, change) in neighbours(body).into_iter().take(MAX_NEIGHBOURS) {
            let Ok((checked_other, _)) = try_body(self.env, program, f, allowed, laws, &other, self.opts.limits) else { continue };
            if let Some(rival) = self.tell_apart(program, f, body, &checked_other, None) {
                return Some((Rival { body: other, ..rival }, change));
            }
        }
        None
    }

    /// Gives `f` a body: the pinned one if it is still good, a new one otherwise.
    /// `None` puts the function off: it needs a new body, and a law about it
    /// is still waiting for another function to have one.
    fn derive(&mut self, program: &mut Program, f: &FnDecl, pinned: Option<&Entry>, wait: Wait) -> Result<Option<(Entry, FnReport)>, String> {
        let laws = self.laws_for(program, f);
        let laws = laws.as_slice();
        let spec = spec_of(self.env, self.module, f);
        let allowed: BTreeSet<String> = f.calls.iter().map(|(n, _)| n.clone()).chain([f.name.clone()]).collect();
        let limits = self.opts.limits;
        let entry = |engine: &str, body: &Expr| Entry { name: f.name.clone(), engine: engine.to_string(), spec: spec.spec.clone(), ask: spec.ask.clone(), body: body.clone() };
        let report = |origin: Origin, engine: &str, body: &Expr, checked: Checked, notes: Vec<String>| FnReport {
            name: f.name.clone(),
            file: self.module.file_of(f.name_span),
            origin,
            engine: engine.to_string(),
            body: expr_flat(body.peel()),
            checked,
            notes,
            samples: Vec::new(),
        };
        let rebuild = "run `writ build` to derive it again".to_string();
        let mut notes = Vec::new();
        // With no example and no generated input the function accepts, any body would pass.
        if f.examples.is_empty() && valid_inputs(self.env, program, f, limits).is_empty() {
            let why = "it has no `example`, and none of the generated inputs satisfies its `requires`".to_string();
            return Err(self.error(f.name_span, format!("`{}` has nothing to check a body against", f.name), vec![why, "add an `example`".to_string()]));
        }

        if let Some(old) = pinned {
            if old.spec == spec.spec {
                match try_body(self.env, program, f, &allowed, laws, &old.body, limits) {
                    Ok((body, checked)) => return Ok(Some((entry(&old.engine, &body), report(Origin::Locked, &old.engine, &body, checked, notes)))),
                    Err(rejection) if self.opts.frozen => {
                        return Err(self.error(f.name_span, format!("the pinned body of `{}` no longer passes its spec", f.name), vec![rejection.summary(), rebuild]));
                    }
                    Err(rejection) => notes.push(format!("the pinned body no longer passes: {}", rejection.summary())),
                }
            } else if self.opts.frozen {
                let what = "its clauses, a law about it, or a function they run on changed since".to_string();
                return Err(self.error(f.name_span, format!("the pinned body of `{}` was derived for a different spec", f.name), vec![what, rebuild]));
            } else if old.ask == spec.ask && !search::is_search(&old.engine) {
                // Only checks changed. A model's answer that still passes is kept:
                // tightening a spec should not change behaviour it already had.
                match try_body(self.env, program, f, &allowed, laws, &old.body, limits) {
                    Ok((body, checked)) => return Ok(Some((entry(&old.engine, &body), report(Origin::Kept, &old.engine, &body, checked, notes)))),
                    Err(rejection) => notes.push(format!("the pinned body fails the new checks: {}", rejection.summary())),
                }
            } else {
                notes.push("the spec changed".to_string());
            }
        } else if self.opts.frozen {
            return Err(self.error(f.name_span, format!("`{}` has no body in the lock file", f.name), vec!["run `writ build` to derive one".to_string()]));
        }

        // A law about `f` that still waits for another function is a check that
        // a body has yet to pass. It may turn down the very body the other
        // checks settle on, so `f` waits for it while waiting can help.
        let law_waits = crate::spec::laws_about(self.module, &f.name).len() > laws.len();
        if law_waits && wait == Wait::Always {
            return Ok(None);
        }
        let mut tried = Vec::new();
        // Set when search found a body but the spec leaves the choice open.
        let mut open: Option<(Found, Vec<String>)> = None;
        let found = self.search(program, f, &allowed, laws);
        if law_waits && wait == Wait::IfOpen && !matches!(&found, Ok(found) if found.rival.is_none()) {
            program.set_body(&f.name, None);
            return Ok(None);
        }
        match found {
            Ok(found) => {
                let unsettled = found.rival.as_ref().map(|rival| dilemma(f, &found.body, rival));
                match unsettled {
                    // With a model at hand, the intent can settle what the checks leave open.
                    Some(lines) if !self.opts.loose => open = Some((found, lines)),
                    unsettled => {
                        if let Some(lines) = unsettled {
                            self.report.warnings.push(format!("the spec of `{}` does not pin down its behaviour; taking the first body\n  {}", f.name, lines.join("\n  ")));
                        }
                        self.note_unused_helpers(f, &found.body);
                        let samples = self.samples(program, f);
                        return Ok(Some((entry(search::ENGINE, &found.body), FnReport { samples, ..report(Origin::Derived, search::ENGINE, &found.body, found.checked, notes) })));
                    }
                }
            }
            Err(why) => tried.push(format!("search: {}", why)),
        }
        match self.opts.llm.take() {
            Some(mut oracle) => {
                let engine = format!("llm:{}", oracle.label());
                let (env, module) = (self.env, self.module);
                let mut accept = |body: &Expr| try_body(env, program, f, &allowed, laws, body, limits);
                let outcome = llm::derive(oracle.as_mut(), env, module, f, self.opts.llm_attempts, &mut self.report.llm, &mut accept);
                self.opts.llm = Some(oracle);
                match outcome {
                    Ok(derived) => {
                        self.note_unused_helpers(f, &derived.body);
                        if open.is_some() {
                            notes.push("the checks fit more than one simple body, so the model chose by the intent".to_string());
                        }
                        if derived.attempts > 1 {
                            notes.push(format!("accepted on attempt {}", derived.attempts));
                        }
                        // A model reads the intent, so its choice stands. The reader is told what the checks left to it.
                        if let Some((rival, change)) = self.neighbour(program, f, &allowed, laws, &derived.body) {
                            let lines = settle(f, &rival, ["as derived", "with the change"]).join("\n  ");
                            self.report.warnings.push(format!("the checks of `{}` leave a boundary open: with {}, the model's body passes them all the same\n  {}", f.name, change, lines));
                        }
                        program.set_body(&f.name, Some(derived.body.clone()));
                        let samples = self.samples(program, f);
                        return Ok(Some((entry(&engine, &derived.body), FnReport { samples, ..report(Origin::Derived, &engine, &derived.body, derived.checked, notes) })));
                    }
                    Err(why) => tried.push(format!("{}: {}", engine, why)),
                }
            }
            None if open.is_some() => tried.push("or pass --llm to let a model choose by the intent, or --loose to take the first".to_string()),
            None => tried.push("model: not enabled (pass --llm to let a language model try)".to_string()),
        }
        match open {
            Some((_, mut lines)) => {
                lines.extend(tried);
                Err(self.error(f.name_span, format!("the spec of `{}` does not pin down its behaviour", f.name), lines))
            }
            None => {
                tried.push("add examples, put the numbers and \"phrases\" that matter in the `intent`, name helpers with `calls`; or write the body".to_string());
                if !f.params.is_empty() {
                    tried.push("a body that calls itself is found only if the examples also cover the smaller inputs it would call itself on".to_string());
                }
                Err(self.error(f.name_span, format!("cannot derive a body for `{}`", f.name), tried))
            }
        }
    }

    /// What a freshly derived body does on inputs the examples do not show.
    /// Inputs unlike every example come first (the other side of zero, an
    /// empty list, another variant): that is where a spec says nothing.
    fn samples(&self, program: &Program, f: &FnDecl) -> Vec<String> {
        let mentioned = |text: &str| f.examples.iter().any(|e| expr_flat(e).contains(text));
        let mut it = Interp::new(program);
        let mut shown = BTreeSet::new();
        for example in &f.examples {
            it.set_fuel(self.opts.limits.fuel);
            let args = search::io_example(&f.name, example).map(|(args, ..)| args).unwrap_or_default();
            if let Ok(values) = args.into_iter().map(|a| it.eval(a, &Env::empty())).collect::<Result<Vec<_>, _>>() {
                shown.insert(shape(&values));
            }
        }
        let mut found = Vec::new();
        for args in valid_inputs(self.env, program, f, self.opts.limits.sample(60)) {
            it.set_fuel(self.opts.limits.fuel);
            let call = call_text(&f.name, &args);
            let familiar = !shown.insert(shape(&args));
            let Ok(value) = it.call_fn(&f.name, args) else { continue };
            let value = value.literal();
            if call.len() + value.len() <= 90 && !mentioned(&call) {
                found.push((familiar, call, value));
            }
        }
        found.sort_by_key(|(familiar, ..)| *familiar);
        let mut picked: Vec<(String, String)> = Vec::new();
        for (_, call, value) in found {
            if picked.len() < 2 && picked.iter().all(|(_, v)| *v != value) {
                picked.push((call, value));
            }
        }
        picked.into_iter().map(|(call, value)| format!("{} is {}", call, value)).collect()
    }

    /// A helper listed in `calls` that the derived body ignores usually means
    /// the body could not use it, for instance because of its `requires`.
    fn note_unused_helpers(&mut self, f: &FnDecl, body: &Expr) {
        let used = free_names(body, &f.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>());
        for (helper, _) in &f.calls {
            if !used.contains(helper) {
                self.report
                    .warnings
                    .push(format!("`{}` may call `{}`, but the body derived for it does not\n  check that `{}` can be called on every input `{}` accepts", f.name, helper, helper, f.name));
            }
        }
    }
}

/// Builds a program of one file, given as text.
pub fn build(path: &str, source: &str, lock_text: Option<&str>, opts: &mut Options) -> Result<Built, BuildError> {
    let lock_path = format!("{}.lock", path);
    let files: Vec<(&str, &str)> = [(path, source)].into_iter().chain(lock_text.map(|lock| (lock_path.as_str(), lock))).collect();
    let read = in_memory(&files);
    build_files(path, &read, opts)
}

/// Builds the program whose root file is `root`: checks it, gives every
/// derived function a body, and verifies everything.
pub fn build_files(root: &str, read: Read, opts: &mut Options) -> Result<Built, BuildError> {
    let mut built = build_once(root, read, opts)?;
    if opts.reproduce {
        // From nothing, the search engine must arrive at the bodies it is credited with.
        let mut scratch = Options { fresh: true, loose: true, limits: opts.limits, budget: opts.budget, ..Options::default() };
        let again = match build_once(root, read, &mut scratch) {
            Ok(again) => again,
            Err(e) => return Err(BuildError { message: format!("error: the lock file cannot be reproduced, because a build from nothing fails:\n\n{}", e.message), locks: built.locks }),
        };
        built.report.searched += again.report.searched;
        let flat = |entry: &Entry| expr_flat(entry.body.peel());
        let mut errors = Vec::new();
        for (pinned, f) in built.lock.entries.iter().filter(|e| search::is_search(&e.engine)).filter_map(|e| Some((e, built.module.find_fn(&e.name)?))) {
            let derived = again.lock.get(&f.name).map(flat).unwrap_or_default();
            if derived != flat(pinned) {
                let notes = vec![format!("pinned:  {}", flat(pinned)), format!("derived: {}", derived), "if the lock file was not edited by hand, run `writ build --fresh`".to_string()];
                errors.push(built.sources.render(&Diag { span: f.name_span, msg: format!("the pinned body of `{}` is not what the search engine derives", f.name), notes }));
            }
        }
        if !errors.is_empty() {
            return Err(BuildError { message: errors.join("\n"), locks: built.locks });
        }
    }
    Ok(built)
}

fn build_once(root: &str, read: Read, opts: &mut Options) -> Result<Built, BuildError> {
    // Whatever goes wrong before any derivation, the lock files stay as they are.
    let (mut module, sources) = load(root, read).map_err(BuildError::plain)?;
    let mut original = Lock::default();
    for (index, file) in sources.files.iter().enumerate() {
        let Some(text) = &file.lock else { continue };
        let lock = Lock::parse(text).map_err(|d| BuildError::plain(d.render(text, &format!("{}.lock", file.path))))?;
        // A lock speaks for the functions its own file declares. An entry for
        // any other function is left over from before that function moved, and
        // must not stand in for what the lock of its new file says.
        let own = |entry: &Entry| module.find_fn(&entry.name).is_some_and(|f| module.file_of(f.name_span) == index);
        original.entries.extend(lock.entries.into_iter().filter(own));
    }
    let pinned = Lock { entries: original.entries.iter().filter(|e| !(opts.fresh && search::is_search(&e.engine))).cloned().collect() };
    let env = check_module(&mut module).map_err(|diags| BuildError::plain(sources.render_all(&diags)))?;
    let mut program = Program::from_module(&module, &env);
    let refs = references(&module, &env);
    let order = derivation_order(&module, &refs).map_err(|d| BuildError::plain(sources.render(&d)))?;

    let mut build =
        Build { sources: &sources, env: &env, module: &module, refs: &refs, opts, report: Report { files: sources.files.iter().map(|file| file.path.clone()).collect(), ..Report::default() } };
    let mut errors: Vec<String> = Vec::new();
    let mut without_body: BTreeSet<String> = BTreeSet::new();
    let mut entries: BTreeMap<String, Entry> = BTreeMap::new();
    let mut reports: BTreeMap<String, FnReport> = BTreeMap::new();

    // Derivation goes in rounds. A function is put off to the next round while
    // a law about it waits for another function to have a body, and so is
    // whatever depends on it. Functions that wait for each other would wait
    // for ever, so a round that gives no function a body makes the next one
    // less patient: first the functions that their other checks settle go
    // ahead, then all of them, in order, on the checks there are.
    let mut todo: Vec<&String> = order.iter().collect();
    let mut wait = Wait::Always;
    while !todo.is_empty() {
        let mut put_off: Vec<&String> = Vec::new();
        let settled = entries.len();
        for name in todo {
            let f = module.find_fn(name).expect("derived functions are declared");
            let needs = reach(&refs, refs[name].iter().cloned());
            // A function is not derived on top of one that could not be.
            if needs.iter().any(|d| d != name && without_body.contains(d)) {
                without_body.insert(name.clone());
                continue;
            }
            if needs.iter().any(|d| put_off.contains(&d)) {
                put_off.push(name);
                continue;
            }
            match build.derive(&mut program, f, pinned.get(name), wait) {
                Ok(Some((entry, report))) => {
                    entries.insert(name.clone(), entry);
                    reports.insert(name.clone(), report);
                }
                Ok(None) => put_off.push(name),
                Err(error) => {
                    without_body.insert(name.clone());
                    errors.push(error);
                }
            }
        }
        wait = match (entries.len() > settled, wait) {
            (true, _) => Wait::Always,
            (false, Wait::Always) => Wait::IfOpen,
            (false, _) => Wait::Never,
        };
        todo = put_off;
    }
    let usable = |names: BTreeSet<String>| !reach(&refs, names).iter().any(|d| without_body.contains(d));
    for f in module.fns().filter(|f| !f.is_derived()) {
        if !usable([f.name.clone()].into()) {
            continue;
        }
        match verify_fn(&env, &program, f, build.opts.limits) {
            Ok(checked) => {
                let file = module.file_of(f.name_span);
                reports.insert(
                    f.name.clone(),
                    FnReport { name: f.name.clone(), file, origin: Origin::Written, engine: String::new(), body: String::new(), checked, notes: Vec::new(), samples: Vec::new() },
                );
            }
            Err(failure) => errors.push(build.failure(f.name_span, &failure)),
        }
    }
    for law in module.laws() {
        let mentioned: BTreeSet<String> = law.references().into_iter().filter(|n| env.fns.contains_key(n)).collect();
        if !usable(mentioned) {
            continue;
        }
        match verify_law(&env, &program, law, build.opts.limits) {
            Ok(checked) => {
                if checked.cases == 0 {
                    let why = if checked.all { "no input satisfies".to_string() } else { format!("none of the {} generated inputs satisfies", checked.generated) };
                    build.report.warnings.push(format!("law `{}` was not checked: {} its `requires`", law.name, why));
                }
                build.report.laws.push(LawReport { name: law.name.clone(), file: module.file_of(law.name_span), cases: checked.cases, all: checked.all });
            }
            Err(failure) => errors.push(build.failure(law.name_span, &failure)),
        }
    }
    if !errors.is_empty() {
        // Keep what was verified, and what was pinned for functions not reached.
        let keep = |f: &FnDecl| entries.remove(&f.name).or_else(|| original.get(&f.name).cloned());
        let lock = Lock { entries: module.fns().filter(|f| f.is_derived()).filter_map(keep).collect() };
        return Err(BuildError { message: errors.join("\n"), locks: file_locks(&sources, &module, &lock) });
    }
    let mut report = build.report;
    report.fns = module.fns().filter_map(|f| reports.remove(&f.name)).collect();
    // A contract that no generated input exercised has only been checked by the examples.
    for (f, checked) in module.fns().filter(|f| env.fns[&f.name].effects.is_empty()).filter_map(|f| Some((f, report.fns.iter().find(|r| r.name == f.name)?.checked))) {
        if checked.cases == 0 && !(f.requires.is_empty() && f.ensures.is_empty()) {
            let why = match (checked.generated, checked.all) {
                (_, true) => "no input satisfies its `requires`".to_string(),
                (0, false) => "it takes a function, and functions cannot be generated".to_string(),
                (n, false) => format!("none of the {} generated inputs satisfies its `requires`", n),
            };
            report.warnings.push(format!("the contract of `{}` was checked on its examples only: {}", f.name, why));
        }
    }
    let lock = Lock { entries: module.fns().filter_map(|f| entries.remove(&f.name)).collect() };
    let locks = file_locks(&sources, &module, &lock);
    Ok(Built { module, env, program, lock, locks, report, sources })
}

/// Runs `main`.
pub fn run_main(built: &Built, host: Box<dyn Host + '_>) -> Result<(), String> {
    if !built.program.fns.contains_key("main") {
        return Err("error: there is no `main` function to run\n".to_string());
    }
    let mut it = Interp::with_host(&built.program, host);
    it.call_fn("main", Vec::new()).map(|_| ()).map_err(|fault| format!("error: the program stopped: {}\n", fault))
}

/// Evaluates a pure expression in the context of a built module.
pub fn eval(built: &Built, source: &str, fuel: u64) -> Result<String, String> {
    let mut expr = parse_expr(source).map_err(|d| d.render(source, "expression"))?;
    check_expr(&built.env, &mut expr).map_err(|diags| render_all(&diags, source, "expression"))?;
    let mut it = Interp::new(&built.program);
    it.set_fuel(fuel);
    it.eval(&expr, &Env::empty()).map(|v| v.literal()).map_err(|fault| format!("error: {}\n", fault))
}

/// The root file as one listing, with every derived body in place.
pub fn show(built: &Built) -> String {
    let mut out = String::new();
    let mut after_import = false;
    for decl in built.module.decls.iter().filter(|decl| built.module.file_of(decl.span()) == 0) {
        // Imports stand together; everything else stands apart.
        let import = matches!(decl, Decl::Import(_));
        if !out.is_empty() && !(import && after_import) {
            out.push('\n');
        }
        after_import = import;
        match decl {
            Decl::Import(i) => out.push_str(&format!("{}\n", import_decl(i))),
            Decl::Type(t) => out.push_str(&format!("{}\n", type_decl(t))),
            Decl::Law(l) => {
                let clauses = law_clauses(l);
                out.push_str(&law_signature(l));
                clauses.iter().for_each(|clause| out.push_str(&format!("\n  {}", clause)));
                out.push_str(&format!("{}{{\n{}\n}}\n", if clauses.is_empty() { " " } else { "\n" }, body_pretty(&l.body, 2)));
            }
            Decl::Fn(f) => {
                out.push_str(&fn_signature(f));
                out.push('\n');
                for clause in fn_clauses(f) {
                    out.push_str(&format!("  {}\n", clause));
                }
                let derived = built.lock.get(&f.name);
                if let Some(entry) = derived {
                    out.push_str(&format!("  // body derived by {}\n", entry.engine));
                }
                let body = derived.map(|e| &e.body).or(f.body.as_ref());
                if let Some(body) = body {
                    out.push_str(&format!("{{\n{}\n}}\n", body_pretty(body, 2)));
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::ScriptedHost;
    use crate::llm::ScriptedOracle;

    fn opts() -> Options {
        Options::default()
    }

    fn built(source: &str, lock: Option<&str>, opts: &mut Options) -> Built {
        build("test.writ", source, lock, opts).unwrap_or_else(|e| panic!("build failed:\n{}", e))
    }

    fn error(source: &str, lock: Option<&str>, opts: &mut Options) -> String {
        match build("test.writ", source, lock, opts) {
            Ok(_) => panic!("the build should have failed"),
            Err(e) => e.message,
        }
    }

    /// Builds a program of several files held in memory; the first is its root.
    fn program(files: &[(&str, &str)], opts: &mut Options) -> Result<Built, String> {
        build_files(files[0].0, &in_memory(files), opts).map_err(|e| e.message)
    }

    fn body(b: &Built, name: &str) -> String {
        b.report.fns.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no report for `{}`", name)).body.clone()
    }

    fn origin(b: &Built, name: &str) -> Origin {
        b.report.fns.iter().find(|f| f.name == name).unwrap().origin
    }

    const SHOP: &str = r#"
type Item = { name: Text, price: Int, qty: Int }

fn total(items: List<Item>) -> Int
  calls line_total
  requires all(items, i => i.price >= 0 && i.qty >= 0)
  intent "Sum of the line totals."
  ensures result >= 0
  example total([Item("pen", 300, 2), Item("ink", 150, 1)]) == 750
  example total([]) == 0

fn line_total(item: Item) -> Int
  requires item.price >= 0 && item.qty >= 0
  intent "Price times quantity."
  example line_total(Item("pen", 300, 2)) == 600
  example line_total(Item("ink", 150, 3)) == 450

fn names(items: List<Item>) -> Text
  intent "The names, joined with ', '."
  example names([Item("pen", 1, 1), Item("ink", 2, 2)]) == "pen, ink"
  example names([]) == ""

fn main() uses io {
  print(names([Item("pen", 300, 2)]))
  print(total([Item("pen", 300, 2)]))
}

law total_of_one(item: Item) { item.price < 0 || item.qty < 0 || total([item]) == line_total(item) }
"#;

    #[test]
    fn derives_bodies_in_dependency_order() {
        let b = built(SHOP, None, &mut opts());
        assert_eq!(body(&b, "line_total"), "item.price * item.qty");
        assert_eq!(body(&b, "total"), "sum(map(items, line_total))");
        assert_eq!(body(&b, "names"), "join(map(items, item => item.name), \", \")");
        assert_eq!(origin(&b, "main"), Origin::Written);
        assert_eq!(b.report.laws, vec![LawReport { name: "total_of_one".to_string(), file: 0, cases: 200, all: false }]);
        assert!(b.report.warnings.is_empty(), "{:?}", b.report.warnings);
        // A new body comes with what it does on inputs the spec never mentions.
        let samples = &b.report.fns.iter().find(|f| f.name == "line_total").unwrap().samples;
        assert_eq!(samples.len(), 2, "{samples:?}");
        assert!(samples.iter().all(|s| s.starts_with("line_total(Item(name: ") && s.contains(") is ")), "{samples:?}");
        // The lock lists derived functions in source order.
        assert_eq!(b.lock.entries.iter().map(|e| e.name.as_str()).collect::<Vec<_>>(), ["total", "line_total", "names"]);
        assert!(b.lock.entries.iter().all(|e| e.engine == search::ENGINE));
    }

    #[test]
    fn samples_go_where_the_examples_have_not_been() {
        // Both examples are above zero, and `min(p, 100)` fits them. The samples
        // show the reviewer what that body does on the other side.
        let source = "fn limit(p: Int) -> Int\n  intent \"Capped at 100.\"\n  example limit(150) == 100\n  example limit(40) == 40\n";
        let b = built(source, None, &mut opts());
        assert_eq!(body(&b, "limit"), "min(p, 100)");
        assert_eq!(b.report.fns[0].samples, ["limit(0) is 0", "limit(-1) is -1"]);
    }

    #[test]
    fn a_build_from_the_lock_derives_nothing_and_changes_nothing() {
        let first = built(SHOP, None, &mut opts());
        let lock = first.lock.render("test.writ");
        let again = built(SHOP, Some(&lock), &mut Options { frozen: true, ..opts() });
        assert_eq!(again.report.searched, 0);
        assert!(again.lock.entries.iter().all(|e| origin(&again, &e.name) == Origin::Locked));
        assert_eq!(again.lock.render("test.writ"), lock);
        // Layout and comments are not part of the spec.
        let reformatted = SHOP.replace("  calls line_total\n", "  // helper\n     calls   line_total\n");
        let again = built(&reformatted, Some(&lock), &mut Options { frozen: true, ..opts() });
        assert_eq!(again.lock.render("test.writ"), lock);
    }

    #[test]
    fn a_frozen_build_refuses_to_derive() {
        let err = error(SHOP, None, &mut Options { frozen: true, ..opts() });
        assert!(err.contains("`line_total` has no body in the lock file"), "{err}");
        assert!(err.contains("run `writ build` to derive one"), "{err}");
        let lock = built(SHOP, None, &mut opts()).lock.render("test.writ");
        let changed = SHOP.replace("example names([]) == \"\"", "example names([]) == \"\"\n  example names([Item(\"a\", 1, 1)]) == \"a\"");
        let err = error(&changed, Some(&lock), &mut Options { frozen: true, ..opts() });
        assert!(err.contains("the pinned body of `names` was derived for a different spec"), "{err}");
        assert!(!err.contains("line_total"), "{err}");
    }

    #[test]
    fn a_changed_spec_is_derived_again() {
        let lock = built(SHOP, None, &mut opts()).lock.render("test.writ");
        let changed = SHOP.replace("The names, joined with ', '.", "The names, joined with ' / '.").replace("\"pen, ink\"", "\"pen / ink\"");
        let b = built(&changed, Some(&lock), &mut opts());
        assert_eq!(origin(&b, "names"), Origin::Derived);
        assert_eq!(body(&b, "names"), "join(map(items, item => item.name), \" / \")");
        assert_eq!(origin(&b, "total"), Origin::Locked);
        assert_eq!(b.report.fns.iter().find(|f| f.name == "names").unwrap().notes, ["the spec changed"]);
    }

    #[test]
    fn a_body_is_derived_again_when_what_its_checks_run_on_changes() {
        let source = |half: &str| format!("fn half(x: Int) -> Int {{ {} }}\nfn quarter(x: Int) -> Int\n  calls half\n  example quarter(8) == 2\n  example quarter(20) == 5\n", half);
        let first = built(&source("x / 2"), None, &mut opts());
        assert_eq!(body(&first, "quarter"), "half(half(x))");
        let lock = first.lock.render("test.writ");
        // The helper now does something else. The pinned body was verified on top of the old one.
        let changed = source("x / 4");
        let err = error(&changed, Some(&lock), &mut Options { frozen: true, ..opts() });
        assert!(err.contains("the pinned body of `quarter` was derived for a different spec"), "{err}");
        let second = built(&changed, Some(&lock), &mut opts());
        assert_eq!((origin(&second, "quarter"), body(&second, "quarter").as_str()), (Origin::Derived, "half(x)"));
        // Either way the lock is what a build from nothing gives.
        assert_eq!(second.lock, built(&changed, None, &mut opts()).lock);
        // A model's body is kept across such a change for as long as it passes.
        let pinned = lock.replace("search/2", "llm:test");
        let same = source("x / 2 + 0");
        let kept = built(&same, Some(&pinned), &mut opts());
        assert_eq!((origin(&kept, "quarter"), body(&kept, "quarter").as_str()), (Origin::Kept, "half(half(x))"));
    }

    #[test]
    fn a_contract_that_nothing_exercises_is_not_passed_in_silence() {
        // Nothing to check a derived body against: the build stops before any body can pass.
        let err = error("fn f(xs: List<Int>) -> Int requires length(xs) == 40 ensures result == 40", None, &mut opts());
        assert!(err.contains("`f` has nothing to check a body against") && err.contains("none of the generated inputs satisfies its `requires`"), "{err}");
        // A written body is not rejected for it, but the report says how little was checked.
        let b = built("fn f(xs: List<Int>) -> Int requires length(xs) == 40 ensures result == 41 { length(xs) }", None, &mut opts());
        assert_eq!(b.report.warnings, ["the contract of `f` was checked on its examples only: none of the 200 generated inputs satisfies its `requires`"]);
        // The same for a written function whose inputs cannot be generated at all.
        let b = built("fn twice(g: (Int) -> Int, x: Int) -> Int ensures result == g(g(x)) { g(x) }", None, &mut opts());
        assert_eq!(b.report.warnings, ["the contract of `twice` was checked on its examples only: it takes a function, and functions cannot be generated"]);
    }

    #[test]
    fn a_law_that_waits_for_another_function_can_still_settle_this_one() {
        // `double(2) == 4` alone leaves `x + x` and `x * x`. The law decides, but it
        // needs a body for `exact`, whichever of the two is declared first.
        let double = "fn double(x: Int) -> Int example double(2) == 4\n";
        let exact = "fn exact(x: Int) -> Int ensures result == x + x\n";
        let law = "law agree(x: Int) { double(x) == exact(x) }\n";
        for source in [format!("{double}{exact}{law}"), format!("{exact}{double}{law}")] {
            let b = built(&source, None, &mut opts());
            assert_eq!((body(&b, "double").as_str(), body(&b, "exact").as_str()), ("x + x", "x + x"), "{source}");
            assert!(b.report.warnings.is_empty(), "{:?}", b.report.warnings);
            // The lock that results is current, and the engine arrives at it again from nothing.
            let lock = b.lock.render("test.writ");
            let again = built(&source, Some(&lock), &mut Options { frozen: true, reproduce: true, ..opts() });
            assert_eq!(again.lock.render("test.writ"), lock);
        }
        // Functions that wait for each other are derived on what there is.
        let err = error("fn a(x: Int) -> Int example a(2) == 4\nfn b(x: Int) -> Int example b(2) == 4\nlaw same(x: Int) { a(x) == b(x) }", None, &mut opts());
        assert!(err.contains("the spec of `a` does not pin down its behaviour"), "{err}");
    }

    #[test]
    fn a_boundary_that_the_checks_leave_open_is_reported() {
        // Nothing here says whether 1 counts. The search engine's own rivals agree
        // on every input it tried; a body one step away shows the gap.
        let source = "fn positive(x: Int) -> Bool example !positive(0) example !positive(-100) example positive(100)";
        let err = error(source, None, &mut opts());
        assert!(err.contains("  =     x > 0\n  =     x > 1\n  = they differ on positive(1): true with the first, false with the second"), "{err}");
        assert!(err.contains("  =     example positive(1)\n  =     example !positive(1)\n"), "{err}");
        let b = built(&format!("{} example positive(1)", source), None, &mut opts());
        assert_eq!(body(&b, "positive"), "x > 0");
        // A model's body stands, and the report says what was left to the model.
        let source = "fn tier(n: Int) -> Text intent \"big from 10 up\" example tier(3) == \"small\" example tier(50) == \"big\"";
        let reply = "```writ\nif n >= 10 { \"big\" } else { \"small\" }\n```".to_string();
        let oracle = || ScriptedOracle { replies: [reply.clone()].into(), ..Default::default() };
        let b = built(source, None, &mut Options { llm: Some(Box::new(oracle())), budget: Budget { evals: 10, ..Budget::default() }, ..opts() });
        assert_eq!(b.report.fns[0].engine, "llm:scripted");
        assert_eq!(b.report.warnings.len(), 1, "{:?}", b.report.warnings);
        assert!(b.report.warnings[0].starts_with("the checks of `tier` leave a boundary open: with `>=` changed to `>`, the model's body passes them all the same\n  they differ on tier(10): \"big\" as derived, \"small\" with the change\n"), "{:?}", b.report.warnings);
        // Examples on both sides of the line close it.
        let closed = format!("{} example tier(10) == \"big\" example tier(9) == \"small\"", source);
        let b = built(&closed, None, &mut Options { llm: Some(Box::new(oracle())), budget: Budget { evals: 10, ..Budget::default() }, ..opts() });
        assert!(b.report.warnings.is_empty(), "{:?}", b.report.warnings);
    }

    #[test]
    fn a_model_is_asked_once_every_law_about_the_function_can_be_checked() {
        // `halve` is beyond the tiny search budget, and the law about it needs `twice`,
        // which is declared later. The model is asked after `twice` has a body, so
        // its first answer is held to the law, and the compiler's objection goes back.
        let source = "fn halve(x: Int) -> Int intent \"half of x\" example halve(8) == 4\n\
                      fn twice(x: Int) -> Int example twice(2) == 4 example twice(5) == 10\n\
                      law halving_undoes_doubling(x: Int) { halve(twice(x)) == x }\n";
        let replies = ["```writ\nx - 4\n```", "```writ\nx / 2\n```"];
        let oracle = ScriptedOracle { replies: replies.iter().map(|r| r.to_string()).collect(), ..Default::default() };
        let asked = oracle.asked.clone();
        let b = built(source, None, &mut Options { budget: Budget { evals: 30, ..Budget::default() }, llm: Some(Box::new(oracle)), ..opts() });
        assert_eq!((body(&b, "halve").as_str(), body(&b, "twice").as_str()), ("x / 2", "x + x"));
        assert_eq!(b.report.llm.calls, 2);
        assert!(asked.borrow()[1].contains("law `halving_undoes_doubling` does not hold"), "{}", asked.borrow()[1]);
    }

    #[test]
    fn search_finds_bodies_that_call_themselves() {
        // What a call to the function itself returns is read off the examples,
        // so they cover the smaller inputs too.
        let fact = "fn fact(n: Int) -> Int requires n >= 0 && n <= 20 example fact(0) == 1 example fact(1) == 1 example fact(2) == 2 example fact(3) == 6 example fact(4) == 24";
        let b = built(fact, None, &mut opts());
        assert_eq!(body(&b, "fact"), "if n == 0 { 1 } else { n * fact(n - 1) }");
        assert_eq!(b.report.fns[0].engine, "search/2");
        assert_eq!(b.report.fns[0].samples, ["fact(5) is 120", "fact(6) is 720"]);
        // Where they do not, there is nothing to go by, and the message says what is missing.
        let small = Budget { evals: 30_000, ..Budget::default() };
        let err = error("fn fact(n: Int) -> Int requires n >= 0 && n <= 20 example fact(0) == 1 example fact(3) == 6 example fact(5) == 120", None, &mut Options { budget: small, ..opts() });
        assert!(err.contains("a body that calls itself is found only if the examples also cover the smaller inputs it would call itself on"), "{err}");

        // On a type that holds values of its own type, the function is called on the parts.
        let tree = "type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)\n\
                    fn size(t: Tree) -> Int example size(Leaf) == 0 example size(Node(Leaf, 7, Leaf)) == 1 \
                    example size(Node(Node(Leaf, 7, Leaf), 4, Leaf)) == 2 example size(Node(Node(Leaf, 7, Leaf), 9, Node(Leaf, 7, Leaf))) == 3";
        assert_eq!(body(&built(tree, None, &mut opts()), "size"), "match t { Leaf => 0, Node(left, _, right) => size(left) + size(right) + 1 }");
        // A part that no example covers is named.
        let partial = "type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)\n\
                       fn size(t: Tree) -> Int example size(Leaf) == 0 example size(Node(Node(Leaf, 7, Leaf), 5, Leaf)) == 2 example size(Node(Node(Leaf, 7, Leaf), 5, Node(Leaf, 7, Leaf))) == 3";
        let err = error(partial, None, &mut Options { budget: small, ..opts() });
        assert!(err.contains("no example says what `size(Node(Leaf, 7, Leaf))` is, which a body that calls itself on the parts of its input would need"), "{err}");
    }

    #[test]
    fn recursive_bodies_that_differ_are_told_apart_by_running_them() {
        // Adding the depths of the two sides fits these examples as well as taking the larger.
        // No example separates the two, but running both on a generated tree does.
        let source = "type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)\n\
                      fn depth(t: Tree) -> Int intent \"the larger depth of the two sides, plus one\" example depth(Leaf) == 0 example depth(Node(Leaf, 7, Leaf)) == 1 \
                      example depth(Node(Node(Leaf, 7, Leaf), 4, Leaf)) == 2 example depth(Node(Leaf, 9, Node(Leaf, 7, Leaf))) == 2";
        let err = error(source, None, &mut opts());
        assert!(
            err.contains(
                "  =     match t { Leaf => 0, Node(left, _, right) => depth(left) + depth(right) + 1 }\n  =     match t { Leaf => 0, Node(left, _, right) => max(depth(left), depth(right)) + 1 }\n"
            ),
            "{err}"
        );
        assert!(err.contains("  = they differ on depth(Node(Node(Leaf, 0, Leaf), 1, Node(Leaf, 0, Leaf))): 3 with the first, 2 with the second\n"), "{err}");
        // An example on which they differ settles it.
        let settled = format!("{} example depth(Node(Node(Leaf, 7, Leaf), 9, Node(Leaf, 7, Leaf))) == 2", source);
        assert_eq!(body(&built(&settled, None, &mut opts()), "depth"), "match t { Leaf => 0, Node(left, _, right) => max(depth(left), depth(right)) + 1 }");
    }

    #[test]
    fn a_lock_from_an_older_search_engine_still_counts() {
        let lock = built(SHOP, None, &mut opts()).lock.render("test.writ");
        let old = lock.replace("search/2", "search/1");
        assert_ne!(old, lock);
        // Its bodies are verified and used, and say who derived them.
        let b = built(SHOP, Some(&old), &mut Options { frozen: true, reproduce: true, ..opts() });
        assert!(b.lock.entries.iter().all(|e| e.engine == "search/1"));
        assert_eq!(b.lock.render("test.writ"), old);
        // A fresh build derives them with the engine at hand.
        assert_eq!(built(SHOP, Some(&old), &mut Options { fresh: true, ..opts() }).lock.render("test.writ"), lock);
    }

    #[test]
    fn what_has_few_inputs_is_checked_on_all_of_them() {
        let source = "type Light = Red | Amber | Green\n\
                      fn go(l: Light) -> Bool example go(Green) example !go(Red) example !go(Amber)\n\
                      fn percent(p: Int) -> Int requires p >= 0 && p <= 100 ensures result >= 0 { p * 3 }\n\
                      fn open(n: Int) -> Int requires n >= 0 { n }\n\
                      law never_on_red(l: Light) { l != Red || !go(l) }\n\
                      law tripled(p: Int) requires p >= 0 && p <= 100 { percent(p) % 3 == 0 }\n\
                      law sampled(n: Int) requires n >= 0 { open(n) == n }\n";
        let b = built(source, None, &mut opts());
        let checked = |name: &str| b.report.fns.iter().find(|f| f.name == name).unwrap().checked;
        assert_eq!((checked("go").cases, checked("go").all), (3, true));
        assert_eq!((checked("percent").cases, checked("percent").all), (101, true));
        assert!(!checked("open").all);
        let laws: Vec<(&str, usize, bool)> = b.report.laws.iter().map(|law| (law.name.as_str(), law.cases, law.all)).collect();
        assert_eq!(laws[..2], [("never_on_red", 3, true), ("tripled", 101, true)]);
        assert!(laws[2].1 > 20 && laws[2].1 < 200 && !laws[2].2, "{laws:?}");
        // With the limit at zero everything is sampled, as before.
        let sampled = built(source, None, &mut Options { limits: Limits { exhaustive: 0, ..Limits::default() }, ..opts() });
        assert!(sampled.report.fns.iter().all(|f| !f.checked.all) && sampled.report.laws.iter().all(|law| !law.all));

        // A `match` needs an example for each case, and the error names the ones it lacks.
        let err = error("type Light = Red | Amber | Green\nfn go(l: Light) -> Bool example go(Green) example !go(Red)", None, &mut opts());
        assert!(err.contains("no example shows what it returns for `Amber`, and a `match` needs one for each case"), "{err}");
        // A law whose `requires` lets nothing in has not been checked, and the report says so.
        let b = built("fn f(x: Int) -> Int { x }\nlaw never(x: Int) requires x > 5 && x < 5 { f(x) == 0 }\nlaw rarely(xs: List<Int>) requires length(xs) == 40 { f(1) == 0 }", None, &mut opts());
        assert_eq!(b.report.warnings, ["law `never` was not checked: no input satisfies its `requires`", "law `rarely` was not checked: none of the 200 generated inputs satisfies its `requires`"]);
    }

    #[test]
    fn a_program_of_several_files_is_built_as_one() {
        let clock = "type Time = { hour: Int, minute: Int }\n\
                     fn minutes_of(t: Time) -> Int\n  intent \"60 for each hour, plus the minutes\"\n  example minutes_of(Time(0, 0)) == 0\n  example minutes_of(Time(1, 30)) == 90\n\
                     fn time_of(minutes: Int) -> Time requires minutes >= 0 { Time(minutes / 60, minutes % 60) }\n\
                     law back(m: Int) requires m >= 0 && m < 1440 { minutes_of(time_of(m)) == m }\n";
        let trip = "import Time, minutes_of, time_of from \"lib/clock.writ\"\n\
                    fn arrival(departs: Time, takes: Int) -> Time\n  calls minutes_of, time_of\n  requires minutes_of(departs) >= 0 && takes >= 0\n\
                    \x20 example arrival(Time(8, 25), 400) == Time(15, 5)\n  example arrival(Time(16, 0), 75) == Time(17, 15)\n\
                    fn main() uses io { print(arrival(Time(8, 25), 400).hour) }\n";
        let files = [("trip.writ", trip), ("lib/clock.writ", clock)];
        let b = program(&files, &mut opts()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(b.report.files, ["trip.writ", "lib/clock.writ"]);
        let declared: Vec<(&str, usize)> = b.report.fns.iter().map(|f| (f.name.as_str(), f.file)).collect();
        assert_eq!(declared, [("arrival", 0), ("main", 0), ("minutes_of", 1), ("time_of", 1)]);
        assert_eq!((b.report.laws[0].file, b.report.laws[0].all), (1, true));
        // The body derived in one file is held to the contracts of the other.
        assert_eq!(body(&b, "arrival"), "time_of(takes + minutes_of(departs))");
        let host = ScriptedHost::default();
        let output = host.output.clone();
        run_main(&b, Box::new(host)).unwrap();
        assert_eq!(*output.borrow(), ["15"]);
        // The listing is of the root file, with what it imports.
        let listing = show(&b);
        assert!(listing.starts_with("import Time, minutes_of, time_of from \"lib/clock.writ\"\n\nfn arrival(departs: Time, takes: Int) -> Time\n"), "{listing}");
        assert!(!listing.contains("fn time_of"), "{listing}");

        // Each file has a lock of its own, with the bodies of the functions it declares,
        let locks: Vec<(&str, Vec<&str>)> = b.locks.iter().map(|file| (file.path.as_str(), file.lock.entries.iter().map(|e| e.name.as_str()).collect())).collect();
        assert_eq!(locks, [("trip.writ", vec!["arrival"]), ("lib/clock.writ", vec!["minutes_of"])]);
        // and it is the same lock whichever program the file is built in.
        assert_eq!(program(&files[1..], &mut opts()).unwrap().lock, b.locks[1].lock);
        // With both locks a build derives nothing; without the other file's it does not get far.
        let (trip_lock, clock_lock) = (b.locks[0].lock.render("trip.writ"), b.locks[1].lock.render("clock.writ"));
        let pinned = [files[0], files[1], ("trip.writ.lock", trip_lock.as_str()), ("lib/clock.writ.lock", clock_lock.as_str())];
        let again = program(&pinned, &mut Options { frozen: true, reproduce: true, ..opts() }).unwrap();
        assert!(again.report.fns.iter().all(|f| f.origin != Origin::Derived));
        assert!(again.locks.iter().zip(&b.locks).all(|(now, before)| now.lock.render("") == before.lock.render("") && now.before.is_some()));
        let err = program(&pinned[..3], &mut Options { frozen: true, ..opts() }).err().unwrap();
        assert!(err.contains("error: `minutes_of` has no body in the lock file\n  --> lib/clock.writ:2:4\n"), "{err}");
        assert!(!err.contains("arrival"), "{err}");
        // A change in a file reaches the pins of the files that import from it.
        let changed = [("trip.writ", trip), ("lib/clock.writ", &clock.replace("minutes % 60)", "minutes % 60 + 0)")), pinned[2], pinned[3]];
        let rebuilt = program(&changed, &mut opts()).unwrap();
        let arrival = rebuilt.report.fns.iter().find(|f| f.name == "arrival").unwrap();
        assert_eq!((arrival.origin, arrival.notes.as_slice()), (Origin::Derived, &["the spec changed".to_string()][..]));
    }

    #[test]
    fn generic_types_and_functions_are_imported_like_any_other() {
        let lib = "type Box<T> = { value: T }\nfn wrap<T>(x: T) -> Box<T> { Box(x) }\nfn unbox<T>(b: Box<T>) -> T example unbox(Box(1)) == 1 example unbox(Box(\"a\")) == \"a\"\n";
        let app = "import Box, wrap, unbox from \"box.writ\"\n\
                   fn twice<T>(x: T) -> Box<Box<T>> calls wrap example twice(1) == Box(Box(1)) example twice(true) == Box(Box(true))\n\
                   fn back(x: Text) -> Text { unbox(unbox(twice(x))) }\nlaw there_and_back(x: Text) { back(x) == x }\n";
        let b = program(&[("app.writ", app), ("box.writ", lib)], &mut opts()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((body(&b, "twice").as_str(), body(&b, "unbox").as_str()), ("wrap(wrap(x))", "b.value"));
        assert_eq!(eval(&b, "back(\"round trip\")", 100_000).unwrap(), "\"round trip\"");
        // A function of the root that has the name of a field changes nothing in the other file:
        // `.apply(1)` there calls the field, at Int.
        let slot = "type Slot<T> = { apply: (T) -> T }\nfn one() -> Text example one() == \"1\" { to_text(Slot(x => x).apply(1)) }\n";
        let root = "import Slot, one from \"slot.writ\"\nfn apply(s: Slot<Float>, x: Float) -> Float { s.apply(x) }\nfn two() -> Text { one() + one() }\n";
        let b = program(&[("app.writ", root), ("slot.writ", slot)], &mut opts()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(eval(&b, "two()", 100_000).unwrap(), "\"11\"");
        // A type parameter cannot take the name of a type, in whichever file of the program the type is declared.
        let clash = "import wrap from \"box.writ\"\nfn pack<Box>(x: Box) -> Int { 1 }\nfn one() -> Int { wrap(1).value }\n";
        let err = program(&[("app.writ", clash), ("box.writ", lib)], &mut opts()).err().unwrap();
        assert!(err.contains("error: `Box` is a type, so a type parameter needs another name\n  --> app.writ:2:9\n"), "{err}");
    }

    #[test]
    fn a_law_in_another_file_is_a_check_and_not_part_of_the_spec() {
        let double = "fn double(x: Int) -> Int example double(2) == 4\n";
        let law = "law doubles(x: Int) { double(x) == x + x }\n";
        // In the file of the function, the law settles what the example leaves open.
        let b = program(&[("lib.writ", &format!("{double}{law}"))], &mut opts()).unwrap();
        assert_eq!(body(&b, "double"), "x + x");
        // From another file it cannot: the function would mean one thing in this program and another elsewhere.
        let app = format!("import double from \"lib.writ\"\n{law}");
        let err = program(&[("app.writ", &app), ("lib.writ", double)], &mut opts()).err().unwrap();
        assert!(err.contains("error: the spec of `double` does not pin down its behaviour\n  --> lib.writ:1:4\n"), "{err}");
        // It is still checked, and reported where it stands.
        let squares = "fn double(x: Int) -> Int example double(2) == 4 example double(3) == 9\n";
        let err = program(&[("app.writ", &app), ("lib.writ", squares)], &mut opts()).err().unwrap();
        assert!(err.contains("error: law `doubles` does not hold\n  --> app.writ:2:5\n"), "{err}");
    }

    #[test]
    fn what_is_derived_does_not_depend_on_where_the_build_starts() {
        // The examples of `double` settle on `x + x`, which the law turns down: it
        // holds `double` to a function of the other file. Whichever file is the
        // root, and so whichever function comes first, `double` waits for it.
        let a = "import exact from \"b.writ\"\nfn double(x: Int) -> Int example double(2) == 4 example double(5) == 10\nlaw agree(x: Int) { double(x) == exact(x) }\n";
        let b = "import double from \"a.writ\"\nfn exact(x: Int) -> Int ensures result == abs(x) + abs(x)\nfn twice(x: Int) -> Int { double(x) }\n";
        let from_a = program(&[("a.writ", a), ("b.writ", b)], &mut opts()).unwrap_or_else(|e| panic!("{e}"));
        let from_b = program(&[("b.writ", b), ("a.writ", a)], &mut opts()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((body(&from_a, "double").as_str(), body(&from_b, "double").as_str()), ("abs(x + x)", "abs(x + x)"));
        let lock_of = |built: &Built, path: &str| built.locks.iter().find(|file| file.path == path).unwrap().lock.clone();
        assert_eq!(lock_of(&from_a, "a.writ"), lock_of(&from_b, "a.writ"));
        assert_eq!(lock_of(&from_a, "b.writ"), lock_of(&from_b, "b.writ"));
        // The same within one file, when the law reaches a derived function through a written one:
        // the order of the declarations does not matter.
        let double = "fn double(x: Int) -> Int example double(2) == 4 example double(5) == 10\n";
        let rest = "fn exact(x: Int) -> Int ensures result == abs(x) + abs(x)\nfn same(x: Int) -> Int { exact(x) }\nlaw agree(x: Int) { double(x) == same(x) }\n";
        for source in [format!("{double}{rest}"), format!("{rest}{double}")] {
            assert_eq!(body(&built(&source, None, &mut opts()), "double"), "abs(x + x)", "{source}");
        }

        // Two files whose functions wait for each other, with nothing to settle either:
        // alone, `p` would be `x + x` and `q` would be `x * x`. One has to go first,
        // and which one is not for the root to decide.
        let p = "import q from \"q.writ\"\nfn p(x: Int) -> Int example p(2) == 4\nlaw p_is_q(x: Int) { p(x) == q(x) }\n";
        let q = "import p from \"p.writ\"\nfn q(x: Int) -> Int intent \"x times x\" example q(2) == 4\nlaw q_is_p(x: Int) { q(x) == p(x) }\n";
        let loose = || Options { loose: true, ..opts() };
        assert_eq!(body(&built("fn q(x: Int) -> Int intent \"x times x\" example q(2) == 4", None, &mut loose()), "q"), "x * x");
        let from_p = program(&[("p.writ", p), ("q.writ", q)], &mut loose()).unwrap_or_else(|e| panic!("{e}"));
        let from_q = program(&[("q.writ", q), ("p.writ", p)], &mut loose()).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((body(&from_p, "p").as_str(), body(&from_p, "q").as_str()), ("x + x", "x + x"));
        assert_eq!((body(&from_q, "p").as_str(), body(&from_q, "q").as_str()), ("x + x", "x + x"));
    }

    #[test]
    fn a_lock_speaks_for_the_functions_of_its_own_file() {
        let lib = "fn double(x: Int) -> Int example double(2) == 4 example double(5) == 10\n";
        let app = "import double from \"lib.writ\"\nfn four() -> Int { double(2) }\n";
        let own = "writ_lock 1\nderived double by \"search/2\" spec \"SPEC\" ask \"ASK\" { x + x }\n";
        let built_lib = program(&[("lib.writ", lib)], &mut opts()).unwrap();
        let entry = built_lib.lock.get("double").unwrap();
        let own = own.replace("SPEC", &entry.spec).replace("ASK", &entry.ask);
        // `double` used to live in app.writ, and its lock still holds a body for it:
        // another one, which fits the spec as well. The lock of lib.writ is the one that counts.
        let stale = own.replace("x + x", "x * 2");
        let files = [("app.writ", app), ("lib.writ", lib), ("app.writ.lock", stale.as_str()), ("lib.writ.lock", own.as_str())];
        let b = program(&files, &mut Options { frozen: true, ..opts() }).unwrap_or_else(|e| panic!("{e}"));
        assert_eq!((origin(&b, "double"), body(&b, "double").as_str()), (Origin::Locked, "x + x"));
        // The stale entry is dropped from where it was, and the build writes nothing new for it.
        assert!(b.locks[0].lock.entries.is_empty() && b.locks[1].lock.render("lib.writ") == built_lib.lock.render("lib.writ"));
        // Without a lock of its own, the function has no pinned body, whatever other locks say.
        let err = program(&files[..3], &mut Options { frozen: true, ..opts() }).err().unwrap();
        assert!(err.contains("`double` has no body in the lock file\n  --> lib.writ:1:4"), "{err}");
        assert_eq!(body(&program(&files[..3], &mut opts()).unwrap(), "double"), "x + x");
    }

    #[test]
    fn the_lock_is_not_trusted() {
        let lock = built(SHOP, None, &mut opts()).lock.render("test.writ");
        // A body that breaks the spec is caught even though its fingerprint matches.
        let broken = lock.replace("item.price * item.qty", "item.price + item.qty");
        let err = error(SHOP, Some(&broken), &mut Options { frozen: true, ..opts() });
        assert!(err.contains("the pinned body of `line_total` no longer passes its spec"), "{err}");
        let b = built(SHOP, Some(&broken), &mut opts());
        assert_eq!((origin(&b, "line_total"), body(&b, "line_total").as_str()), (Origin::Derived, "item.price * item.qty"));
        // A body that reaches outside its sandbox is rejected by the type checker.
        let escaping = lock.replace("sum(map(items, line_total))", "length(names(items))");
        let err = error(SHOP, Some(&escaping), &mut Options { frozen: true, ..opts() });
        assert!(err.contains("`names` may not be called here"), "{err}");
        // A body that fits the spec but is not what search derives is caught by --reproduce,
        // and a fresh build puts the engine's own body back.
        let swapped = lock.replace("item.price * item.qty", "item.qty * item.price");
        assert!(build("test.writ", SHOP, Some(&swapped), &mut Options { frozen: true, ..opts() }).is_ok());
        assert_eq!(built(SHOP, Some(&swapped), &mut Options { fresh: true, ..opts() }).lock.render("test.writ"), lock);
        let err = error(SHOP, Some(&swapped), &mut Options { frozen: true, reproduce: true, ..opts() });
        assert!(err.contains("the pinned body of `line_total` is not what the search engine derives"), "{err}");
        assert!(build("test.writ", SHOP, Some(&lock), &mut Options { frozen: true, reproduce: true, ..opts() }).is_ok());
    }

    #[test]
    fn a_spec_that_leaves_a_choice_is_an_error_that_says_how_to_settle_it() {
        let source = "fn double(x: Int) -> Int example double(2) == 4";
        let err = error(source, None, &mut opts());
        assert!(err.contains("error: the spec of `double` does not pin down its behaviour"), "{err}");
        assert!(err.contains("  = two bodies of similar simplicity fit it:\n  =     x + x\n  =     x * x\n  = they differ on double("), "{err}");
        assert!(err.contains("  = say which is meant by adding one of:\n  =     example double("), "{err}");
        assert!(err.contains("  = or pass --llm to let a model choose by the intent, or --loose to take the first"), "{err}");
        // Following the advice settles it.
        let advice: Vec<&str> = err.lines().filter_map(|l| l.strip_prefix("  =     example ")).collect();
        assert_eq!(advice.len(), 2, "{err}");
        let first = built(&format!("{} example {}", source, advice[0]), None, &mut opts());
        let second = built(&format!("{} example {}", source, advice[1]), None, &mut opts());
        assert_eq!((body(&first, "double").as_str(), body(&second, "double").as_str()), ("x + x", "x * x"));
        // `--loose` takes the first body and says so.
        let b = built(source, None, &mut Options { loose: true, ..opts() });
        assert_eq!(body(&b, "double"), "x + x");
        assert!(b.report.warnings[0].starts_with("the spec of `double` does not pin down its behaviour; taking the first body\n  two bodies"), "{:?}", b.report.warnings);
        // A Bool result is settled by a bare or negated example.
        let err = error("fn big(n: Int) -> Bool example big(100) example !big(1)", None, &mut opts());
        let advice: Vec<&str> = err.lines().filter_map(|l| l.strip_prefix("  =     example ")).collect();
        assert!(advice.len() == 2 && advice[0].starts_with('!') != advice[1].starts_with('!'), "{err}");
    }

    #[test]
    fn a_model_settles_what_the_checks_leave_open() {
        let source = "fn double(x: Int) -> Int intent \"x squared\" example double(2) == 4";
        let oracle = ScriptedOracle { replies: ["```writ\nx * x\n```".to_string()].into(), ..Default::default() };
        let b = built(source, None, &mut Options { llm: Some(Box::new(oracle)), ..opts() });
        assert_eq!(body(&b, "double"), "x * x");
        let report = b.report.fns.iter().find(|f| f.name == "double").unwrap();
        assert_eq!(report.engine, "llm:scripted");
        assert_eq!(report.notes, ["the checks fit more than one simple body, so the model chose by the intent"]);
        // If the model fails too, the choice goes back to the author.
        let oracle = ScriptedOracle { replies: ["x + 1".to_string()].into(), ..Default::default() };
        let err = error(source, None, &mut Options { llm: Some(Box::new(oracle)), llm_attempts: 1, ..opts() });
        assert!(err.contains("does not pin down its behaviour") && err.contains("llm:scripted: no acceptable body in 1 attempt"), "{err}");
    }

    #[test]
    fn laws_rule_out_bodies_that_merely_fit_the_examples() {
        let source = "fn mirror(xs: List<Int>) -> List<Int> example mirror([]) == [] example mirror([7]) == [7]";
        assert_eq!(body(&built(source, None, &mut Options { loose: true, ..opts() }), "mirror"), "xs");
        let with_law = format!("{}\nlaw first_becomes_last(xs: List<Int>) {{ first(mirror(xs)) == last(xs) }}", source);
        let b = built(&with_law, None, &mut opts());
        assert_eq!(body(&b, "mirror"), "reverse(xs)");
        // The law is part of the spec: without it the pinned body is out of date.
        let lock = b.lock.render("test.writ");
        let err = error(source, Some(&lock), &mut Options { frozen: true, ..opts() });
        assert!(err.contains("the pinned body of `mirror` was derived for a different spec"), "{err}");
    }

    #[test]
    fn search_handles_conditions_cases_and_contracts() {
        let source = r#"
type Status = Open | Paid
type Shape = Square(side: Int) | Rect(w: Int, h: Int)
fn label(s: Status) -> Text example label(Open) == "open" example label(Paid) == "paid"
fn area(s: Shape) -> Int example area(Rect(2, 3)) == 6 example area(Rect(4, 5)) == 20 example area(Square(3)) == 9 example area(Square(5)) == 25
fn magnitude(n: Int) -> Int ensures result >= 0 ensures result == n || result == -n
fn fee(amount: Int) -> Int
  intent "Nothing up to 100, otherwise 5."
  example fee(50) == 0
  example fee(100) == 0
  example fee(101) == 5
  example fee(2000) == 5
fn evens(xs: List<Int>) -> List<Int> intent "Only the even numbers." example evens([1, 2, 3, 4]) == [2, 4] example evens([7]) == []
"#;
        let b = built(source, None, &mut opts());
        assert_eq!(body(&b, "label"), "match s { Open => \"open\", Paid => \"paid\" }");
        assert_eq!(body(&b, "area"), "match s { Square(side) => side * side, Rect(w, h) => w * h }");
        assert_eq!(body(&b, "magnitude"), "abs(n)");
        assert_eq!(body(&b, "fee"), "if amount <= 100 { 0 } else { 5 }");
        assert_eq!(body(&b, "evens"), "filter(xs, x => x % 2 == 0)");
    }

    #[test]
    fn bodies_are_derived_for_generic_functions() {
        let source = r#"
type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)
type Box<T> = { value: T }
fn first_or<T>(xs: List<T>, default: T) -> T
  example first_or([4, 5], 0) == 4
  example first_or([], 7) == 7
  example first_or(["a"], "z") == "a"
fn count_of<T>(xs: List<T>, x: T) -> Int
  intent "How many elements of the list equal x."
  example count_of([1, 2, 1], 1) == 2
  example count_of(["a"], "b") == 0
fn wrap<T>(x: T) -> Box<T> { Box(x) }
fn twice<T>(x: T) -> Box<Box<T>> calls wrap example twice(1) == Box(Box(1)) example twice("a") == Box(Box("a"))
fn label(b: Box<Int>) -> Text example label(Box(3)) == "3" example label(Box(12)) == "12"
fn mirror<T>(t: Tree<T>) -> Tree<T>
  example mirror(Leaf) == Leaf
  example mirror(Node(Leaf, 1, Leaf)) == Node(Leaf, 1, Leaf)
  example mirror(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == Node(Leaf, 2, Node(Leaf, 1, Leaf))
  example mirror(Node(Node(Node(Leaf, 1, Leaf), 2, Leaf), 3, Leaf)) == Node(Leaf, 3, Node(Leaf, 2, Node(Leaf, 1, Leaf)))
fn flat<T>(t: Tree<T>) -> List<T>
  example flat(Leaf) == []
  example flat(Node(Leaf, 1, Leaf)) == [1]
  example flat(Node(Node(Leaf, 1, Leaf), 2, Leaf)) == [1, 2]
  example flat(Node(Node(Leaf, 1, Leaf), 2, Node(Leaf, 3, Leaf))) == [1, 2, 3]
  example flat(Node(Leaf, 3, Leaf)) == [3]
law mirrored(t: Tree<Int>) { flat(mirror(t)) == reverse(flat(t)) }
"#;
        let b = built(source, None, &mut opts());
        // All a body can do with a value of type `T` is hand it on and compare it,
        // which leaves the search little room to go wrong.
        assert_eq!(body(&b, "first_or"), "unwrap_or(first(xs), default)");
        assert_eq!(body(&b, "count_of"), "count(xs, y => y == x)");
        // A helper with a type parameter is used at whatever type fits, and a field has the type its record's argument gives it.
        assert_eq!(body(&b, "twice"), "wrap(wrap(x))");
        assert_eq!(body(&b, "label"), "to_text(b.value)");
        assert_eq!(body(&b, "mirror"), "match t { Leaf => t, Node(left, value, right) => Node(mirror(right), value, mirror(left)) }");
        assert_eq!(body(&b, "flat"), "match t { Leaf => [], Node(left, value, right) => append(flat(left), value) + flat(right) }");
        assert!(b.report.warnings.is_empty(), "{:?}", b.report.warnings);
        // What a new body does is shown at Int, which is what generic code is tested at.
        assert_eq!(b.report.fns.iter().find(|f| f.name == "count_of").unwrap().samples, ["count_of([], 0) is 0", "count_of([0], 0) is 1"]);
        let lock = b.lock.render("test.writ");
        let again = built(source, Some(&lock), &mut Options { frozen: true, reproduce: true, ..opts() });
        assert_eq!(again.lock.render("test.writ"), lock);

        // A body that would do for the examples but treats a `T` as a number does not check, whoever wrote it.
        let last_or = "fn last_or<T>(xs: List<T>, default: T) -> T example last_or([1, 2], 0) == 2 example last_or([], 5) == 5";
        let replies = ["```writ\nif is_empty(xs) { default } else { xs[length(xs) - 1] + 0 }\n```", "```writ\nunwrap_or(last(xs), default)\n```"];
        let oracle = ScriptedOracle { replies: replies.iter().map(|r| r.to_string()).collect(), ..Default::default() };
        let asked = oracle.asked.clone();
        let b = built(last_or, None, &mut Options { budget: Budget { evals: 5, ..Budget::default() }, llm: Some(Box::new(oracle)), ..opts() });
        assert_eq!(body(&b, "last_or"), "unwrap_or(last(xs), default)");
        assert!(asked.borrow()[0].contains("Write the body of:\n\nfn last_or<T>(xs: List<T>, default: T) -> T\n"), "{}", asked.borrow()[0]);
        assert!(asked.borrow()[1].contains("`+` adds numbers and joins texts or lists, but this is `T`"), "{}", asked.borrow()[1]);
    }

    #[test]
    fn a_case_without_an_example_is_not_guessed() {
        let source = "type Status = Open | Paid | Void\nfn label(s: Status) -> Text example label(Open) == \"open\" example label(Paid) == \"paid\"";
        let err = error(source, None, &mut Options { budget: Budget { evals: 20_000, ..Budget::default() }, ..opts() });
        assert!(err.contains("cannot derive a body for `label`"), "{err}");
    }

    #[test]
    fn the_model_engine_is_boxed_in_and_pinned() {
        let source = r#"
fn helper(x: Int) -> Int { x }
fn secret(x: Int) -> Int { x * 1000 }
fn digit_sum(n: Int) -> Int
  calls helper
  requires n >= 0
  intent "Sum of the decimal digits of n."
  ensures result >= 0
  example digit_sum(0) == 0
  example digit_sum(493) == 16
"#;
        let replies = [
            "Sure!\n```writ\nif n < 10 { n } else { n % 10 + digit_sum(n / 10) + len([]) }\n```",
            "```writ\nprint(\"hi\")\nsecret(n)\n```",
            "```writ\nif n < 10 { helper(n) } else { n % 10 + digit_sum(n / 10) }\n```",
        ];
        let oracle = ScriptedOracle { replies: replies.iter().map(|r| r.to_string()).collect(), ..Default::default() };
        let asked = oracle.asked.clone();
        let tiny = Budget { evals: 2_000, ..Budget::default() };
        let mut options = Options { budget: tiny, llm: Some(Box::new(oracle)), ..opts() };
        let b = built(source, None, &mut options);
        let entry = b.lock.get("digit_sum").unwrap();
        assert_eq!(entry.engine, "llm:scripted");
        assert_eq!(body(&b, "digit_sum"), "if n < 10 { helper(n) } else { n % 10 + digit_sum(n / 10) }");
        assert_eq!(b.report.fns.iter().find(|f| f.name == "digit_sum").unwrap().notes, ["accepted on attempt 3"]);
        // Nothing in the spec says what the digit sum of 10 is, and the report points at it.
        assert_eq!(b.report.warnings.len(), 1, "{:?}", b.report.warnings);
        assert!(b.report.warnings[0].starts_with("the checks of `digit_sum` leave a boundary open: with `<` changed to `<=`"), "{:?}", b.report.warnings);
        assert_eq!(b.report.llm.calls, 3);
        // The model saw the compiler's objections.
        let asked = asked.borrow();
        assert!(asked[0].contains("Write the body of:\n\nfn digit_sum(n: Int) -> Int\n  intent \"Sum of the decimal digits of n.\""), "{}", asked[0]);
        assert!(asked[0].contains("fn helper(x: Int) -> Int") && !asked[0].contains("secret"), "{}", asked[0]);
        assert!(asked[1].contains("unknown name `len`") && asked[1].contains("Writ has `length(xs)`"), "{}", asked[1]);
        assert!(asked[2].contains("`print` performs the `io` effect, which is not allowed in a derived body"), "{}", asked[2]);
        assert!(asked[2].contains("`secret` may not be called here"), "{}", asked[2]);

        // From now on the lock answers: no model, no search.
        let lock = b.lock.render("test.writ");
        let again = built(source, Some(&lock), &mut Options { frozen: true, ..opts() });
        assert_eq!(origin(&again, "digit_sum"), Origin::Locked);
        // New checks that the pinned body passes keep it, without asking anyone.
        let tightened = source.replace("  example digit_sum(493) == 16\n", "  example digit_sum(493) == 16\n  example digit_sum(1000) == 1\n");
        let kept = built(&tightened, Some(&lock), &mut Options { budget: tiny, ..opts() });
        assert_eq!(origin(&kept, "digit_sum"), Origin::Kept);
        assert_ne!(kept.lock.get("digit_sum").unwrap().spec, entry.spec);
        assert_eq!(kept.lock.get("digit_sum").unwrap().engine, "llm:scripted");
        // A new check the pinned body fails sends the function back to the engines.
        let contradicted = source.replace("  example digit_sum(493) == 16\n", "  example digit_sum(493) == 17\n");
        let err = error(&contradicted, Some(&lock), &mut Options { budget: tiny, ..opts() });
        assert!(err.contains("cannot derive a body for `digit_sum`") && err.contains("model: not enabled"), "{err}");
    }

    #[test]
    fn a_model_that_keeps_failing_gives_up_with_its_last_error() {
        let source = "fn fact(n: Int) -> Int requires n >= 0 && n <= 10 example fact(0) == 1 example fact(3) == 6 example fact(5) == 120";
        let oracle = ScriptedOracle { replies: ["n * 2", "```\nn +\n```"].iter().map(|r| r.to_string()).collect(), ..Default::default() };
        let err = error(source, None, &mut Options { budget: Budget { evals: 500, ..Budget::default() }, llm: Some(Box::new(oracle)), llm_attempts: 2, ..opts() });
        assert!(err.contains("llm:scripted: no acceptable body in 2 attempts; the last one was rejected:"), "{err}");
        assert!(err.contains("expected an expression"), "{err}");
    }

    #[test]
    fn failures_are_reported_where_they_are() {
        let source = "fn half(x: Int) -> Int\n  example half(4) == 2\n  example half(5) == 3\n{ x / 2 }\n\nlaw wrong(x: Int) { half(x) * 2 == x }\n";
        let err = error(source, None, &mut opts());
        assert!(err.contains("error: example `half(5) == 3` does not hold\n  --> test.writ:3:11"), "{err}");
        assert!(err.contains("= `half(5)` is 2"), "{err}");
        assert!(err.contains("error: law `wrong` does not hold\n  --> test.writ:6:5"), "{err}");
        assert!(err.contains("= counterexample: x = "), "{err}");
    }

    #[test]
    fn a_failed_build_keeps_what_it_verified() {
        let source = "fn double(x: Int) -> Int example double(2) == 4 example double(5) == 10\nfn hard(n: Int) -> Int requires n >= 0 && n <= 10 example hard(0) == 1 example hard(3) == 6 example hard(5) == 120\nfn triple(x: Int) -> Int calls hard example triple(2) == 6 example triple(5) == 15";
        let first = "writ_lock 1\nderived triple by \"llm:m\" spec \"s\" ask \"a\" { x * 3 }\nderived gone by \"llm:m\" spec \"s\" ask \"a\" { 1 }";
        let failed = build("test.writ", source, Some(first), &mut Options { budget: Budget { evals: 3_000, ..Budget::default() }, ..opts() }).err().unwrap();
        assert!(failed.message.contains("cannot derive a body for `hard`"), "{}", failed.message);
        // `double` was derived and verified; `triple` was never reached, so its pin survives.
        let kept: Vec<(&str, &str)> = failed.locks[0].lock.entries.iter().map(|e| (e.name.as_str(), e.engine.as_str())).collect();
        assert_eq!(kept, [("double", "search/2"), ("triple", "llm:m")]);
        // A source that does not even parse leaves the lock alone.
        let failed = build("test.writ", "fn (", Some(first), &mut opts()).err().unwrap();
        assert!(failed.locks.is_empty());
    }

    #[test]
    fn a_helper_the_body_cannot_use_is_pointed_out() {
        let source = "fn root(x: Int) -> Int requires x >= 0 { x }\nfn twice_root(x: Int) -> Int calls root example twice_root(4) == 8 example twice_root(5) == 10";
        let b = built(source, None, &mut opts());
        assert_eq!(body(&b, "twice_root"), "x + x");
        assert_eq!(b.report.warnings, ["`twice_root` may call `root`, but the body derived for it does not\n  check that `root` can be called on every input `twice_root` accepts"]);
    }

    #[test]
    fn mutually_dependent_derivations_are_refused() {
        let source = "fn a(x: Int) -> Int calls b example a(1) == 1\nfn b(x: Int) -> Int calls a example b(1) == 1";
        let err = error(source, None, &mut opts());
        assert!(err.contains("these functions can only be derived from one another: `a`, `b`"), "{err}");
    }

    #[test]
    fn runs_evaluates_and_shows() {
        let b = built(SHOP, None, &mut opts());
        let host = ScriptedHost::default();
        let output = host.output.clone();
        run_main(&b, Box::new(host)).unwrap();
        assert_eq!(*output.borrow(), ["pen", "600"]);
        assert_eq!(eval(&b, "total([Item(\"a\", 2, 3), Item(\"b\", 1, 1)])", 100_000).unwrap(), "7");
        assert!(eval(&b, "line_total(Item(\"a\", -2, 3))", 100_000).unwrap_err().contains("was called outside its contract"));
        assert!(eval(&b, "print(1)", 100_000).unwrap_err().contains("not allowed in an evaluated expression"));
        let listing = show(&b);
        assert!(listing.contains("fn line_total(item: Item) -> Int\n  intent \"Price times quantity.\"\n  requires item.price >= 0 && item.qty >= 0\n"), "{listing}");
        assert!(listing.contains("  // body derived by search/2\n{\n  item.price * item.qty\n}\n"), "{listing}");
        assert!(listing.contains("fn main()\n  uses io\n{\n  print(names([Item(\"pen\", 300, 2)]))"), "{listing}");
        assert!(listing.contains("law total_of_one(item: Item) {\n  item.price < 0 || item.qty < 0 || total([item]) == line_total(item)\n}"), "{listing}");
    }
}
