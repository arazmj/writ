//! The `writ` command.

use std::fs;
use std::path::Path;
use std::process::Command;
use writ::diff::{diff, Side};
use writ::driver::{self, Built, FileLock, Options, Origin, Report};
use writ::interp::RealHost;
use writ::llm;

const USAGE: &str = "Writ: the reviewable spec is the source; the compiler derives the rest.

usage:
  writ build <file>             derive missing bodies, verify everything, write <file>.lock
  writ check <file>             verify against the lock file; derive nothing (for CI)
  writ run <file> [-- args]     build, then run `main`
  writ eval <file> <expr>       build, then evaluate an expression
  writ show <file>              print the program with its derived bodies in place
  writ diff <old> <new>         what changed in meaning between two versions
  writ diff --git <rev> <file>  the same, against a revision in git
                                (--fail-on capability,weaker,behaviour makes it a gate)
  writ prompt <file> <fn>       print what the model engine would be asked for <fn>

options:
  --llm          let a language model try what the search engine cannot derive
                 (configured with WRIT_LLM_CMD, or WRIT_LLM_URL / WRIT_LLM_MODEL / WRIT_LLM_KEY)
  --frozen       derive nothing; fail if the lock file is not up to date
  --reproduce    with check: build once more from nothing, and fail unless the search
                 engine arrives at the bodies the lock file holds
  --fresh        derive the search engine's bodies again, whatever the lock file holds
  --loose        accept a body even when the spec leaves the choice between different ones open
  --cases <n>    generated inputs per function and per law (default 200)
  --exhaustive <n>  check every input of a function or law that has at most
                 n of them, instead of generated ones (default 10000; 0 for never)
  --budget <n>   candidates the search engine may try per function (default 400000)
";

struct Args {
    positional: Vec<String>,
    program_args: Vec<String>,
    llm: bool,
    frozen: bool,
    reproduce: bool,
    fresh: bool,
    loose: bool,
    cases: Option<usize>,
    exhaustive: Option<usize>,
    budget: Option<u64>,
    git: Option<String>,
    fail_on: Vec<String>,
}

fn parse_args(args: Vec<String>) -> Result<Args, String> {
    let mut out = Args {
        positional: Vec::new(),
        program_args: Vec::new(),
        llm: false,
        frozen: false,
        reproduce: false,
        fresh: false,
        loose: false,
        cases: None,
        exhaustive: None,
        budget: None,
        git: None,
        fail_on: Vec::new(),
    };
    let mut args = args.into_iter();
    while let Some(arg) = args.next() {
        let mut number = |name: &str| -> Result<u64, String> { args.next().and_then(|v| v.parse().ok()).filter(|n| *n > 0).ok_or_else(|| format!("{} needs a positive number", name)) };
        match arg.as_str() {
            "--" => {
                out.program_args = args.by_ref().collect();
            }
            "--llm" => out.llm = true,
            "--frozen" => out.frozen = true,
            "--reproduce" => out.reproduce = true,
            "--fresh" => out.fresh = true,
            "--loose" => out.loose = true,
            "--cases" => out.cases = Some(number("--cases")? as usize),
            "--exhaustive" => out.exhaustive = Some(args.next().and_then(|v| v.parse().ok()).ok_or("--exhaustive needs a number")?),
            "--budget" => out.budget = Some(number("--budget")?),
            "--git" => out.git = Some(args.next().ok_or("--git needs a revision, such as HEAD or main")?),
            "--fail-on" => {
                let list = args.next().ok_or("--fail-on needs a list, such as capability,weaker")?;
                for kind in list.split(',') {
                    if !["capability", "weaker", "behaviour"].contains(&kind) {
                        return Err(format!("--fail-on takes capability, weaker and behaviour, not `{}`", kind));
                    }
                    out.fail_on.push(kind.to_string());
                }
            }
            "--help" | "--version" => out.positional.push(arg),
            flag if flag.starts_with("--") => return Err(format!("unknown option `{}`", flag)),
            _ => out.positional.push(arg),
        }
    }
    Ok(out)
}

fn options(args: &Args) -> Result<Options, String> {
    let mut opts = Options { frozen: args.frozen, reproduce: args.reproduce, fresh: args.fresh, loose: args.loose, ..Options::default() };
    if let Some(cases) = args.cases {
        opts.limits.cases = cases;
    }
    if let Some(exhaustive) = args.exhaustive {
        opts.limits.exhaustive = exhaustive;
    }
    if let Some(budget) = args.budget {
        opts.budget.evals = budget;
    }
    if args.llm {
        opts.llm = Some(llm::from_env().map_err(|e| format!("error: {}\n", e))?);
    }
    Ok(opts)
}

fn read(file: &str) -> Result<String, String> {
    fs::read_to_string(file).map_err(|e| e.to_string())
}

/// Builds the program whose root file is `file`, reading its files from disk.
fn load(file: &str, opts: &mut Options) -> Result<Built, String> {
    driver::build_files(file, &read, opts).map_err(|failure| {
        // Bodies that were derived and verified before the failure are
        // pinned anyway: the next build will not have to derive them again.
        let kept: Vec<FileLock> = failure.locks.into_iter().filter(|file| !opts.frozen && !file.lock.entries.is_empty()).collect();
        match save_locks(&kept) {
            Ok(lines) => lines.iter().fold(failure.message, |message, line| format!("{}\n{} with the bodies that were verified\n", message, line)),
            Err(error) => format!("{}\n{}", failure.message, error),
        }
    })
}

/// Writes the lock file of each file of a program, where it changed. Returns
/// a line for each one written or removed.
fn save_locks(locks: &[FileLock]) -> Result<Vec<String>, String> {
    let mut lines = Vec::new();
    for FileLock { path: file, lock, before } in locks {
        let path = format!("{}.lock", file);
        if lock.entries.is_empty() {
            if before.is_some() {
                fs::remove_file(&path).map_err(|e| format!("error: cannot remove {}: {}\n", path, e))?;
                lines.push(format!("removed {}", path));
            }
            continue;
        }
        let name = Path::new(file).file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_else(|| file.to_string());
        let text = lock.render(&name);
        if before.as_deref() != Some(text.as_str()) {
            fs::write(&path, text).map_err(|e| format!("error: cannot write {}: {}\n", path, e))?;
            lines.push(format!("wrote {}", path));
        }
    }
    Ok(lines)
}

fn group(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn plural(n: usize, word: &str) -> String {
    format!("{} {}{}", group(n as u64), word, if n == 1 { "" } else { "s" })
}

fn clip(text: &str, width: usize) -> String {
    if text.chars().count() <= width {
        text.to_string()
    } else {
        format!("{}…", text.chars().take(width - 1).collect::<String>())
    }
}

fn render_report(report: &Report) -> String {
    let mut out = String::new();
    let name_width = report.fns.iter().map(|f| f.name.len()).chain(report.laws.iter().map(|law| law.name.len())).max().unwrap_or(0);
    let engine_width = report.fns.iter().map(|f| f.engine.len()).max().unwrap_or(0);
    // A program of several files is reported file by file.
    for (file, path) in report.files.iter().enumerate() {
        if report.files.len() > 1 {
            out.push_str(&format!("{}\n", path));
        }
        render_file(report, file, name_width, engine_width, &mut out);
    }
    for warning in &report.warnings {
        out.push_str(&format!("warning: {}\n", warning));
    }
    let derived = report.fns.iter().filter(|f| f.origin != Origin::Written).count();
    let examples: usize = report.fns.iter().map(|f| f.checked.examples).sum();
    let cases: usize = report.fns.iter().map(|f| f.checked.cases).sum::<usize>() + report.laws.iter().map(|law| law.cases).sum::<usize>();
    out.push_str(&format!(
        "ok: {} ({} derived), {}; checked {} and {}",
        plural(report.fns.len(), "function"),
        derived,
        plural(report.laws.len(), "law"),
        plural(examples, "example"),
        plural(cases, "generated input")
    ));
    // Where a function or a law has few enough inputs, those were all of them.
    let complete = [(report.fns.iter().filter(|f| f.checked.all && f.checked.cases > 0).count(), "function"), (report.laws.iter().filter(|law| law.all && law.cases > 0).count(), "law")];
    let complete: Vec<String> = complete.into_iter().filter(|(count, _)| *count > 0).map(|(count, word)| plural(count, word)).collect();
    if !complete.is_empty() {
        out.push_str(&format!(" (all there are for {})", complete.join(" and ")));
    }
    if report.searched > 0 {
        out.push_str(&format!("; search tried {}", plural(report.searched as usize, "candidate")));
    }
    if report.llm.calls > 0 {
        let about = if report.llm.estimated { "about " } else { "" };
        out.push_str(&format!("; model: {}, {}{} tokens in, {}{} out", plural(report.llm.calls as usize, "call"), about, group(report.llm.tokens_in), about, group(report.llm.tokens_out)));
    }
    out.push('\n');
    out
}

/// The functions and laws of one file of the program.
fn render_file(report: &Report, file: usize, name_width: usize, engine_width: usize, out: &mut String) {
    for f in report.fns.iter().filter(|f| f.file == file) {
        let origin = match f.origin {
            Origin::Written => "written",
            Origin::Locked => "pinned",
            Origin::Kept => "kept",
            Origin::Derived => "derived",
        };
        let body = if f.origin == Origin::Derived { clip(&f.body, 88) } else { String::new() };
        out.push_str(format!("  {:<8} {:<nw$}  {:<ew$}  {}", origin, f.name, f.engine, body, nw = name_width, ew = engine_width).trim_end());
        out.push('\n');
        for note in &f.notes {
            out.push_str(&format!("  {:<8} {:<nw$}  ({})\n", "", "", clip(note, 100), nw = name_width));
        }
        // Checked on every input there is, which is more than a sample can say.
        if f.checked.all && f.checked.cases > 0 {
            out.push_str(&format!("  {:<8} {:<nw$}  (checked on all {} it accepts)\n", "", "", plural(f.checked.cases, "input"), nw = name_width));
        }
        // What a new body does on inputs the spec does not mention.
        let joined = f.samples.join("; ");
        let lines = if joined.len() <= 90 { vec![joined] } else { f.samples.clone() };
        for sample in lines.iter().filter(|l| !l.is_empty()) {
            out.push_str(&format!("  {:<8} {:<nw$}  so {}\n", "", "", sample, nw = name_width));
        }
    }
    for law in report.laws.iter().filter(|law| law.file == file) {
        let all = if law.all { "all " } else { "" };
        out.push_str(&format!("  {:<8} {:<nw$}  holds on {}{}\n", "law", law.name, all, plural(law.cases, "input"), nw = name_width));
    }
}

/// The contents of a file at a git revision, if it exists there.
fn git_show(rev: &str, file: &str) -> Result<Option<String>, String> {
    // Git is asked from the directory of the file. That directory may be gone
    // from the working tree, as the file may be: then from the nearest one
    // above it that is still there, with the rest of the path.
    let mut dir = Path::new(file).to_path_buf();
    let mut rest: Vec<String> = Vec::new();
    while rest.is_empty() || !(dir.as_os_str().is_empty() || dir.is_dir()) {
        rest.insert(0, dir.file_name().ok_or_else(|| format!("error: {} is not a file\n", file))?.to_string_lossy().to_string());
        dir.pop();
    }
    let dir = if dir.as_os_str().is_empty() { Path::new(".") } else { dir.as_path() };
    let output = Command::new("git").current_dir(dir).args(["show", &format!("{}:./{}", rev, rest.join("/"))]).output().map_err(|e| format!("error: cannot run git: {}\n", e))?;
    Ok(output.status.success().then(|| String::from_utf8_lossy(&output.stdout).to_string()))
}

fn expect_args(args: &Args, count: usize, usage: &str) -> Result<(), String> {
    if args.positional.len() == count + 1 {
        Ok(())
    } else {
        Err(format!("usage: writ {}\n", usage))
    }
}

fn command(args: Args) -> Result<(), String> {
    let name = args.positional.first().map(String::as_str).unwrap_or("help");
    match name {
        "build" => {
            expect_args(&args, 1, "build <file> [--llm] [--loose] [--frozen]")?;
            let mut opts = options(&args)?;
            let built = load(&args.positional[1], &mut opts)?;
            print!("{}", render_report(&built.report));
            if !opts.frozen {
                save_locks(&built.locks)?.iter().for_each(|line| println!("{}", line));
            }
            Ok(())
        }
        "check" => {
            expect_args(&args, 1, "check <file> [--reproduce]")?;
            let mut opts = Options { frozen: true, ..options(&args)? };
            let built = load(&args.positional[1], &mut opts)?;
            print!("{}", render_report(&built.report));
            Ok(())
        }
        "run" | "eval" => {
            expect_args(&args, if name == "run" { 1 } else { 2 }, if name == "run" { "run <file> [--llm] [--frozen] [-- args]" } else { "eval <file> <expr>" })?;
            let mut opts = options(&args)?;
            let built = load(&args.positional[1], &mut opts)?;
            // The program owns standard output; say only what the build changed.
            let changed = built.report.fns.iter().any(|f| matches!(f.origin, Origin::Derived | Origin::Kept));
            if changed || !built.report.warnings.is_empty() {
                eprint!("{}", render_report(&built.report));
            }
            if !opts.frozen {
                save_locks(&built.locks)?.iter().for_each(|line| eprintln!("{}", line));
            }
            if name == "run" {
                driver::run_main(&built, Box::new(RealHost::new(args.program_args.clone())))
            } else {
                println!("{}", driver::eval(&built, &args.positional[2], u64::MAX)?);
                Ok(())
            }
        }
        "show" => {
            expect_args(&args, 1, "show <file>")?;
            let mut opts = Options { frozen: true, ..options(&args)? };
            let built = load(&args.positional[1], &mut opts)?;
            print!("{}", driver::show(&built));
            Ok(())
        }
        "diff" => {
            let limits = options(&args)?.limits;
            let report = match &args.git {
                Some(rev) => {
                    expect_args(&args, 1, "diff --git <rev> <file>")?;
                    let file = &args.positional[1];
                    // The program as it was then: every file of it comes from the revision.
                    let at_rev = |path: &str| git_show(rev, path)?.ok_or_else(|| format!("it does not exist at {}", rev));
                    at_rev(file).map_err(|_| format!("error: {} does not exist at {}\n", file, rev))?;
                    diff(Side { label: &format!("{} at {}", file, rev), root: file, read: &at_rev }, Side { label: file, root: file, read: &read }, limits)?
                }
                None => {
                    expect_args(&args, 2, "diff <old> <new>   or   diff --git <rev> <file>")?;
                    let (old, new) = (&args.positional[1], &args.positional[2]);
                    diff(Side { label: old, root: old, read: &read }, Side { label: new, root: new, read: &read }, limits)?
                }
            };
            print!("{}", report.text);
            let found = |kind: &str, items: &[String]| args.fail_on.iter().any(|k| k == kind) && !items.is_empty();
            if found("capability", &report.risks.capabilities) || found("weaker", &report.risks.weakened) || found("behaviour", &report.risks.behaviour) {
                return Err("error: the change includes what --fail-on forbids\n".to_string());
            }
            Ok(())
        }
        "prompt" => {
            expect_args(&args, 2, "prompt <file> <fn>")?;
            let file = &args.positional[1];
            let (mut module, sources) = writ::load::load(file, &read)?;
            let env = writ::check::check_module(&mut module).map_err(|diags| sources.render_all(&diags))?;
            let f = module.find_fn(&args.positional[2]).ok_or_else(|| format!("error: {} has no function `{}`\n", file, args.positional[2]))?;
            println!("{}\n{}", llm::system_prompt(), llm::user_prompt(&env, &module, f));
            Ok(())
        }
        "help" | "--help" | "-h" => {
            print!("{}", USAGE);
            Ok(())
        }
        "version" | "--version" => {
            println!("writ {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        other => Err(format!("unknown command `{}`\n\n{}", other, USAGE)),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = writ::with_big_stack(move || match parse_args(args).map_err(|e| format!("error: {}\n", e)).and_then(command) {
        Ok(()) => 0,
        Err(message) => {
            eprint!("{}", message);
            if !message.ends_with('\n') {
                eprintln!();
            }
            1
        }
    });
    std::process::exit(code);
}
