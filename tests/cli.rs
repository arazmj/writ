//! End-to-end tests of the `writ` command against the shipped examples.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Run {
    ok: bool,
    stdout: String,
    stderr: String,
}

fn writ_in(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_writ"));
    command.current_dir(dir).args(args);
    for name in ["WRIT_LLM_CMD", "WRIT_LLM_URL", "WRIT_LLM_MODEL", "WRIT_LLM_KEY", "WRIT_LLM_PARAMS", "WRIT_TRACE_SEARCH"] {
        command.env_remove(name);
    }
    command.envs(env.iter().copied());
    let output = command.output().expect("the writ binary runs");
    Run { ok: output.status.success(), stdout: String::from_utf8_lossy(&output.stdout).to_string(), stderr: String::from_utf8_lossy(&output.stderr).to_string() }
}

fn writ(args: &[&str]) -> Run {
    writ_in(Path::new(env!("CARGO_MANIFEST_DIR")), args, &[])
}

/// A fresh directory for one test, removed when the guard is dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let dir = std::env::temp_dir().join(format!("writ-test-{}-{}", std::process::id(), name));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.0.join(name)).unwrap_or_default()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const SPEC: &str = "fn double(x: Int) -> Int\n  example double(2) == 4\n  example double(5) == 10\n\nfn main() uses io {\n  print(double(21))\n}\n";

#[test]
fn every_example_is_pinned_and_the_search_bodies_reproduce() {
    for example in ["tour", "shop", "shop_v2", "shapes", "recursion", "clock", "trip", "generic", "text", "gcd"] {
        let run = writ(&["check", &format!("examples/{}.writ", example), "--reproduce"]);
        assert!(run.ok, "{example}:\n{}{}", run.stdout, run.stderr);
        assert!(run.stdout.contains("ok: "), "{example}:\n{}", run.stdout);
        assert!(!run.stdout.contains("derived "), "{example} derived something during a check:\n{}", run.stdout);
    }
}

#[test]
fn the_examples_run() {
    let tour = writ(&["run", "examples/tour.writ"]);
    assert_eq!(tour.stdout, "Hello, world!\n42\n2\nWRIT WORKS\n100\n7\n", "{}", tour.stderr);
    let shop = writ(&["run", "examples/shop.writ"]);
    assert_eq!(shop.stdout, "2 x pen\n1 x ink\ntotal $16.65\n3 units\n", "{}", shop.stderr);
    let shapes = writ(&["run", "examples/shapes.writ"]);
    assert!(shapes.stdout.starts_with("circle of area 3.14159\nrectangle of area 6.0\nsquare of area 2.25\n"), "{}{}", shapes.stdout, shapes.stderr);
    let text = writ(&["run", "examples/text.writ"]);
    assert_eq!(text.stdout, "humans-can-follow-the-changes\nMMXXVI\ndict_from([Pair(\"be\", 2), Pair(\"not\", 1), Pair(\"or\", 1), Pair(\"to\", 2)])\ntrue\n", "{}", text.stderr);
    let recursion = writ(&["run", "examples/recursion.writ"]);
    assert_eq!(recursion.stdout, "3628800\n6765\n4\n3\n", "{}", recursion.stderr);
    let gcd = writ(&["run", "examples/gcd.writ"]);
    assert_eq!(gcd.stdout, "21\n", "{}", gcd.stderr);
    // A program of two files: the root says what it imports from the other.
    let trip = writ(&["run", "examples/trip.writ"]);
    assert_eq!(trip.stdout, "Oslo 08:25 -> Bergen 15:05\n", "{}", trip.stderr);
    // One tree type and its functions, used here at Text and at Int.
    let generic = writ(&["run", "examples/generic.writ"]);
    assert_eq!(generic.stdout, "follow the changes\nchanges the follow\n1\n0\n", "{}", generic.stderr);
    let show = writ(&["show", "examples/generic.writ"]);
    assert!(show.stdout.starts_with("type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)\n\nfn first_or<T>(xs: List<T>, default: T) -> T\n"), "{}", show.stdout);
    let eval = writ(&["eval", "examples/generic.writ", "in_order(mirror(Node(Leaf, [1.5], Node(Leaf, [], Leaf))))"]);
    assert_eq!(eval.stdout, "[[], [1.5]]\n", "{}", eval.stderr);
}

#[test]
fn the_diff_of_the_shop_examples_leads_with_the_risks() {
    let run = writ(&["diff", "examples/shop.writ", "examples/shop_v2.writ"]);
    assert!(run.ok, "{}", run.stderr);
    for expected in [
        "  ! capability    main gains fs\n",
        "  ! weaker spec   discount loses `example discount(Percent(25), 1000) == 250`\n",
        "  ~ behaviour     discount, total, receipt now behave differently on some inputs\n",
        "      -   Percent(off) => amount * off / 100\n      +   Percent(off) => amount * min(off, 50) / 100\n",
        "affected  fn total(order: Order) -> Int    (source unchanged)\n",
        "unchanged: 4 functions, 3 types, 2 laws\n",
    ] {
        assert!(run.stdout.contains(expected), "missing {expected:?} in:\n{}", run.stdout);
    }
    assert!(!writ(&["diff", "examples/shop.writ", "examples/shop_v2.writ", "--fail-on", "capability"]).ok);
    assert!(writ(&["diff", "examples/shop.writ", "examples/shop.writ", "--fail-on", "capability,weaker,behaviour"]).stdout.contains("No change in meaning"));
}

#[test]
fn build_pins_and_check_refuses_to_derive() {
    let dir = Scratch::new("build");
    dir.write("a.writ", SPEC);
    let check = writ_in(&dir.0, &["check", "a.writ"], &[]);
    assert!(!check.ok && check.stderr.contains("`double` has no body in the lock file"), "{}", check.stderr);
    assert_eq!(dir.read("a.writ.lock"), "");

    let build = writ_in(&dir.0, &["build", "a.writ"], &[]);
    assert!(build.ok, "{}", build.stderr);
    assert!(build.stdout.contains("  derived  double  search/2  x + x\n"), "{}", build.stdout);
    assert!(build.stdout.contains("wrote a.writ.lock\n"), "{}", build.stdout);
    assert!(dir.read("a.writ.lock").contains("derived double by \"search/2\""));

    // The second build has nothing to do and leaves the lock alone.
    let again = writ_in(&dir.0, &["build", "a.writ"], &[]);
    assert!(again.ok && again.stdout.contains("  pinned   double  search/2\n") && !again.stdout.contains("wrote"), "{}", again.stdout);
    assert!(writ_in(&dir.0, &["check", "a.writ", "--reproduce"], &[]).ok);
    assert_eq!(writ_in(&dir.0, &["run", "a.writ"], &[]).stdout, "42\n");

    // A lock edited by hand to another body that passes is accepted by check,
    // caught by --reproduce, and put right by a fresh build.
    let honest = dir.read("a.writ.lock");
    dir.write("a.writ.lock", &honest.replace("x + x", "x * 2"));
    assert!(writ_in(&dir.0, &["check", "a.writ"], &[]).ok);
    let check = writ_in(&dir.0, &["check", "a.writ", "--reproduce"], &[]);
    assert!(!check.ok && check.stderr.contains("the pinned body of `double` is not what the search engine derives"), "{}", check.stderr);
    assert!(check.stderr.contains("  = pinned:  x * 2\n  = derived: x + x\n  = if the lock file was not edited by hand, run `writ build --fresh`"), "{}", check.stderr);
    assert_eq!(dir.read("a.writ.lock"), honest.replace("x + x", "x * 2"));
    assert!(writ_in(&dir.0, &["build", "a.writ", "--fresh"], &[]).ok);
    assert_eq!(dir.read("a.writ.lock"), honest);

    // A changed spec is caught by check and fixed by build.
    dir.write("a.writ", &SPEC.replace("example double(5) == 10", "example double(5) == 25"));
    let check = writ_in(&dir.0, &["check", "a.writ"], &[]);
    assert!(!check.ok && check.stderr.contains("the pinned body of `double` was derived for a different spec"), "{}", check.stderr);
    let build = writ_in(&dir.0, &["build", "a.writ"], &[]);
    assert!(build.ok && build.stdout.contains("  derived  double  search/2  x * x\n"), "{}{}", build.stdout, build.stderr);
    assert_eq!(writ_in(&dir.0, &["run", "a.writ"], &[]).stdout, "441\n");

    // With no derived function left, the lock file goes away.
    dir.write("a.writ", "fn main() uses io { print(1) }\n");
    assert!(writ_in(&dir.0, &["build", "a.writ"], &[]).stdout.contains("removed a.writ.lock"));
    assert!(!dir.0.join("a.writ.lock").exists());
}

const MATH: &str = "fn half(x: Int) -> Int {\n  x / 2\n}\n\nfn double(x: Int) -> Int\n  example double(2) == 4\n  example double(5) == 10\n";
const APP: &str =
    "import half from \"lib/math.writ\"\n\nfn quarter(x: Int) -> Int\n  calls half\n  example quarter(8) == 2\n  example quarter(20) == 5\n\nfn main() uses io {\n  print(quarter(100))\n}\n";

#[test]
fn a_program_of_several_files_keeps_a_lock_for_each() {
    let dir = Scratch::new("files");
    dir.write("lib/math.writ", MATH);
    dir.write("app.writ", APP);
    let build = writ_in(&dir.0, &["build", "app.writ"], &[]);
    assert!(build.ok, "{}", build.stderr);
    // The report goes file by file, the root first, and each file gets its lock.
    assert!(build.stdout.starts_with("app.writ\n  derived  quarter  search/2  half(half(x))\n"), "{}", build.stdout);
    assert!(build.stdout.contains("\nlib/math.writ\n  written  half\n  derived  double   search/2  x + x\n"), "{}", build.stdout);
    assert!(build.stdout.ends_with("wrote app.writ.lock\nwrote lib/math.writ.lock\n"), "{}", build.stdout);
    assert!(dir.read("app.writ.lock").contains("derived quarter by") && !dir.read("app.writ.lock").contains("double"));
    assert!(dir.read("lib/math.writ.lock").starts_with("// Lock file for math.writ."));
    assert_eq!(writ_in(&dir.0, &["run", "app.writ"], &[]).stdout, "25\n");
    // The other file checks on its own, against the lock the program wrote for it.
    let alone = writ_in(&dir.0, &["check", "lib/math.writ", "--reproduce"], &[]);
    assert!(alone.ok && alone.stdout.starts_with("  written  half\n  pinned   double  search/2\n"), "{}{}", alone.stdout, alone.stderr);
    assert!(writ_in(&dir.0, &["check", "app.writ", "--reproduce"], &[]).ok);
    assert!(writ_in(&dir.0, &["show", "app.writ"], &[]).stdout.starts_with("import half from \"lib/math.writ\"\n\nfn quarter(x: Int) -> Int\n  calls half\n"));
    let prompt = writ_in(&dir.0, &["prompt", "app.writ", "quarter"], &[]);
    assert!(prompt.stdout.contains("Besides the built-ins you may call:\n  fn half(x: Int) -> Int\n"), "{}", prompt.stdout);

    // What a file may use of another is what it imports, and errors point into the right file.
    dir.write("app.writ", &APP.replace("print(quarter(100))", "print(double(quarter(100)))"));
    let check = writ_in(&dir.0, &["check", "app.writ"], &[]);
    assert!(!check.ok && check.stderr.starts_with("error: `double` is not imported here\n  --> app.writ:9:9\n"), "{}", check.stderr);
    assert!(check.stderr.contains("  = add it to the names imported from \"lib/math.writ\"\n"), "{}", check.stderr);
    dir.write("app.writ", &APP.replace("lib/math.writ", "lib/maths.writ"));
    let missing = writ_in(&dir.0, &["check", "app.writ"], &[]);
    assert!(!missing.ok && missing.stderr.starts_with("error: cannot read lib/maths.writ: "), "{}", missing.stderr);
    assert!(missing.stderr.contains("  --> app.writ:1:18\n"), "{}", missing.stderr);
    dir.write("app.writ", APP);

    // A change in the other file is a change to this program: the pin of `quarter` stood on `half` as it was.
    dir.write("lib/math.writ", &MATH.replace("x / 2", "(x + 1) / 2"));
    let check = writ_in(&dir.0, &["check", "app.writ"], &[]);
    assert!(!check.ok && check.stderr.contains("the pinned body of `quarter` was derived for a different spec\n  --> app.writ:3:4\n"), "{}", check.stderr);
    let build = writ_in(&dir.0, &["build", "app.writ"], &[]);
    assert!(build.ok && build.stdout.contains("  derived  quarter  search/2  half(half(x))\n") && build.stdout.ends_with("wrote app.writ.lock\n"), "{}{}", build.stdout, build.stderr);
    assert!(writ_in(&dir.0, &["check", "app.writ"], &[]).ok);

    // A lock speaks for the functions of its own file only. An entry for `double`
    // in the lock of app.writ, where `double` is not declared, counts for nothing:
    // the build goes by the lock of lib/math.writ, and drops the stray entry.
    let own = dir.read("lib/math.writ.lock");
    let stray = own.replace("x + x", "x * 2");
    let entry = &stray[stray.find("\nderived double").unwrap()..];
    dir.write("app.writ.lock", &format!("{}{}", dir.read("app.writ.lock"), entry));
    assert!(writ_in(&dir.0, &["check", "app.writ", "--reproduce"], &[]).ok);
    let build = writ_in(&dir.0, &["build", "app.writ"], &[]);
    assert!(build.ok && build.stdout.ends_with("wrote app.writ.lock\n"), "{}{}", build.stdout, build.stderr);
    assert!(!dir.read("app.writ.lock").contains("double") && dir.read("lib/math.writ.lock") == own);
}

#[test]
fn eval_show_and_prompt() {
    let eval = writ(&["eval", "examples/shop.writ", "money(total(Order([Item(\"pen\", 250, 4)], Flat(100))))"]);
    assert_eq!(eval.stdout, "\"$9.00\"\n", "{}", eval.stderr);
    let fault = writ(&["eval", "examples/shop.writ", "money(-1)"]);
    assert!(!fault.ok && fault.stderr.contains("`money` was called outside its contract (requires cents >= 0)"), "{}", fault.stderr);

    let show = writ(&["show", "examples/shop.writ"]);
    assert!(show.stdout.contains("fn subtotal(order: Order) -> Int\n  calls line_total\n  intent \"Sum of the line totals.\"\n"), "{}", show.stdout);
    assert!(show.stdout.contains("  // body derived by search/2\n{\n  sum(map(order.items, line_total))\n}\n"), "{}", show.stdout);

    let prompt = writ(&["prompt", "examples/shop.writ", "total"]);
    assert!(prompt.stdout.starts_with("You write function bodies in Writ"), "{}", prompt.stdout);
    assert!(prompt.stdout.contains("Besides the built-ins you may call:\n  fn subtotal(order: Order) -> Int — Sum of the line totals.\n"), "{}", prompt.stdout);
    assert!(prompt.stdout.contains("Write the body of:\n\nfn total(order: Order) -> Int\n  intent "), "{}", prompt.stdout);
    assert!(!prompt.stdout.contains("print:"), "effects are not offered to the model");
}

#[test]
fn a_command_can_be_the_model_and_its_answer_is_pinned() {
    let dir = Scratch::new("llm");
    dir.write("f.writ", "fn fact(n: Int) -> Int\n  requires n >= 0 && n <= 15\n  intent \"n factorial\"\n  example fact(0) == 1\n  example fact(5) == 120\n");
    let without = writ_in(&dir.0, &["build", "f.writ", "--budget", "2000"], &[]);
    assert!(!without.ok && without.stderr.contains("model: not enabled (pass --llm to let a language model try)"), "{}", without.stderr);
    let unconfigured = writ_in(&dir.0, &["build", "f.writ", "--llm"], &[]);
    assert!(!unconfigured.ok && unconfigured.stderr.contains("the model engine is not configured"), "{}", unconfigured.stderr);

    // The "model" is a shell command that ignores the prompt and prints a body.
    let command = if cfg!(windows) { "echo if n == 0 { 1 } else { n * fact(n - 1) }" } else { "cat > prompt.txt; printf '```writ\\nif n == 0 { 1 } else { n * fact(n - 1) }\\n```\\n'" };
    let model = [("WRIT_LLM_CMD", command), ("WRIT_LLM_MODEL", "canned")];
    let build = writ_in(&dir.0, &["build", "f.writ", "--llm", "--budget", "2000"], &model);
    assert!(build.ok, "{}{}", build.stdout, build.stderr);
    assert!(build.stdout.contains("  derived  fact  llm:canned  if n == 0 { 1 } else { n * fact(n - 1) }\n"), "{}", build.stdout);
    assert!(build.stdout.contains("model: 1 call, about "), "{}", build.stdout);
    if !cfg!(windows) {
        assert!(dir.read("prompt.txt").contains("Write the body of:\n\nfn fact(n: Int) -> Int\n  intent \"n factorial\"\n  requires n >= 0 && n <= 15\n"));
    }
    assert!(dir.read("f.writ.lock").contains("derived fact by \"llm:canned\""));

    // Pinned: neither a model nor the search is needed again.
    let check = writ_in(&dir.0, &["check", "f.writ"], &[]);
    assert!(check.ok && check.stdout.contains("  pinned   fact  llm:canned\n"), "{}{}", check.stdout, check.stderr);
    assert_eq!(writ_in(&dir.0, &["eval", "f.writ", "fact(10)"], &[]).stdout, "3628800\n");
}

#[test]
fn every_input_is_checked_where_there_are_few() {
    let dir = Scratch::new("all");
    dir.write(
        "p.writ",
        "fn half(p: Int) -> Int\n  requires p >= 0 && p <= 100\n  ensures result * 2 <= p\n{\n  p / 2\n}\n\nlaw halves(p: Int)\n  requires p >= 0 && p <= 100\n{\n  half(p) + half(p) <= p\n}\n",
    );
    let build = writ_in(&dir.0, &["build", "p.writ"], &[]);
    assert!(build.ok, "{}", build.stderr);
    assert_eq!(build.stdout, "  written  half\n                   (checked on all 101 inputs it accepts)\n  law      halves  holds on all 101 inputs\nok: 1 function (0 derived), 1 law; checked 0 examples and 202 generated inputs (all there are for 1 function and 1 law)\n");
    // With the limit below their number, the inputs are sampled.
    let sampled = writ_in(&dir.0, &["build", "p.writ", "--exhaustive", "100"], &[]);
    assert!(sampled.ok && !sampled.stdout.contains("all") && sampled.stdout.contains("  law      halves  holds on "), "{}{}", sampled.stdout, sampled.stderr);
    assert!(writ_in(&dir.0, &["build", "p.writ", "--exhaustive"], &[]).stderr.contains("--exhaustive needs a number"));
    // The listing shows a law's `requires` where the law is.
    assert!(writ_in(&dir.0, &["show", "p.writ"], &[]).stdout.ends_with("law halves(p: Int)\n  requires p >= 0 && p <= 100\n{\n  half(p) + half(p) <= p\n}\n"));
}

#[test]
fn diff_against_a_git_revision() {
    let dir = Scratch::new("git");
    let git = |args: &[&str]| {
        let run = Command::new("git")
            .current_dir(&dir.0)
            .args(args)
            .env("GIT_AUTHOR_NAME", "t")
            .env("GIT_AUTHOR_EMAIL", "t@example.com")
            .env("GIT_COMMITTER_NAME", "t")
            .env("GIT_COMMITTER_EMAIL", "t@example.com")
            .output();
        run.map(|o| o.status.success()).unwrap_or(false)
    };
    if !git(&["init", "--quiet"]) {
        return;
    }
    dir.write("a.writ", SPEC);
    assert!(writ_in(&dir.0, &["build", "a.writ"], &[]).ok);
    assert!(git(&["add", "."]) && git(&["commit", "--quiet", "-m", "first"]));

    dir.write("a.writ", &SPEC.replace("example double(5) == 10", "example double(5) == 25").replace("print(double(21))", "print(double(21))\n  print(now())").replace("uses io", "uses io, clock"));
    assert!(writ_in(&dir.0, &["build", "a.writ"], &[]).ok);
    let run = writ_in(&dir.0, &["diff", "--git", "HEAD", "a.writ"], &[]);
    assert!(run.ok, "{}", run.stderr);
    assert!(run.stdout.starts_with("a.writ at HEAD → a.writ\n"), "{}", run.stdout);
    assert!(run.stdout.contains("  ! capability    main gains clock\n"), "{}", run.stdout);
    assert!(run.stdout.contains("    - example double(5) == 10    ← check removed\n"), "{}", run.stdout);
    assert!(run.stdout.contains("    body:\n      - x + x\n      + x * x\n    behaviour: differs on "), "{}", run.stdout);
    let missing = writ_in(&dir.0, &["diff", "--git", "HEAD", "b.writ"], &[]);
    assert!(!missing.ok && missing.stderr.contains("b.writ does not exist at HEAD"), "{}", missing.stderr);

    // The revision is read for every file of the program, so a change in an
    // imported file shows in the functions that stand on it.
    dir.write("lib/math.writ", MATH);
    dir.write("app.writ", APP);
    assert!(writ_in(&dir.0, &["build", "app.writ"], &[]).ok);
    assert!(git(&["add", "."]) && git(&["commit", "--quiet", "-m", "second"]));
    dir.write("lib/math.writ", &MATH.replace("x / 2", "(x + 1) / 2"));
    assert!(writ_in(&dir.0, &["build", "app.writ"], &[]).ok);
    let run = writ_in(&dir.0, &["diff", "--git", "HEAD", "app.writ"], &[]);
    assert!(run.ok, "{}", run.stderr);
    assert!(run.stdout.contains("  ~ behaviour     half, quarter now behave differently on some inputs\n"), "{}", run.stdout);
    assert!(run.stdout.contains("changed   fn half(x: Int) -> Int\n    body:\n      - x / 2\n      + (x + 1) / 2\n"), "{}", run.stdout);
    assert!(run.stdout.contains("affected  fn quarter(x: Int) -> Int    (source unchanged)\n"), "{}", run.stdout);

    // A file of the old program is found even where its directory is gone since.
    assert!(git(&["add", "."]) && git(&["commit", "--quiet", "-m", "third"]));
    fs::remove_dir_all(dir.0.join("lib")).unwrap();
    dir.write("math.writ", &MATH.replace("x / 2", "(x + 1) / 2"));
    dir.write("app.writ", &APP.replace("lib/math.writ", "math.writ"));
    assert!(writ_in(&dir.0, &["build", "app.writ"], &[]).ok);
    let run = writ_in(&dir.0, &["diff", "--git", "HEAD", "app.writ"], &[]);
    assert!(run.ok && run.stdout.contains("No change in meaning"), "{}{}", run.stdout, run.stderr);
}

#[test]
fn mistakes_on_the_command_line_are_explained() {
    let unknown = writ(&["frobnicate"]);
    assert!(!unknown.ok && unknown.stderr.contains("unknown command `frobnicate`") && unknown.stderr.contains("usage:"), "{}", unknown.stderr);
    assert!(writ(&["build"]).stderr.contains("usage: writ build <file>"));
    assert!(writ(&["build", "nope.writ"]).stderr.contains("cannot read nope.writ"));
    assert!(writ(&["build", "x.writ", "--cases", "many"]).stderr.contains("--cases needs a positive number"));
    assert!(writ(&["build", "x.writ", "--wat"]).stderr.contains("unknown option `--wat`"));
    assert!(writ(&["help"]).stdout.contains("writ diff --git <rev> <file>"));
    assert!(writ(&["--help"]).stdout.contains("usage:"));
    assert_eq!(writ(&["--version"]).stdout, format!("writ {}\n", env!("CARGO_PKG_VERSION")));
}

#[test]
fn deep_recursion_is_a_fault_not_a_crash() {
    let dir = Scratch::new("deep");
    let size = "fn size(xs: List<Int>) -> Int { if is_empty(xs) { 0 } else { 1 + size(drop(xs, 1)) } }\n";
    dir.write("d.writ", &format!("{}fn main() uses io {{ print(size(range(0, 4000))) }}\n", size));
    let run = writ_in(&dir.0, &["run", "d.writ"], &[]);
    assert_eq!(run.stdout, "4000\n", "{}", run.stderr);
    // The generated lists are short, so the build passes; the long list at run time does not fit.
    dir.write("d.writ", &format!("{}fn main() uses io {{ print(size(range(0, 40000))) }}\n", size));
    let run = writ_in(&dir.0, &["run", "d.writ"], &[]);
    assert!(!run.ok && run.stderr.contains("the program stopped: calls nested deeper than 10000"), "{}{}", run.stdout, run.stderr);
    // A function that cannot finish on an input its contract allows does not build at all.
    dir.write("d.writ", "fn forever(n: Int) -> Int requires n == 7 { forever(n) }\n");
    let run = writ_in(&dir.0, &["build", "d.writ"], &[]);
    assert!(!run.ok && run.stderr.contains("`forever` fails for forever(7)") && run.stderr.contains("calls nested deeper than 10000"), "{}", run.stderr);
}
