//! Semantic diff: what changed in meaning between two versions of a program.
//!
//! A textual diff shows which lines changed. This shows what a reviewer needs
//! to decide on: which promises were added or dropped, which capabilities
//! were gained, and on which inputs the program now behaves differently. The
//! last is not read off the code: both versions are run on the same generated
//! inputs and their results compared.

use crate::ast::*;
use crate::check::ModuleEnv;
use crate::driver::{build_files, references, Built, Options};
use crate::gen::{generate_cases, Pool};
use crate::interp::Interp;
use crate::load::Read;
use crate::printer::{body_pretty, fn_clauses, law_flat, text_literal};
use crate::spec::{signature_text, type_def_text};
use crate::types::Type;
use crate::value::Value;
use crate::verify::inputs;
use crate::verify::{call_text, Limits};
use std::collections::BTreeSet;

/// One version of a program: its root file, and where its files are read from.
pub struct Side<'a> {
    /// What the report calls this version.
    pub label: &'a str,
    pub root: &'a str,
    pub read: Read<'a>,
}

/// What a reviewer should look at first.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Risks {
    /// Functions that may now perform an effect they could not before.
    pub capabilities: Vec<String>,
    /// Checks that were removed, or domains that were narrowed.
    pub weakened: Vec<String>,
    /// Functions whose results differ on some input.
    pub behaviour: Vec<String>,
}

pub struct DiffReport {
    pub text: String,
    pub risks: Risks,
    /// False when the two versions mean the same.
    pub changed: bool,
}

fn clip(text: &str, width: usize) -> String {
    if text.chars().count() <= width {
        text.to_string()
    } else {
        format!("{}…", text.chars().take(width - 1).collect::<String>())
    }
}

fn plural(n: usize, word: &str) -> String {
    format!("{} {}{}", n, word, if n == 1 { "" } else { "s" })
}

/// The body a function runs with, one statement per line: written, or derived and pinned.
fn body_lines(built: &Built, f: &FnDecl) -> Vec<String> {
    let body = match (&f.body, built.lock.get(&f.name)) {
        (Some(body), _) => body,
        (None, Some(entry)) => &entry.body,
        (None, None) => return Vec::new(),
    };
    body_pretty(body, 0).lines().map(str::to_string).collect()
}

/// Breaks a long line at spaces; continuation lines get `indent`.
fn wrap(text: &str, indent: &str, width: usize) -> String {
    let mut out = String::new();
    let mut column = 0;
    for word in text.split(' ') {
        let len = word.chars().count();
        if column > 0 && column + 1 + len > width {
            out.push('\n');
            out.push_str(indent);
            column = 0;
        } else if column > 0 {
            out.push(' ');
            column += 1;
        }
        out.push_str(word);
        column += len;
    }
    out
}

/// The lines removed from `old` and added in `new`, in order.
fn line_diff(old: &[String], new: &[String]) -> Vec<String> {
    // Longest common subsequence; bodies are short, so the table is small.
    let mut lcs = vec![vec![0usize; new.len() + 1]; old.len() + 1];
    for i in (0..old.len()).rev() {
        for j in (0..new.len()).rev() {
            lcs[i][j] = if old[i] == new[j] { lcs[i + 1][j + 1] + 1 } else { lcs[i + 1][j].max(lcs[i][j + 1]) };
        }
    }
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while i < old.len() || j < new.len() {
        if i < old.len() && j < new.len() && old[i] == new[j] {
            i += 1;
            j += 1;
        } else if j == new.len() || (i < old.len() && lcs[i + 1][j] >= lcs[i][j + 1]) {
            out.push(format!("- {}", old[i]));
            i += 1;
        } else {
            out.push(format!("+ {}", new[j]));
            j += 1;
        }
    }
    out
}

fn kind(built: &Built, f: &FnDecl) -> String {
    match built.lock.get(&f.name) {
        Some(entry) => format!("derived by {}", entry.engine),
        None => "written".to_string(),
    }
}

/// Lines present on one side only, in order.
fn only_in<'a>(these: &'a [String], those: &[String]) -> Vec<&'a String> {
    these.iter().filter(|line| !those.contains(line)).collect()
}

enum Behaviour {
    /// The inputs compared, and whether they were all there are.
    Same(usize, bool),
    Differs {
        total: usize,
        differing: usize,
        witnesses: Vec<String>,
        narrowed: usize,
        widened: usize,
        all: bool,
    },
    NotCompared(String),
}

/// "all 12 inputs" when nothing was left out, "200 generated inputs" for a sample.
fn inputs_text(count: usize, all: bool) -> String {
    if all {
        format!("all {}", plural(count, "input"))
    } else {
        plural(count, "generated input")
    }
}

/// Runs both versions of a function on the same inputs: on every input
/// there is when both versions have few enough, on generated ones otherwise.
fn compare_behaviour(old: &Built, new: &Built, old_f: &FnDecl, new_f: &FnDecl, changes: &Pool, limits: Limits) -> Behaviour {
    let (old_sig, new_sig) = (&old.env.fns[&old_f.name], &new.env.fns[&new_f.name]);
    if !old_sig.effects.is_empty() || !new_sig.effects.is_empty() {
        return Behaviour::NotCompared("it performs effects".to_string());
    }
    let types = |sig: &crate::check::FnSig| sig.params.iter().map(|(_, t)| t.clone()).chain([sig.ret.clone()]).collect::<Vec<Type>>();
    if types(old_sig) != types(new_sig) {
        return Behaviour::NotCompared("its signature changed".to_string());
    }
    let shape = |env: &ModuleEnv, sig: &crate::check::FnSig| env.reachable_types(&types(sig)).iter().map(|n| type_def_text(env, n)).collect::<Vec<_>>();
    if shape(&old.env, old_sig) != shape(&new.env, new_sig) {
        return Behaviour::NotCompared("the types it works on changed".to_string());
    }
    let mut pool = Pool::of_fn(new_f);
    pool.merge(&Pool::of_fn(old_f));
    pool.merge(changes);
    let every = |built: &Built, f: &FnDecl, sig: &crate::check::FnSig| inputs(&built.env, &built.program, &f.name, &sig.grounded(), &f.requires, &pool, limits).filter(|found| found.all);
    let (cases, all) = match (every(new, new_f, new_sig), every(old, old_f, old_sig)) {
        // Few enough inputs on both sides to try them all: nothing is left to chance.
        (Some(after), Some(before)) => {
            let mut cases = after.cases;
            cases.extend(before.cases);
            cases.sort();
            cases.dedup();
            (cases, true)
        }
        _ => match generate_cases(&new.env, &new.program, &new_f.name, &new_sig.grounded(), &pool, limits.cases) {
            Some(cases) => (cases, false),
            None => return Behaviour::NotCompared("it takes a function, and functions cannot be generated".to_string()),
        },
    };
    let (mut old_it, mut new_it) = (Interp::new(&old.program), Interp::new(&new.program));
    let outcome = |it: &mut Interp, name: &str, args: &[Value]| -> Option<Result<Value, String>> {
        it.set_fuel(limits.fuel);
        match it.requires_hold(name, args) {
            Ok(true) => {}
            _ => return None,
        }
        it.set_fuel(limits.fuel);
        Some(it.call_fn(name, args.to_vec()).map_err(|fault| fault.to_string()))
    };
    let show = |r: &Result<Value, String>| match r {
        Ok(v) => v.literal(),
        Err(fault) => format!("fails ({})", fault),
    };
    let (mut total, mut differing, mut narrowed, mut widened) = (0, 0, 0, 0);
    let mut witnesses: Vec<String> = Vec::new();
    for args in &cases {
        match (outcome(&mut old_it, &old_f.name, args), outcome(&mut new_it, &new_f.name, args)) {
            (None, None) => {}
            (Some(_), None) => narrowed += 1,
            (None, Some(_)) => widened += 1,
            (Some(before), Some(after)) => {
                total += 1;
                if before != after {
                    differing += 1;
                    witnesses.push(format!("{}: {} → {}", call_text(&new_f.name, args), show(&before), show(&after)));
                }
            }
        }
    }
    if differing == 0 && narrowed == 0 && widened == 0 {
        return Behaviour::Same(total, all);
    }
    // The shortest witnesses are the easiest to read.
    witnesses.sort_by_key(|w| w.chars().count());
    witnesses.truncate(2);
    Behaviour::Differs { total, differing, witnesses, narrowed, widened, all }
}

/// Compares two versions of a program, every file of it.
pub fn diff(old: Side, new: Side, limits: Limits) -> Result<DiffReport, String> {
    let options = || Options { limits, ..Options::default() };
    let old_built = build_files(old.root, old.read, &mut options()).map_err(|e| format!("{} does not build, so there is nothing to compare against:\n\n{}", old.label, e.message))?;
    let new_built = build_files(new.root, new.read, &mut options()).map_err(|e| format!("{} does not build:\n\n{}", new.label, e.message))?;
    let (o, n) = (&old_built, &new_built);
    let mut risks = Risks::default();
    let mut sections: Vec<String> = Vec::new();
    let mut unchanged = (0usize, 0usize, 0usize);

    // Types, and the names given to types.
    let declared = |env: &ModuleEnv, name: &String| match env.aliases.get(name) {
        Some(stands_for) => Some(format!("type {} = {}", name, stands_for)),
        None => env.types.contains_key(name).then(|| type_def_text(env, name)),
    };
    let names = |env: &'_ ModuleEnv| env.types.keys().chain(env.aliases.keys()).cloned().collect::<Vec<_>>();
    for name in names(&o.env).into_iter().chain(names(&n.env)).collect::<BTreeSet<String>>() {
        match (declared(&o.env, &name), declared(&n.env, &name)) {
            (Some(b), Some(a)) if b == a => unchanged.1 += 1,
            (Some(b), Some(a)) => sections.push(format!("changed   {}\n       was {}\n", a, b)),
            (None, Some(a)) => sections.push(format!("added     {}\n", a)),
            (Some(b), None) => sections.push(format!("removed   {}\n", b)),
            (None, None) => {}
        }
    }

    // The literals of everything that was edited are the inputs most likely to
    // show a difference, also in functions that merely depend on the edits.
    let mut changes = Pool::default();
    for f in n.module.fns() {
        let before = o.module.find_fn(&f.name);
        if before.is_none_or(|b| fn_clauses(b) != fn_clauses(f) || body_lines(o, b) != body_lines(n, f)) {
            changes.merge(&Pool::of_fn(f));
            if let Some(entry) = n.lock.get(&f.name) {
                changes.harvest(&entry.body);
            }
        }
    }
    for f in o.module.fns() {
        let after = n.module.find_fn(&f.name);
        if after.is_none_or(|a| fn_clauses(a) != fn_clauses(f) || body_lines(n, a) != body_lines(o, f)) {
            changes.merge(&Pool::of_fn(f));
            if let Some(entry) = o.lock.get(&f.name) {
                changes.harvest(&entry.body);
            }
        }
    }

    // Functions, in the order of the new version, then the removed ones.
    let mut touched: BTreeSet<String> = BTreeSet::new();
    let mut later: Vec<(&FnDecl, &FnDecl)> = Vec::new();
    for new_f in n.module.fns() {
        let sig = signature_text(&n.env.fns[&new_f.name]);
        let Some(old_f) = o.module.find_fn(&new_f.name) else {
            let mut out = format!("added     {}    ({})\n", sig, kind(n, new_f));
            for clause in fn_clauses(new_f) {
                out.push_str(&format!("    {}\n", wrap(&clause, "        ", 110)));
            }
            if new_f.is_derived() {
                for line in body_lines(n, new_f) {
                    out.push_str(&format!("    body  {}\n", line));
                }
            }
            if !new_f.uses.is_empty() {
                risks.capabilities.push(format!("{} (new) uses {}", new_f.name, n.env.fns[&new_f.name].effects.join(", ")));
            }
            touched.insert(new_f.name.clone());
            sections.push(out);
            continue;
        };
        let mut lines: Vec<String> = Vec::new();
        let old_sig = signature_text(&o.env.fns[&old_f.name]);
        if old_sig != sig {
            lines.push(format!("signature was  {}", old_sig));
        }
        let (old_fx, new_fx) = (&o.env.fns[&old_f.name].effects, &n.env.fns[&new_f.name].effects);
        for effect in only_in(new_fx, old_fx) {
            lines.push(format!("+ uses {}    ← new capability", effect));
            risks.capabilities.push(format!("{} gains {}", new_f.name, effect));
        }
        for effect in only_in(old_fx, new_fx) {
            lines.push(format!("- uses {}", effect));
        }
        if old_f.intent != new_f.intent {
            let show = |i: &Option<String>| wrap(&i.as_deref().map(text_literal).unwrap_or_else(|| "(none)".to_string()), "            ", 100);
            lines.push(format!("intent  {}", show(&old_f.intent)));
            lines.push(format!("     →  {}", show(&new_f.intent)));
        }
        let clauses = |f: &FnDecl| fn_clauses(f).into_iter().filter(|c| !c.starts_with("uses ") && !c.starts_with("intent ")).collect::<Vec<_>>();
        let (old_clauses, new_clauses) = (clauses(old_f), clauses(new_f));
        for clause in only_in(&new_clauses, &old_clauses) {
            let narrows = clause.starts_with("requires ");
            lines.push(format!("+ {}{}", wrap(clause, "        ", 110), if narrows { "    ← narrows what callers may pass" } else { "" }));
            if narrows {
                risks.weakened.push(format!("{} gains a `requires`", new_f.name));
            }
        }
        for clause in only_in(&old_clauses, &new_clauses) {
            let check = clause.starts_with("ensures ") || clause.starts_with("example ");
            lines.push(format!("- {}{}", wrap(clause, "        ", 110), if check { "    ← check removed" } else { "" }));
            if check {
                risks.weakened.push(format!("{} loses `{}`", new_f.name, clip(clause, 60)));
            }
        }
        let (old_kind, new_kind) = (kind(o, old_f), kind(n, new_f));
        if old_kind != new_kind {
            lines.push(format!("was {}, now {}", old_kind, new_kind));
        }
        let body_changes = line_diff(&body_lines(o, old_f), &body_lines(n, new_f));
        if !body_changes.is_empty() {
            lines.push("body:".to_string());
            lines.extend(body_changes.into_iter().map(|l| format!("  {}", l)));
        }
        if lines.is_empty() {
            later.push((old_f, new_f));
            continue;
        }
        touched.insert(new_f.name.clone());
        let mut out = format!("changed   {}\n", sig);
        for line in lines {
            out.push_str(&format!("    {}\n", line));
        }
        match compare_behaviour(o, n, old_f, new_f, &changes, limits) {
            Behaviour::Same(total, all) => out.push_str(&format!("    behaviour: identical on {}\n", inputs_text(total, all))),
            Behaviour::NotCompared(why) => out.push_str(&format!("    behaviour: not compared ({})\n", why)),
            Behaviour::Differs { total, differing, witnesses, narrowed, widened, all } => {
                out.push_str(&behaviour_lines(total, differing, &witnesses, narrowed, widened, all, ""));
                if differing > 0 {
                    risks.behaviour.push(new_f.name.clone());
                }
                if narrowed > 0 {
                    risks.weakened.push(format!("{} rejects inputs it used to accept", new_f.name));
                }
            }
        }
        sections.push(out);
    }
    for old_f in o.module.fns() {
        if n.module.find_fn(&old_f.name).is_none() {
            touched.insert(old_f.name.clone());
            let checks = old_f.examples.len() + old_f.ensures.len();
            sections.push(format!("removed   {}\n", signature_text(&o.env.fns[&old_f.name])));
            if checks > 0 {
                risks.weakened.push(format!("{} is removed, with its {}", old_f.name, plural(checks, "check")));
            }
        }
    }

    // Functions whose source did not change may still behave differently,
    // because something they use did.
    let refs = references(&n.module, &n.env);
    for (old_f, new_f) in later {
        match compare_behaviour(o, n, old_f, new_f, &changes, limits) {
            Behaviour::Differs { total, differing, witnesses, narrowed, widened, all } => {
                let mut reach: BTreeSet<String> = BTreeSet::new();
                let mut todo: Vec<String> = refs[&new_f.name].iter().cloned().collect();
                while let Some(name) = todo.pop() {
                    if reach.insert(name.clone()) {
                        todo.extend(refs.get(&name).into_iter().flatten().cloned());
                    }
                }
                let through: Vec<String> = reach.iter().filter(|r| touched.contains(*r) && **r != new_f.name).cloned().collect();
                let via = if through.is_empty() { String::new() } else { format!(", through {}", through.join(", ")) };
                let mut out = format!("affected  {}    (source unchanged)\n", signature_text(&n.env.fns[&new_f.name]));
                out.push_str(&behaviour_lines(total, differing, &witnesses, narrowed, widened, all, &via));
                if differing > 0 {
                    risks.behaviour.push(new_f.name.clone());
                }
                if narrowed > 0 {
                    risks.weakened.push(format!("{} rejects inputs it used to accept", new_f.name));
                }
                sections.push(out);
            }
            _ => unchanged.0 += 1,
        }
    }

    // Laws.
    let law_text = law_flat;
    for law in n.module.laws() {
        match o.module.laws().find(|l| l.name == law.name) {
            Some(before) if law_text(before) == law_text(law) => unchanged.2 += 1,
            Some(before) => {
                sections.push(format!("changed   {}\n       was {}\n", clip(&law_text(law), 150), clip(&law_text(before), 150)));
                risks.weakened.push(format!("law {} was rewritten", law.name));
            }
            None => sections.push(format!("added     {}\n", clip(&law_text(law), 150))),
        }
    }
    for law in o.module.laws() {
        if !n.module.laws().any(|l| l.name == law.name) {
            sections.push(format!("removed   {}    ← check removed\n", clip(&law_text(law), 150)));
            risks.weakened.push(format!("law {} is removed", law.name));
        }
    }

    let changed = !sections.is_empty();
    let mut text = format!("{} → {}\n\n", old.label, new.label);
    if !changed {
        text.push_str("No change in meaning: the two versions declare the same types, functions and laws, with the same specs and bodies.\n");
        return Ok(DiffReport { text, risks, changed });
    }
    let mut headline = Vec::new();
    for item in &risks.capabilities {
        headline.push(format!("  ! capability    {}", item));
    }
    for item in &risks.weakened {
        headline.push(format!("  ! weaker spec   {}", item));
    }
    if !risks.behaviour.is_empty() {
        headline.push(format!("  ~ behaviour     {} now {} differently on some inputs", risks.behaviour.join(", "), if risks.behaviour.len() == 1 { "behaves" } else { "behave" }));
    }
    if headline.is_empty() {
        headline.push("  nothing was weakened, no capability was added, and no behaviour changed on the inputs tried".to_string());
    }
    text.push_str(&headline.join("\n"));
    text.push_str("\n\n");
    text.push_str(&sections.join("\n"));
    text.push_str(&format!("\nunchanged: {}, {}, {}\n", plural(unchanged.0, "function"), plural(unchanged.1, "type"), plural(unchanged.2, "law")));
    Ok(DiffReport { text, risks, changed })
}

fn behaviour_lines(total: usize, differing: usize, witnesses: &[String], narrowed: usize, widened: usize, all: bool, via: &str) -> String {
    let mut out = String::new();
    let some = |count: usize| plural(count, if all { "input" } else { "generated input" });
    if differing > 0 {
        out.push_str(&format!("    behaviour: differs on {} of {}{}\n", differing, inputs_text(total, all), via));
        for w in witnesses {
            out.push_str(&format!("        {}\n", clip(w, 200)));
        }
    } else {
        out.push_str(&format!("    behaviour: identical on {} accepted by both\n", inputs_text(total, all)));
    }
    if narrowed > 0 {
        out.push_str(&format!("    domain: {} accepted before are now rejected by `requires`\n", some(narrowed)));
    }
    if widened > 0 {
        out.push_str(&format!("    domain: {} rejected before are now accepted\n", some(widened)));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::in_memory;

    const V1: &str = r#"
type Item = { name: Text, price: Int, qty: Int }

fn line_total(item: Item) -> Int
  intent "Price times quantity."
  example line_total(Item("pen", 300, 2)) == 600
  example line_total(Item("ink", 150, 3)) == 450

fn total(items: List<Item>) -> Int
  calls line_total
  intent "Sum of the line totals."
  example total([Item("pen", 300, 2), Item("ink", 150, 1)]) == 750
  example total([]) == 0

fn report(items: List<Item>) -> Text { "total: " + to_text(total(items)) }

fn main() uses io { print(report([Item("pen", 300, 2)])) }

law empty_is_free(x: Int) { total([]) == 0 }
"#;

    /// Compares two programs given as files held in memory; the first file of each is its root.
    fn compare(old: &[(&str, &str)], new: &[(&str, &str)]) -> Result<DiffReport, String> {
        let (before, after) = (in_memory(old), in_memory(new));
        diff(Side { label: "before", root: old[0].0, read: &before }, Side { label: "after", root: new[0].0, read: &after }, Limits::default())
    }

    fn run(old: &str, new: &str) -> DiffReport {
        compare(&[("before", old)], &[("after", new)]).unwrap_or_else(|e| panic!("{}", e))
    }

    #[test]
    fn layout_and_comments_are_no_change() {
        let reformatted =
            V1.replace("  calls line_total\n", "  // uses the helper\n      calls line_total\n").replace("fn report(items: List<Item>) -> Text { ", "fn report(items: List<Item>) -> Text {\n  ");
        assert_ne!(reformatted, V1);
        let report = run(V1, &reformatted);
        assert!(!report.changed, "{}", report.text);
        assert!(report.text.contains("No change in meaning"), "{}", report.text);
        assert_eq!(report.risks, Risks::default());
    }

    #[test]
    fn a_behaviour_change_is_measured_and_traced_to_its_dependants() {
        let new = V1.replace("Price times quantity.", "Price times quantity, plus 1 per unit for packing.").replace("== 600", "== 602").replace("== 450", "== 453").replace("== 750", "== 753");
        let report = run(V1, &new);
        let text = &report.text;
        assert!(text.contains("changed   fn line_total(item: Item) -> Int\n    intent  \"Price times quantity.\"\n         →  \"Price times quantity, plus 1 per unit for packing.\""), "{text}");
        assert!(text.contains("    + example line_total(Item(\"pen\", 300, 2)) == 602\n"), "{text}");
        assert!(text.contains("    - example line_total(Item(\"pen\", 300, 2)) == 600    ← check removed\n"), "{text}");
        assert!(text.contains("    body:\n      - item.price * item.qty\n      + "), "{text}");
        assert!(text.contains("    behaviour: differs on "), "{text}");
        // `report` was not edited, but it prints a different total now.
        assert!(text.contains("affected  fn report(items: List<Item>) -> Text    (source unchanged)\n    behaviour: differs on "), "{text}");
        assert!(text.contains(", through line_total, total\n"), "{text}");
        assert_eq!(report.risks.behaviour, ["line_total", "total", "report"]);
        assert!(report.risks.weakened.iter().any(|w| w.starts_with("line_total loses `example")), "{:?}", report.risks);
        assert!(text.contains("  ~ behaviour     line_total, total, report now behave differently on some inputs"), "{text}");
    }

    #[test]
    fn new_capabilities_and_dropped_checks_lead_the_report() {
        let new = V1
            .replace(
                "fn main() uses io { print(report([Item(\"pen\", 300, 2)])) }",
                "fn main() uses io, fs {\n  print(report([Item(\"pen\", 300, 2)]))\n  let saved = write_file(\"report.txt\", \"x\")\n}",
            )
            .replace("law empty_is_free(x: Int) { total([]) == 0 }", "")
            .replace("  example total([]) == 0\n", "");
        let report = run(V1, &new);
        let text = &report.text;
        assert_eq!(report.risks.capabilities, ["main gains fs"]);
        assert!(text.contains("  ! capability    main gains fs\n"), "{text}");
        assert!(text.contains("  ! weaker spec   total loses `example total([]) == 0`\n"), "{text}");
        assert!(text.contains("  ! weaker spec   law empty_is_free is removed\n"), "{text}");
        assert!(text.contains("changed   fn main()\n    + uses fs    ← new capability\n"), "{text}");
        assert!(text.contains("    behaviour: not compared (it performs effects)\n"), "{text}");
        assert!(text.contains("removed   law empty_is_free(x: Int) { total([]) == 0 }    ← check removed\n"), "{text}");
        assert!(report.risks.behaviour.is_empty(), "{:?}", report.risks);
    }

    #[test]
    fn strengthening_a_spec_changes_nothing_else() {
        let new = V1.replace("  example total([]) == 0\n", "  example total([]) == 0\n  example total([Item(\"a\", 2, 2)]) == 4\n  ensures result == sum(map(items, line_total))\n");
        let report = run(V1, &new);
        assert_eq!(report.risks, Risks::default(), "{}", report.text);
        assert!(report.text.contains("nothing was weakened, no capability was added, and no behaviour changed on the inputs tried"), "{}", report.text);
        assert!(report.text.contains("    + ensures result == sum(map(items, line_total))\n"), "{}", report.text);
        assert!(report.text.contains("    behaviour: identical on "), "{}", report.text);
        assert!(report.text.contains("unchanged: 3 functions, 1 type, 1 law"), "{}", report.text);
    }

    #[test]
    fn additions_removals_and_narrowed_domains() {
        let new = V1
            .replace("fn report(items: List<Item>) -> Text { \"total: \" + to_text(total(items)) }", "fn how_many(items: List<Item>) -> Int { length(items) }")
            .replace("report([Item(\"pen\", 300, 2)])", "how_many([])")
            .replace("fn line_total(item: Item) -> Int\n", "fn line_total(item: Item) -> Int\n  requires item.qty >= 0\n");
        let new = new.replace("fn total(items: List<Item>) -> Int\n", "fn total(items: List<Item>) -> Int\n  requires all(items, i => i.qty >= 0)\n");
        let report = run(V1, &new);
        let text = &report.text;
        assert!(text.contains("added     fn how_many(items: List<Item>) -> Int    (written)\n"), "{text}");
        assert!(text.contains("removed   fn report(items: List<Item>) -> Text\n"), "{text}");
        assert!(text.contains("    + requires item.qty >= 0    ← narrows what callers may pass\n"), "{text}");
        assert!(text.contains("    domain: "), "{text}");
        assert!(report.risks.weakened.contains(&"line_total gains a `requires`".to_string()), "{:?}", report.risks);
        assert!(report.risks.weakened.contains(&"line_total rejects inputs it used to accept".to_string()), "{:?}", report.risks);
    }

    #[test]
    fn changes_that_no_changed_line_shows() {
        // A function nobody touched accepts less, because its `requires` calls one that changed.
        let old = "fn helper(x: Int) -> Int { x }\nfn caller(x: Int) -> Int requires helper(x) == x { x }";
        let report = run(old, &old.replace("{ x }\n", "{ x + 1 }\n"));
        assert_eq!(report.risks.weakened, ["caller rejects inputs it used to accept"], "{}", report.text);
        assert!(report.text.contains("affected  fn caller(x: Int) -> Int    (source unchanged)\n    behaviour: identical on 0 generated inputs accepted by both\n    domain: "), "{}", report.text);
        // A removed function leaves its literals behind as inputs worth trying.
        let old = "fn hidden(x: Int) -> Int { if x == 123456789 { 1 } else { 0 } }\nfn f(x: Int) -> Int { hidden(x) }";
        let report = run(old, "fn f(x: Int) -> Int { 0 }");
        assert_eq!(report.risks.behaviour, ["f"], "{}", report.text);
        assert!(report.text.contains("f(123456789): 1 → 0"), "{}", report.text);
        // A name that now stands for another type is a change, used or not.
        let report = run("type Count = Int", "type Count = Text");
        assert!(report.changed && report.text.contains("changed   type Count = Text\n       was type Count = Int\n"), "{}", report.text);
    }

    #[test]
    fn a_change_in_one_file_shows_in_the_files_that_import_from_it() {
        let lib = "fn half(x: Int) -> Int { x / 2 }\n";
        let app = "import half from \"lib.writ\"\nfn quarter(x: Int) -> Int { half(half(x)) }\n";
        let rounding_up = lib.replace("x / 2", "(x + 1) / 2");
        let report = compare(&[("app.writ", app), ("lib.writ", lib)], &[("app.writ", app), ("lib.writ", &rounding_up)]).unwrap();
        assert_eq!(report.risks.behaviour, ["half", "quarter"], "{}", report.text);
        assert!(report.text.contains("changed   fn half(x: Int) -> Int\n    body:\n      - x / 2\n      + (x + 1) / 2\n"), "{}", report.text);
        assert!(report.text.contains("affected  fn quarter(x: Int) -> Int    (source unchanged)\n    behaviour: differs on "), "{}", report.text);
        assert!(report.text.contains(", through half\n"), "{}", report.text);
        // Moving a function to another file changes nothing it means.
        let moved = compare(&[("app.writ", app), ("lib.writ", lib)], &[("all.writ", "fn half(x: Int) -> Int { x / 2 }\nfn quarter(x: Int) -> Int { half(half(x)) }\n")]).unwrap();
        assert!(!moved.changed, "{}", moved.text);
    }

    #[test]
    fn generic_functions_are_compared_at_ints() {
        let old = "type Box<T> = { value: T }\nfn first_or<T>(xs: List<T>, default: Box<T>) -> T { unwrap_or(first(xs), default.value) }";
        let report = run(old, &old.replace("first(xs)", "last(xs)"));
        assert_eq!(report.risks.behaviour, ["first_or"], "{}", report.text);
        assert!(report.text.contains("changed   fn first_or<T>(xs: List<T>, default: Box<T>) -> T\n    body:\n"), "{}", report.text);
        assert!(report.text.contains("    behaviour: differs on "), "{}", report.text);
        // The parameters of a type are part of what it is.
        let report = run(old, &old.replace("type Box<T> = { value: T }", "type Box<T> = { value: T, spare: Option<T> }").replace("default.value", "unwrap_or(default.spare, default.value)"));
        assert!(report.text.contains("changed   type Box<T> = { value: T, spare: Option<T> }\n       was type Box<T> = { value: T }\n"), "{}", report.text);
        assert!(report.text.contains("    behaviour: not compared (the types it works on changed)\n"), "{}", report.text);
    }

    #[test]
    fn few_inputs_are_compared_one_by_one() {
        let old = "fn tier(p: Int) -> Text requires p >= 0 && p <= 100 { if p >= 50 { \"high\" } else { \"low\" } }";
        // Written differently, the same on every input: that is a proof, not a sample.
        let report = run(old, &old.replace("p >= 50", "p > 49"));
        assert!(report.text.contains("    behaviour: identical on all 101 inputs\n"), "{}", report.text);
        assert_eq!(report.risks, Risks::default());
        // A moved boundary is counted exactly.
        let report = run(old, &old.replace("p >= 50", "p >= 60"));
        assert!(report.text.contains("    behaviour: differs on 10 of all 101 inputs\n        tier(50): \"high\" → \"low\"\n"), "{}", report.text);
        // So is a narrowed domain.
        let report = run(old, &old.replace("p <= 100", "p <= 90"));
        assert!(report.text.contains("    behaviour: identical on all 91 inputs accepted by both\n    domain: 10 inputs accepted before are now rejected by `requires`\n"), "{}", report.text);
        assert_eq!(report.risks.weakened, ["tier gains a `requires`", "tier rejects inputs it used to accept"], "{}", report.text);
        // A law's `requires` is part of the law.
        let law = "fn f(x: Int) -> Int { x }\nlaw small(x: Int) requires x >= 0 && x <= 9 { f(x) < 10 }";
        let report = run(law, &law.replace("x <= 9", "x <= 5"));
        assert!(report.text.contains("changed   law small(x: Int) requires x >= 0 && x <= 5 { f(x) < 10 }\n       was law small(x: Int) requires x >= 0 && x <= 9 { f(x) < 10 }\n"), "{}", report.text);
    }

    #[test]
    fn written_bodies_are_compared_line_by_line() {
        let new = V1.replace("fn main() uses io { print(report([Item(\"pen\", 300, 2)])) }", "fn main() uses io {\n  print(\"report\")\n  print(report([Item(\"pen\", 300, 2)]))\n}");
        let report = run(V1, &new);
        assert!(report.text.contains("changed   fn main()\n    body:\n      + print(\"report\")\n    behaviour: not compared"), "{}", report.text);
        let lines = |text: &str| text.lines().map(str::to_string).collect::<Vec<_>>();
        assert_eq!(line_diff(&lines("a\nb\nc\nd"), &lines("a\nx\nc\nd\ne")), ["- b", "+ x", "+ e"]);
        assert!(line_diff(&lines("a\nb"), &lines("a\nb")).is_empty());
        assert_eq!(wrap("one two three four", "  ", 9), "one two\n  three\n  four");
    }

    #[test]
    fn a_version_that_does_not_build_is_reported_as_such() {
        let broken = format!("{}\nfn same(x: Int) -> Int example same(1) == 2 {{ x }}\n", V1);
        let err = compare(&[("before", V1)], &[("after", &broken)]).err().unwrap();
        assert!(err.starts_with("after does not build:"), "{err}");
    }
}
