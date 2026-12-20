//! The fingerprint of a function's spec.
//!
//! A derived body is pinned to exactly the information it was derived from.
//! That information is rendered as canonical text, so that formatting and
//! comments never matter, and hashed:
//!
//! * the *ask* is the question put to the derivation engines: signature,
//!   intent, callable helpers and the types involved;
//! * the *spec* is the ask plus every check the answer must pass, and the
//!   functions those checks run on, as they are now.
//!
//! A body is reused as is while the spec is unchanged. When the ask is the
//! same, an old body is tried first, so tightening a spec that the body
//! already satisfies changes nothing.

use crate::ast::*;
use crate::check::{FnSig, ModuleEnv, TypeDef};
use crate::printer::{expr_flat, fn_clauses, text_literal};
use crate::sha256::sha256_hex;
use crate::types::Type;
use std::collections::{BTreeMap, BTreeSet};

/// Bumped whenever the meaning of existing programs changes.
pub const LANGUAGE: &str = "writ/1";

#[derive(Clone, Debug, PartialEq)]
pub struct Spec {
    pub ask_text: String,
    pub spec_text: String,
    pub ask: String,
    pub spec: String,
}

/// A fingerprint short enough to read and long enough never to collide by accident.
pub fn fingerprint(text: &str) -> String {
    sha256_hex(text.as_bytes())[..20].to_string()
}

fn params_text(params: &[(String, Type)]) -> String {
    params.iter().map(|(n, t)| format!("{}: {}", n, t)).collect::<Vec<_>>().join(", ")
}

/// `<T, U>`, or nothing where there are no type parameters.
fn generics_text(generics: &[String]) -> String {
    match generics {
        [] => String::new(),
        _ => format!("<{}>", generics.join(", ")),
    }
}

/// A signature with every type alias expanded.
pub fn signature_text(sig: &FnSig) -> String {
    let head = format!("fn {}{}({})", sig.name, generics_text(&sig.generics), params_text(&sig.params));
    if sig.ret == Type::Unit {
        head
    } else {
        format!("{} -> {}", head, sig.ret)
    }
}

/// The definition of a declared type with every type alias expanded.
pub fn type_def_text(env: &ModuleEnv, name: &str) -> String {
    let ctors = env.ctors_of(&Type::named(name));
    let head = format!("type {}{}", name, generics_text(env.type_params.get(name).map_or(&[], Vec::as_slice)));
    match env.types.get(name) {
        Some(TypeDef::Record) => format!("{} = {{ {} }}", head, params_text(&ctors[0].fields)),
        _ => {
            let cases: Vec<String> = ctors.iter().map(|c| if c.fields.is_empty() { c.name.clone() } else { format!("{}({})", c.name, params_text(&c.fields)) }).collect();
            let lead = if cases.len() == 1 && ctors[0].fields.is_empty() { "| " } else { "" };
            format!("{} = {}{}", head, lead, cases.join(" | "))
        }
    }
}

/// The laws that mention a function, in the file that declares it. They are
/// checks on it like its own clauses: a body derived for the function must
/// make them hold. A law in another file is checked there, and is no part of
/// this function's spec: the spec is the same whichever program the file is
/// built in.
pub fn laws_about<'a>(module: &'a Module, name: &str) -> Vec<&'a LawDecl> {
    let home = module.find_fn(name).map(|f| module.file_of(f.name_span));
    module.laws().filter(|law| Some(module.file_of(law.name_span)) == home && law.references().iter().any(|n| n == name)).collect()
}

/// A law on one line, with every type alias expanded.
pub fn law_text(env: &ModuleEnv, law: &LawDecl) -> String {
    let requires: String = law.requires.iter().map(|e| format!(" requires {}", expr_flat(e))).collect();
    format!("law {}({}){} {{ {} }}", law.name, params_text(&env.laws[&law.name].params), requires, expr_flat(law.body.peel()))
}

/// A function on one line, with every type alias expanded.
fn fn_text(env: &ModuleEnv, f: &FnDecl) -> String {
    let body = f.body.as_ref().map(|body| format!("{{ {} }}", expr_flat(body.peel())));
    [signature_text(&env.fns[&f.name])].into_iter().chain(fn_clauses(f)).chain(body).collect::<Vec<_>>().join(" ")
}

/// The helper functions a derived body may call, in declaration order.
pub fn helpers<'a>(env: &'a ModuleEnv, f: &FnDecl) -> Vec<&'a FnSig> {
    f.calls.iter().filter_map(|(name, _)| env.fns.get(name)).collect()
}

/// The declared types a function's signature and helpers involve, by name.
pub fn types_involved(env: &ModuleEnv, f: &FnDecl) -> Vec<String> {
    let sig = &env.fns[&f.name];
    let mut roots: Vec<Type> = sig.params.iter().map(|(_, t)| t.clone()).collect();
    roots.push(sig.ret.clone());
    for helper in helpers(env, f) {
        roots.extend(helper.params.iter().map(|(_, t)| t.clone()));
        roots.push(helper.ret.clone());
    }
    env.reachable_types(&roots).into_iter().collect()
}

/// What the checks of `f` stand on: the other functions they can reach, and
/// the laws that shape the derived ones among those. A body that passed on
/// top of one helper has not passed on top of another.
fn grounds<'a>(module: &'a Module, f: &FnDecl, laws: &[&'a LawDecl]) -> (Vec<&'a FnDecl>, Vec<&'a LawDecl>) {
    let mut fns: BTreeMap<&str, &FnDecl> = BTreeMap::new();
    let mut more_laws: BTreeMap<&str, &LawDecl> = BTreeMap::new();
    let mut todo: Vec<String> = f.references().into_iter().chain(laws.iter().flat_map(|law| law.references())).collect();
    while let Some(name) = todo.pop() {
        let Some(g) = module.find_fn(&name).filter(|g| g.name != f.name && !fns.contains_key(g.name.as_str())) else { continue };
        fns.insert(&g.name, g);
        todo.extend(g.references());
        // What a derived function does is also a matter of the laws about it.
        for law in laws_about(module, &g.name).into_iter().filter(|law| g.is_derived() && !laws.iter().any(|l| l.name == law.name)) {
            if more_laws.insert(&law.name, law).is_none() {
                todo.extend(law.references());
            }
        }
    }
    (fns.into_values().collect(), more_laws.into_values().collect())
}

/// The declared types that the given types hold and the given expressions
/// build or take apart, by name.
fn types_among<'e>(env: &ModuleEnv, types: impl IntoIterator<Item = Type>, exprs: impl IntoIterator<Item = &'e Expr>) -> BTreeSet<String> {
    let mut roots: Vec<Type> = types.into_iter().collect();
    let built = exprs.into_iter().flat_map(constructors).filter_map(|ctor| env.ctors.get(&ctor)).map(|ctor| ctor.type_name.clone());
    roots.extend(built.filter(|name| env.types.contains_key(name)).map(|name| Type::named(&name)));
    env.reachable_types(&roots)
}

pub fn spec_of(env: &ModuleEnv, module: &Module, f: &FnDecl) -> Spec {
    let mut ask = vec![LANGUAGE.to_string(), signature_text(&env.fns[&f.name])];
    if let Some(intent) = &f.intent {
        ask.push(format!("intent {}", text_literal(intent)));
    }
    for helper in helpers(env, f) {
        let intent = module.find_fn(&helper.name).and_then(|h| h.intent.as_deref());
        ask.push(match intent {
            Some(text) => format!("calls {} intent {}", signature_text(helper), text_literal(text)),
            None => format!("calls {}", signature_text(helper)),
        });
    }
    let asked = types_involved(env, f);
    ask.extend(asked.iter().map(|name| type_def_text(env, name)));
    let ask_text = ask.join("\n");

    let laws = laws_about(module, &f.name);
    let (ground_fns, ground_laws) = grounds(module, f, &laws);
    let mut checks = vec![ask_text.clone()];
    checks.extend(f.requires.iter().map(|e| format!("requires {}", expr_flat(e))));
    checks.extend(f.ensures.iter().map(|e| format!("ensures {}", expr_flat(e))));
    checks.extend(f.examples.iter().map(|e| format!("example {}", expr_flat(e))));
    checks.extend(laws.iter().map(|law| law_text(env, law)));
    // The types that only the checks involve decide what the checks mean, too.
    let all_laws = || laws.iter().chain(&ground_laws);
    let signatures = ground_fns.iter().flat_map(|g| env.fns[&g.name].params.iter().map(|(_, t)| t.clone()).chain([env.fns[&g.name].ret.clone()]));
    let law_params = all_laws().flat_map(|law| env.laws[&law.name].params.iter().map(|(_, t)| t.clone()));
    let clauses = std::iter::once(f).chain(ground_fns.iter().copied()).flat_map(|g| g.requires.iter().chain(&g.ensures).chain(&g.examples).chain(g.body.as_ref()));
    let clauses = clauses.chain(all_laws().map(|law| &law.body));
    checks.extend(types_among(env, signatures.chain(law_params), clauses).iter().filter(|name| !asked.contains(name)).map(|name| type_def_text(env, name)));
    checks.extend(ground_fns.iter().map(|g| format!("given {}", fn_text(env, g))));
    checks.extend(ground_laws.iter().map(|law| format!("given {}", law_text(env, law))));
    let spec_text = checks.join("\n");

    Spec { ask: fingerprint(&ask_text), spec: fingerprint(&spec_text), ask_text, spec_text }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::check_module;
    use crate::parser::parse_module;

    fn spec(src: &str, name: &str) -> Spec {
        let mut module = parse_module(src).unwrap();
        let env = check_module(&mut module).unwrap();
        spec_of(&env, &module, module.find_fn(name).unwrap())
    }

    const BASE: &str = r#"
type Money = Int
type Item = { name: Text, price: Money, qty: Int }
type Unrelated = { x: Int }
fn line(item: Item) -> Money intent "price times quantity" { item.price * item.qty }
fn total(items: List<Item>) -> Money
  calls line
  intent "Sum of the line totals."
  ensures result >= 0
  example total([]) == 0
"#;

    #[test]
    fn spec_text_is_canonical() {
        let s = spec(BASE, "total");
        assert_eq!(
            s.spec_text,
            "writ/1\nfn total(items: List<Item>) -> Int\nintent \"Sum of the line totals.\"\ncalls fn line(item: Item) -> Int intent \"price times quantity\"\ntype Item = { name: Text, price: Int, qty: Int }\nensures result >= 0\nexample total([]) == 0\ngiven fn line(item: Item) -> Int intent \"price times quantity\" { item.price * item.qty }"
        );
        assert_eq!(s.spec.len(), 20);
        assert_ne!(s.spec, s.ask);
    }

    #[test]
    fn layout_and_comments_do_not_change_the_fingerprint() {
        let reformatted = BASE.replace("  calls line\n", "  // helpers\n      calls   line\n").replace("total([]) == 0", "total( [ ] )==0  // empty");
        assert_ne!(reformatted, BASE);
        assert_eq!(spec(BASE, "total"), spec(&reformatted, "total"));
        let unrelated = BASE.replace("type Unrelated = { x: Int }", "type Unrelated = { x: Int, y: Int }\nfn other(x: Int) -> Int { x }");
        assert_eq!(spec(BASE, "total"), spec(&unrelated, "total"));
    }

    #[test]
    fn checks_change_the_spec_but_not_the_ask() {
        let more = format!("{}  example total([Item(\"a\", 2, 3)]) == 6\n", BASE);
        let (a, b) = (spec(BASE, "total"), spec(&more, "total"));
        assert_eq!(a.ask, b.ask);
        assert_ne!(a.spec, b.spec);
    }

    #[test]
    fn a_law_about_a_function_is_one_of_its_checks() {
        let with_law = format!("{}law never_negative(items: List<Item>) {{ total(items) >= 0 || length(items) > 0 }}\nlaw unrelated(x: Int) {{ x == x }}\n", BASE);
        let (a, b) = (spec(BASE, "total"), spec(&with_law, "total"));
        assert_eq!(a.ask, b.ask);
        assert_ne!(a.spec, b.spec);
        assert!(b.spec_text.contains("\nlaw never_negative(items: List<Item>) { total(items) >= 0 || length(items) > 0 }\ngiven "), "{}", b.spec_text);
        assert_eq!(spec(BASE, "line").spec, spec(&with_law, "line").spec);
    }

    #[test]
    fn a_law_is_a_check_on_the_functions_of_its_own_file() {
        let spec_in = |files: &[(&str, &str)]| {
            let (mut module, _) = crate::load::load(files[0].0, &crate::load::in_memory(files)).unwrap();
            let env = check_module(&mut module).unwrap();
            spec_of(&env, &module, module.find_fn("f").unwrap())
        };
        let lib = "fn f(x: Int) -> Int example f(1) == 1\nlaw here(x: Int) { f(x) == x }\n";
        let app = "import f from \"lib.writ\"\nlaw there(x: Int) { f(x) + 0 == x }\n";
        let (alone, imported) = (spec_in(&[("lib.writ", lib)]), spec_in(&[("app.writ", app), ("lib.writ", lib)]));
        assert!(alone.spec_text.contains("\nlaw here(x: Int) { f(x) == x }"), "{}", alone.spec_text);
        // The spec of a function is the same in every program its file is part of:
        // that is what lets the file keep one lock.
        assert_eq!(alone, imported);
    }

    #[test]
    fn types_that_only_the_checks_involve_are_part_of_the_spec() {
        let source = |marker: &str| format!("type Marker = {}\nfn f(x: Int) -> Int ensures result == x\nlaw pick(m: Marker) {{ f(1) == 1 || m == m }}\n", marker);
        let (a, b) = (spec(&source("| A"), "f"), spec(&source("A | B"), "f"));
        assert_eq!(a.ask, b.ask);
        assert_ne!(a.spec, b.spec);
        assert!(a.spec_text.ends_with("\nlaw pick(m: Marker) { f(1) == 1 || m == m }\ntype Marker = | A"), "{}", a.spec_text);
        // So is a type that a clause builds a value of.
        let built = "type Unit2 = | U\nfn g(x: Int) -> Int ensures to_text(U) == \"U\" || result == x";
        assert!(spec(built, "g").spec_text.ends_with("\ntype Unit2 = | U"));
    }

    #[test]
    fn what_the_checks_stand_on_is_part_of_the_spec() {
        let base = spec(BASE, "total");
        assert!(base.spec_text.ends_with("\ngiven fn line(item: Item) -> Int intent \"price times quantity\" { item.price * item.qty }"), "{}", base.spec_text);
        // The body of a helper is not part of the question, but a body that passed on top of it has not passed on top of another.
        let other = spec(&BASE.replace("item.price * item.qty", "item.qty * item.price"), "total");
        assert_eq!(base.ask, other.ask);
        assert_ne!(base.spec, other.spec);
        // The same goes for what a helper calls, for a function that only a law ties this one to, and for a law about a derived helper.
        let deeper = "fn a(x: Int) -> Int { x }\nfn b(x: Int) -> Int { a(x) }\nfn c(x: Int) -> Int example c(1) == 1\nfn d(x: Int) -> Int example d(1) == 1\n\
                      fn f(x: Int) -> Int calls b, c example f(1) == 1\nlaw ties(x: Int) { f(x) == d(x) }\nlaw shapes(x: Int) { c(x) == x }\n";
        let text = spec(deeper, "f").spec_text;
        for line in [
            "given fn a(x: Int) -> Int { x }",
            "given fn b(x: Int) -> Int { a(x) }",
            "given fn c(x: Int) -> Int example c(1) == 1",
            "given fn d(x: Int) -> Int example d(1) == 1",
            "law ties(x: Int) { f(x) == d(x) }",
            "given law shapes(x: Int) { c(x) == x }",
        ] {
            assert!(text.lines().any(|l| l == line), "missing {line:?} in:\n{text}");
        }
        assert!(!text.contains("given fn f("), "{text}");
        // A parameter that shares a function's name is not a reference to the function.
        let shadowed = "fn a(x: Int) -> Int { x }\nfn f(a: Int) -> Int ensures result == a";
        assert!(!spec(shadowed, "f").spec_text.contains("given"), "{}", spec(shadowed, "f").spec_text);
    }

    #[test]
    fn everything_the_engines_see_changes_the_ask() {
        let base = spec(BASE, "total");
        for (from, to) in [
            ("Sum of the line totals.", "Sum of the line totals, in cents."),
            ("price times quantity", "price times quantity, never negative"),
            ("qty: Int }", "qty: Int, taxed: Bool }"),
            ("name: Text, price: Money", "name: Option<Text>, price: Money"),
            ("fn total(items: List<Item>)", "fn total(things: List<Item>)"),
            ("fn line(item: Item) -> Money", "fn line(it: Item) -> Money"),
        ] {
            let changed = BASE.replace(from, to).replace("item.price * item.qty", if to.starts_with("fn line") { "it.price * it.qty" } else { "item.price * item.qty" });
            assert_ne!(changed, BASE, "{from}");
            assert_ne!(spec(&changed, "total").ask, base.ask, "{from} -> {to}");
        }
        // An alias is part of the ask through what it stands for, not its name.
        let renamed = BASE.replace("Money", "Cents");
        assert_eq!(spec(&renamed, "total").ask, base.ask);
    }

    #[test]
    fn prints_type_definitions() {
        let mut module = parse_module("type Shape = Circle(radius: Float) | Dot\ntype One = | Only\ntype P = { at: Pair<Int, Int> }").unwrap();
        let env = check_module(&mut module).unwrap();
        assert_eq!(type_def_text(&env, "Shape"), "type Shape = Circle(radius: Float) | Dot");
        assert_eq!(type_def_text(&env, "One"), "type One = | Only");
        assert_eq!(type_def_text(&env, "P"), "type P = { at: Pair<Int, Int> }");
    }

    #[test]
    fn type_parameters_are_part_of_what_is_asked() {
        let source = "type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)\ntype Both<A, B> = { a: A, b: List<B> }\nfn size<T>(t: Tree<T>) -> Int example size(Leaf) == 0\n";
        let mut module = parse_module(source).unwrap();
        let env = check_module(&mut module).unwrap();
        assert_eq!(type_def_text(&env, "Both"), "type Both<A, B> = { a: A, b: List<B> }");
        let ask = spec(source, "size").ask_text;
        assert_eq!(ask, "writ/1\nfn size<T>(t: Tree<T>) -> Int\ntype Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)");
    }
}
