//! Checking functions and laws against their specs.
//!
//! Examples are evaluated as written. Contracts are exercised on generated
//! inputs: every input that satisfies `requires` must produce a value without
//! faulting, and that value must satisfy `ensures`. Laws must hold for every
//! generated input.

use crate::ast::*;
use crate::check::ModuleEnv;
use crate::diag::Span;
use crate::gen::{every_case, generate_cases, Pool};
use crate::interp::{Fault, Interp, Program};
use crate::printer::expr_flat;
use crate::types::Type;
use crate::value::{Env, Value};
use std::collections::BTreeMap;
use std::rc::Rc;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Generated inputs per function and per law, where they are sampled.
    pub cases: usize,
    /// Evaluation steps allowed per input.
    pub fuel: u64,
    /// A function or law with at most this many possible inputs is checked on
    /// every one of them instead of on a sample.
    pub exhaustive: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { cases: 200, fuel: 1_000_000, exhaustive: 10_000 }
    }
}

impl Limits {
    /// The same limits for drawing a handful of inputs to look at, where
    /// checking is not the point: at most `cases` of them, sampled or not.
    pub fn sample(self, cases: usize) -> Limits {
        Limits { cases, exhaustive: self.exhaustive.min(cases), ..self }
    }
}

/// The inputs a function or a law is checked on.
pub struct Inputs {
    pub cases: Vec<Vec<Value>>,
    /// True when these are all the inputs the parameters allow, not a sample.
    pub all: bool,
}

/// The range that `requires` clauses confine each Int parameter to, where
/// they do so in plain sight: `n >= 1 && n <= 3999`, one bound on each side.
fn int_bounds(params: &[(String, Type)], requires: &[Expr]) -> BTreeMap<String, (i64, i64)> {
    fn conjuncts<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
        match &e.peel().kind {
            ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
                conjuncts(lhs, out);
                conjuncts(rhs, out);
            }
            _ => out.push(e.peel()),
        }
    }
    let mut ranges: BTreeMap<&str, (Option<i64>, Option<i64>)> = BTreeMap::new();
    let mut clauses = Vec::new();
    requires.iter().for_each(|e| conjuncts(e, &mut clauses));
    for clause in clauses {
        let ExprKind::Binary { op, lhs, rhs } = &clause.kind else { continue };
        // `n >= 1` and `1 <= n` say the same.
        let (name, op, bound) = match (&lhs.peel().kind, &rhs.peel().kind) {
            (ExprKind::Var(name), ExprKind::Int(bound)) => (name, *op, *bound),
            (ExprKind::Int(bound), ExprKind::Var(name)) => (name, op.mirrored(), *bound),
            _ => continue,
        };
        let Some((param, _)) = params.iter().find(|(param, ty)| param == name && *ty == Type::Int) else { continue };
        let (lo, hi) = ranges.entry(param).or_default();
        let (at_least, at_most) = match op {
            BinOp::Ge => (Some(bound), None),
            BinOp::Gt => (bound.checked_add(1), None),
            BinOp::Le => (None, Some(bound)),
            BinOp::Lt => (None, bound.checked_sub(1)),
            BinOp::Eq => (Some(bound), Some(bound)),
            _ => continue,
        };
        *lo = at_least.map(|n| lo.map_or(n, |old| old.max(n))).or(*lo);
        *hi = at_most.map(|n| hi.map_or(n, |old| old.min(n))).or(*hi);
    }
    ranges.into_iter().filter_map(|(name, range)| Some((name.to_string(), (range.0?, range.1?)))).collect()
}

/// Every input, when the types of the parameters and the bounds that
/// `requires` puts on Int parameters leave at most `limits.exhaustive` of
/// them; a generated sample otherwise. `None` when a parameter is a function.
pub fn inputs(env: &ModuleEnv, prog: &Program, name: &str, params: &[(String, Type)], requires: &[Expr], pool: &Pool, limits: Limits) -> Option<Inputs> {
    if !params.is_empty() {
        if let Some(cases) = every_case(env, prog, params, &int_bounds(params, requires), limits.exhaustive) {
            return Some(Inputs { cases, all: true });
        }
    }
    generate_cases(env, prog, name, params, pool, limits.cases).map(|cases| Inputs { cases, all: false })
}

/// A check that did not hold.
#[derive(Clone, Debug, PartialEq)]
pub struct Failure {
    pub headline: String,
    pub details: Vec<String>,
    /// The generated input that exposed the failure, if one did.
    pub input: Option<Vec<Value>>,
    /// The clause that failed, when the failure belongs to one.
    pub span: Option<Span>,
}

impl Failure {
    fn new(headline: String, details: Vec<String>) -> Failure {
        Failure { headline, details, input: None, span: None }
    }

    pub fn render(&self) -> String {
        let mut out = self.headline.clone();
        for d in &self.details {
            out.push_str("\n    ");
            out.push_str(d);
        }
        out
    }
}

/// How much checking a function passed.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Checked {
    pub examples: usize,
    /// Inputs that satisfied `requires` and were run.
    pub cases: usize,
    /// Inputs tried in total.
    pub generated: usize,
    /// True when those were all the inputs the parameters allow, not a
    /// sample: what was checked holds for every input there is.
    pub all: bool,
}

/// `name(arg, …)` as source text.
pub fn call_text(name: &str, args: &[Value]) -> String {
    format!("{}({})", name, args.iter().map(Value::literal).collect::<Vec<_>>().join(", "))
}

pub fn check_example(prog: &Program, example: &Expr, fuel: u64) -> Result<(), Failure> {
    let text = expr_flat(example);
    let mut it = Interp::new(prog);
    let mut eval = |e: &Expr| {
        it.set_fuel(fuel);
        it.eval(e, &Env::empty()).map_err(|fault| Failure::new(format!("example `{}` cannot be evaluated", text), vec![fault.to_string()]))
    };
    let fails = |details| Err(Failure::new(format!("example `{}` does not hold", text), details));
    if let ExprKind::Binary { op: BinOp::Eq, lhs, rhs } = &example.peel().kind {
        let (left, right) = (eval(lhs)?, eval(rhs)?);
        if left == right {
            return Ok(());
        }
        // Say what each side came to, unless the side is that literal already.
        let mut details = Vec::new();
        for (side, value) in [(lhs, left), (rhs, right)] {
            let source = expr_flat(side);
            if source != value.literal() {
                details.push(format!("`{}` is {}", source, value.literal()));
            }
        }
        return fails(details);
    }
    match eval(example)? {
        Value::Bool(true) => Ok(()),
        _ => fails(Vec::new()),
    }
}

fn case_failure(name: &str, args: &[Value], fault: Fault) -> Failure {
    let call = call_text(name, args);
    let failure = match fault {
        Fault::Ensures { func, clause, result } if func == name => Failure::new(format!("`{}` breaks `ensures {}`", name, clause), vec![format!("{} returned {}", call, result)]),
        other => Failure::new(format!("`{}` fails for {}", name, call), vec![other.to_string(), "handle this input, or rule it out with a `requires` clause".to_string()]),
    };
    Failure { input: Some(args.to_vec()), ..failure }
}

/// Checks the examples of a function, then its contract on generated inputs.
/// The function must have a body in `prog`.
pub fn verify_fn(env: &ModuleEnv, prog: &Program, f: &FnDecl, limits: Limits) -> Result<Checked, Failure> {
    for example in &f.examples {
        check_example(prog, example, limits.fuel).map_err(|failure| Failure { span: Some(example.span), ..failure })?;
    }
    let mut checked = Checked { examples: f.examples.len(), ..Checked::default() };
    let sig = &env.fns[&f.name];
    // Functions that perform effects are never run at compile time.
    if !sig.effects.is_empty() {
        return Ok(checked);
    }
    let Some(Inputs { cases, all }) = inputs(env, prog, &f.name, &sig.grounded(), &f.requires, &Pool::of_fn(f), limits) else {
        return Ok(checked);
    };
    checked.generated = cases.len();
    checked.all = all;
    let mut it = Interp::new(prog);
    for args in cases {
        it.set_fuel(limits.fuel);
        match it.requires_hold(&f.name, &args) {
            Ok(true) => {}
            Ok(false) => continue,
            Err(fault) => {
                return Err(Failure::new(format!("a `requires` clause of `{}` cannot be evaluated for {}", f.name, call_text(&f.name, &args)), vec![fault.to_string()]));
            }
        }
        checked.cases += 1;
        if let Err(fault) = it.call_fn(&f.name, args.clone()) {
            return Err(case_failure(&f.name, &args, fault));
        }
    }
    Ok(checked)
}

/// The inputs of a function that it is checked on and that satisfy its
/// `requires` clauses: all there are, or a generated sample.
pub fn valid_inputs(env: &ModuleEnv, prog: &Program, f: &FnDecl, limits: Limits) -> Vec<Vec<Value>> {
    let sig = &env.fns[&f.name];
    let Some(Inputs { cases, .. }) = inputs(env, prog, &f.name, &sig.grounded(), &f.requires, &Pool::of_fn(f), limits) else {
        return Vec::new();
    };
    let mut it = Interp::new(prog);
    cases
        .into_iter()
        .filter(|args| {
            it.set_fuel(limits.fuel);
            it.requires_hold(&f.name, args) == Ok(true)
        })
        .collect()
}

/// Checks a law on every input its `requires` clauses accept: all there are,
/// or a generated sample.
pub fn verify_law(env: &ModuleEnv, prog: &Program, law: &LawDecl, limits: Limits) -> Result<Checked, Failure> {
    let sig = &env.laws[&law.name];
    let mut pool = Pool::default();
    law.requires.iter().chain([&law.body]).for_each(|e| pool.harvest(e));
    let Some(Inputs { cases, all }) = inputs(env, prog, &law.name, &sig.params, &law.requires, &pool, limits) else {
        return Err(Failure::new(format!("law `{}` cannot be checked", law.name), vec!["one of its parameters is a function, and functions cannot be generated".to_string()]));
    };
    let mut checked = Checked { generated: cases.len(), all, ..Checked::default() };
    let names: Vec<Rc<str>> = sig.params.iter().map(|(n, _)| Rc::from(n.as_str())).collect();
    let mut it = Interp::new(prog);
    'cases: for args in &cases {
        let scope = names.iter().zip(args).fold(Env::empty(), |env, (n, v)| env.bind(n, v.clone()));
        let bindings = || names.iter().zip(args).map(|(n, v)| format!("{} = {}", n, v.literal())).collect::<Vec<_>>().join(", ");
        // A law says nothing about the inputs its `requires` rules out.
        for clause in &law.requires {
            it.set_fuel(limits.fuel);
            match it.eval(clause, &scope) {
                Ok(Value::Bool(true)) => {}
                Ok(_) => continue 'cases,
                Err(fault) => return Err(Failure::new(format!("a `requires` clause of law `{}` cannot be evaluated", law.name), vec![format!("for {}: {}", bindings(), fault)])),
            }
        }
        checked.cases += 1;
        it.set_fuel(limits.fuel);
        match it.eval(&law.body, &scope) {
            Ok(Value::Bool(true)) => {}
            Ok(_) => return Err(Failure::new(format!("law `{}` does not hold", law.name), vec![format!("counterexample: {}", bindings())])),
            Err(fault) => return Err(Failure::new(format!("law `{}` cannot be evaluated", law.name), vec![format!("for {}: {}", bindings(), fault)])),
        }
    }
    Ok(checked)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::check_module;
    use crate::diag::render_all;
    use crate::parser::parse_module;

    fn verify(src: &str, name: &str) -> Result<Checked, String> {
        let mut module = parse_module(src).unwrap_or_else(|d| panic!("{}", d.render(src, "test")));
        let env = check_module(&mut module).unwrap_or_else(|d| panic!("{}", render_all(&d, src, "test")));
        let prog = Program::from_module(&module, &env);
        match module.find_fn(name) {
            Some(f) => verify_fn(&env, &prog, f, Limits::default()).map_err(|f| f.render()),
            None => {
                let law = module.laws().find(|l| l.name == name).unwrap();
                verify_law(&env, &prog, law, Limits::default()).map_err(|f| f.render())
            }
        }
    }

    #[test]
    fn passing_function_reports_what_was_checked() {
        let checked = verify("fn clamp01(x: Int) -> Int ensures result >= 0 && result <= 1 example clamp01(5) == 1 example clamp01(-5) == 0 { max(0, min(1, x)) }", "clamp01").unwrap();
        assert_eq!(checked.examples, 2);
        assert!(checked.cases > 20 && checked.cases == checked.generated, "{checked:?}");
    }

    #[test]
    fn failing_example_shows_both_sides() {
        let err = verify("fn double(x: Int) -> Int example double(2) == 2 + 3 { x * 2 }", "double").unwrap_err();
        assert_eq!(err, "example `double(2) == 2 + 3` does not hold\n    `double(2)` is 4\n    `2 + 3` is 5");
        let err = verify("fn double(x: Int) -> Int example double(2) == 5 { x * 2 }", "double").unwrap_err();
        assert_eq!(err, "example `double(2) == 5` does not hold\n    `double(2)` is 4");
        let err = verify("fn pos(x: Int) -> Bool example pos(-1) { x > 0 }", "pos").unwrap_err();
        assert_eq!(err, "example `pos(-1)` does not hold");
        let err = verify("fn inv(x: Int) -> Int example inv(0) == 1 { 1 / x }", "inv").unwrap_err();
        assert_eq!(err, "example `inv(0) == 1` cannot be evaluated\n    division by zero");
    }

    #[test]
    fn generated_inputs_find_contract_violations() {
        let err = verify("fn bump(x: Int) -> Int ensures result > 0 { x + 1 }", "bump").unwrap_err();
        assert!(err.starts_with("`bump` breaks `ensures result > 0`\n    bump("), "{err}");
        let err = verify("fn avg(xs: List<Int>) -> Int { sum(xs) / length(xs) }", "avg").unwrap_err();
        assert_eq!(err, "`avg` fails for avg([])\n    division by zero\n    handle this input, or rule it out with a `requires` clause");
        let checked = verify("fn avg(xs: List<Int>) -> Int requires !is_empty(xs) { sum(xs) / length(xs) }", "avg").unwrap();
        assert!(checked.cases > 20 && checked.cases < checked.generated, "{checked:?}");
    }

    #[test]
    fn a_precondition_broken_by_the_function_itself_is_its_fault() {
        let src = "fn root(x: Int) -> Int requires x >= 0 { x }\nfn f(x: Int) -> Int { root(x - 1) }";
        let err = verify(src, "f").unwrap_err();
        assert!(err.contains("`root` was called outside its contract (requires x >= 0)"), "{err}");
    }

    #[test]
    fn nontermination_is_a_failure_not_a_hang() {
        let err = verify("fn spin(x: Int) -> Int { spin(x) }", "spin").unwrap_err();
        assert!(err.contains("calls nested deeper"), "{err}");
    }

    #[test]
    fn laws_hold_or_give_a_counterexample() {
        assert_eq!(verify("law add_commutes(a: Int, b: Int) { a + b == b + a }", "add_commutes").unwrap().cases, 200);
        let err = verify("law sub_commutes(a: Int, b: Int) { a - b == b - a }", "sub_commutes").unwrap_err();
        assert!(err.starts_with("law `sub_commutes` does not hold\n    counterexample: a = "), "{err}");
        let err = verify("law div(a: Int, b: Int) { a / b * b + a % b == a }", "div").unwrap_err();
        assert!(err.starts_with("law `div` cannot be evaluated\n    for a = 0, b = 0: division by zero"), "{err}");
        assert!(verify("law div(a: Int, b: Int) { b == 0 || a / b * b + a % b == a }", "div").is_ok());
        assert!(verify("law reverse_twice(xs: List<Text>) { reverse(reverse(xs)) == xs }", "reverse_twice").is_ok());
    }

    #[test]
    fn generic_code_is_tested_with_ints_for_its_type_parameters() {
        let checked = verify("fn first_or<T>(xs: List<T>, default: T) -> T ensures contains(xs, result) || result == default { unwrap_or(first(xs), default) }", "first_or").unwrap();
        assert!(checked.cases > 20 && checked.cases == checked.generated && !checked.all, "{checked:?}");
        let err = verify("fn last_or<T>(xs: List<T>, default: T) -> T ensures first(xs) == Some(result) || result == default { unwrap_or(last(xs), default) }", "last_or").unwrap_err();
        assert!(err.starts_with("`last_or` breaks `ensures first(xs) == Some(result) || result == default`\n    last_or(["), "{err}");
        // Where a type with arguments has few values, they are all tried.
        let boxes = "type Box<T> = { value: T }\nfn inner(x: Box<Box<Bool>>) -> Bool ensures result == x.value.value { x.value.value }";
        let checked = verify(boxes, "inner").unwrap();
        assert_eq!((checked.cases, checked.all), (2, true));
        let err = verify(&boxes.replace("{ x.value.value }", "{ false }"), "inner").unwrap_err();
        assert_eq!(err, "`inner` breaks `ensures result == x.value.value`\n    inner(Box(value: Box(value: true))) returned false");
        // A law is stated for a type, and a generic function is used in it at that type.
        let boxed = "type Box<T> = { value: T }\nfn unbox<T>(b: Box<T>) -> T { b.value }\nlaw boxed(x: Text, b: Box<Bool>) { unbox(Box(x)) == x && unbox(Box(b)) == b }";
        assert_eq!(verify(boxed, "boxed").unwrap().cases, 200);
    }

    #[test]
    fn few_enough_inputs_are_all_checked() {
        // 1234 is the one input that breaks the contract. Nothing in the spec
        // points at it, so a sample of 200 passes; all 5001 inputs do not.
        let src = "fn keep(n: Int) -> Int requires n >= 0 && n <= 5000 ensures result * result != 1522756 { n }";
        let mut module = parse_module(src).unwrap();
        let env = check_module(&mut module).unwrap();
        let prog = Program::from_module(&module, &env);
        let keep = module.find_fn("keep").unwrap();
        let sampled = verify_fn(&env, &prog, keep, Limits { exhaustive: 0, ..Limits::default() }).unwrap();
        assert!(!sampled.all && sampled.cases <= 200, "{sampled:?}");
        let err = verify_fn(&env, &prog, keep, Limits::default()).unwrap_err().render();
        assert_eq!(err, "`keep` breaks `ensures result * result != 1522756`\n    keep(1234) returned 1234");

        // Bounds are read off `requires` in either spelling; anything else in it filters.
        let checked = verify("fn f(a: Int, b: Bool) -> Int requires 1 <= a && a < 11 requires a % 2 == 0 { a }", "f").unwrap();
        assert_eq!((checked.generated, checked.cases, checked.all), (20, 10, true));
        // Finite types need no bounds. A type that holds a number, or itself, has no end.
        let types = "type Light = Red | Amber | Green\ntype Pair2 = { a: Light, b: Option<Bool> }\ntype Chain = End | Link(rest: Chain)\n";
        let all = |decl: &str, name: &str| verify(&format!("{types}{decl}"), name).unwrap();
        assert_eq!((all("fn f(p: Pair2) -> Int { 1 }", "f").cases, all("fn f(p: Pair2) -> Int { 1 }", "f").all), (9, true));
        assert!(!all("fn f(c: Chain) -> Int { 1 }", "f").all);
        assert!(!all("fn f(n: Int) -> Int requires n >= 0 { 1 }", "f").all);
        assert!(!all("fn f(n: Int) -> Int requires n >= 0 && n <= 10001 { 1 }", "f").all);
        assert!(!all("fn f(xs: List<Bool>) -> Int { 1 }", "f").all);
    }

    #[test]
    fn a_law_holds_for_the_inputs_its_requires_lets_in() {
        // Without `requires` the law would be asked about b == 0.
        let law = "law div(a: Int, b: Int) requires b != 0 { a / b * b + a % b == a }";
        let checked = verify(law, "div").unwrap();
        assert!(checked.cases > 100 && checked.cases < checked.generated && !checked.all, "{checked:?}");
        // With bounds on every parameter it is checked on all of them.
        let checked = verify("law add_commutes(a: Int, b: Int) requires a >= -20 && a <= 20 && b >= -20 && b <= 20 { a + b == b + a }", "add_commutes").unwrap();
        assert_eq!((checked.cases, checked.all), (41 * 41, true));
        let err = verify("law small(a: Int) requires a >= 0 && a <= 3000 { a * a != 2999 * 2999 }", "small").unwrap_err();
        assert_eq!(err, "law `small` does not hold\n    counterexample: a = 2999");
        let err = verify("law bad(a: Int) requires 10 / a > 1 { a > 0 }", "bad").unwrap_err();
        assert!(err.starts_with("a `requires` clause of law `bad` cannot be evaluated\n    for a = 0: division by zero"), "{err}");
    }
}
