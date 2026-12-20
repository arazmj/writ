//! The search engine: a deterministic program synthesizer.
//!
//! Given the spec of a function, it enumerates expressions from small to
//! large and offers the first ones that satisfy the spec on a handful of
//! inputs ("worlds"): the inputs of the examples plus a few generated ones.
//! The caller then verifies each offer in full.
//!
//! Three ideas keep this cheap:
//!
//! * terms are built bottom-up and typed, so only well-typed code exists;
//! * two terms that agree on every world are interchangeable, so only the
//!   first (cheapest) is kept;
//! * lambda bodies are enumerated once per list they could be applied to,
//!   with one world per list element.
//!
//! "Small" is measured by cost, a fixed prior over code: everyday operations
//! are cheap, unusual ones dear, and an operation the intent mentions by name
//! ("sum", "greater", "sorted") gets a discount. The prior only orders the
//! candidates. It never decides whether one is correct; the spec does.
//!
//! Nothing here depends on time, hashing order or the machine: the same spec
//! always yields the same body, and the work is bounded by a count of
//! evaluated candidates rather than by a clock.

use crate::ast::*;
use crate::builtins;
use crate::check::ModuleEnv;
use crate::diag::Span;
use crate::gen::{Gen, Pool, Rng};
use crate::interp::{Fault, Interp, Program};
use crate::parser::parse_expr;
use crate::printer::expr_flat;
use crate::types::{Con, Scheme, Type};
use crate::value::{Env, Value};
use crate::verify::{call_text, valid_inputs, Limits};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::rc::Rc;

/// Recorded in lock files; bumped whenever the engine could answer differently.
pub const ENGINE: &str = "search/2";

/// True for the name of any version of this engine, as recorded in a lock file.
pub fn is_search(engine: &str) -> bool {
    engine.starts_with("search/")
}

const MIN_WORLDS: usize = 6;
/// Worlds wanted for each case of a parameter that a `match` may split on.
const CASE_WORLDS: usize = 4;
/// Generated worlds wanted on top of the examples for a case that holds
/// values of its own type: there a body calls itself, and examples say least.
const NESTED_CASE_PROBES: usize = 3;
const EVAL_FUEL: u64 = 20_000;
/// Lists up to this cost are mapped and filtered over.
const SITE_MAX_COST: u32 = 5;
const MAX_BODY_COST: u32 = 10;
const MAX_SITE_WORLDS: usize = 48;
const MAX_RESTARTS: u32 = 5;
const VAR_COST: u32 = 1;
/// Constants found everywhere: 0, 1, the empty text, the empty list.
const COMMON_CONST_COST: u32 = 2;
/// Any other constant the spec never mentions is a magic number: possible, but dear.
const CONST_COST: u32 = 3;
const IF_COST: u32 = 3;
/// How much further the search looks for a second answer once it has one.
const ALTERNATIVE_EVALS: u64 = 40_000;
/// A `match` on a parameter is tried once plain bodies up to this cost have failed.
const SPLIT_AFTER: u32 = 8;
/// What it costs a body to call the function it belongs to.
const REC_COST: u32 = 1;
/// The most such a call may cost, arguments included: the arguments are small steps down.
const REC_MAX_COST: u32 = 10;
/// A body that calls itself needs a way out. An `if` with a base case and a
/// test that together cost no more than this comes with the call at no charge.
const BASE_CASE_COST: u32 = 8;

#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// Candidate evaluations allowed for one function.
    pub evals: u64,
    /// Most expensive body considered.
    pub max_cost: u32,
}

impl Default for Budget {
    fn default() -> Budget {
        Budget { evals: 400_000, max_cost: 26 }
    }
}

type Vals = Rc<Vec<Option<Value>>>;
type Known = Rc<BTreeMap<Vec<Value>, Value>>;
/// For each world, the arguments of every call a term makes to the function being derived.
type Calls = Rc<Vec<Vec<Vec<Value>>>>;
/// One case of a `match`: the worlds it covers, and its answers with their values there.
type CaseAnswers = (Vec<usize>, Vec<(Arm, Vals)>);

#[derive(Clone, Debug)]
enum Op {
    Builtin(usize),
    Binary(BinOp),
    Not,
    Neg,
    User(String),
    Field(String),
    /// A constructor; `true` when its arguments are written with field names.
    Ctor(String, bool),
    With(String),
    /// A call of the function being derived, from inside its own body.
    Rec(String),
}

struct Comp {
    op: Op,
    params: Vec<Type>,
    ret: Type,
    generics: usize,
    commutative: bool,
    cost: u32,
}

#[derive(Clone, Copy, PartialEq)]
enum Hof {
    Map,
    Filter,
    Any,
    All,
    Count,
    Find,
    SortBy,
}

impl Hof {
    const ALL: [Hof; 7] = [Hof::Map, Hof::Filter, Hof::Any, Hof::All, Hof::Count, Hof::Find, Hof::SortBy];

    fn name(self) -> &'static str {
        match self {
            Hof::Map => "map",
            Hof::Filter => "filter",
            Hof::Any => "any",
            Hof::All => "all",
            Hof::Count => "count",
            Hof::Find => "find",
            Hof::SortBy => "sort_by",
        }
    }

    /// Words in an intent that suggest this operation.
    fn cues(self) -> &'static str {
        match self {
            Hof::Map => "each every",
            Hof::Filter => "only keep filter those where which",
            Hof::Any => "any some",
            Hof::All => "all every",
            Hof::Count => "count many number",
            Hof::Find => "find first",
            Hof::SortBy => "sort sorted order ordered by",
        }
    }
}

/// Which types terms may have. Keeping this tight keeps the search small.
struct Universe {
    float: bool,
    text: bool,
    /// The declared types the function works on, with their type arguments.
    named: Vec<Type>,
    /// Types that appear in the signature are allowed whatever their shape.
    given: Vec<Type>,
}

impl Universe {
    fn allows(&self, t: &Type) -> bool {
        if self.given.contains(t) {
            return true;
        }
        match t {
            Type::Int | Type::Bool => true,
            Type::Float => self.float,
            Type::Text => self.text,
            Type::Named(..) => self.named.contains(t),
            Type::App(Con::List | Con::Option, args) => t.depth() <= 2 && self.allows(&args[0]),
            _ => false,
        }
    }
}

struct Setup {
    comps: Vec<Comp>,
    /// Constants: type, value, source, cost.
    leaves: Vec<(Type, Value, Expr, u32)>,
    /// What each higher-order call costs, lambda included.
    hof_costs: [u32; 7],
    universe: Universe,
    ret: Type,
    /// Record fields the intent names; a body is expected to read them.
    named_fields: Vec<String>,
    /// What the examples say the function returns, by its arguments. This is
    /// all that is known of a call the body makes to the function itself.
    known: Known,
}

struct Term {
    expr: Rc<Expr>,
    ty: Type,
    cost: u32,
    vals: Vals,
    /// Mentions no variable at all.
    closed: bool,
    /// Mentions the variable of the lambda being built.
    uses_var: bool,
    /// Worlds where the value rests on a guess: it needs a result of the
    /// function itself that no example gives. The value there serves to tell
    /// terms apart and is never taken for the truth.
    pending: u64,
    /// Set when the term calls the function being derived: what it calls it with.
    calls: Option<Calls>,
}

impl Term {
    /// A term that does not call the function being derived.
    fn plain(expr: Rc<Expr>, ty: Type, cost: u32, vals: Vals, closed: bool, uses_var: bool) -> Term {
        Term { expr, ty, cost, vals, closed, uses_var, pending: 0, calls: None }
    }

    /// Whether the term calls the function being derived.
    fn rec(&self) -> bool {
        self.calls.is_some()
    }
}

/// What every enumeration step needs.
struct Tools<'s, 'i, 'p> {
    setup: &'s Setup,
    it: &'i mut Interp<'p>,
    budget: &'s mut u64,
}

impl Tools<'_, '_, '_> {
    fn spend(&mut self) -> bool {
        if *self.budget == 0 {
            return false;
        }
        *self.budget -= 1;
        true
    }
}

/// A list term whose elements lambda bodies are enumerated over.
struct Site {
    list: usize,
    elem: Type,
    var: String,
    inner: Enumerator,
}

struct Enumerator {
    worlds: usize,
    terms: Vec<Term>,
    /// Term ids by type, then by cost. Ordered, so enumeration is deterministic.
    index: BTreeMap<Type, Vec<Rc<Vec<usize>>>>,
    seen: HashSet<(Type, Vals, u64)>,
    /// The highest cost that has been enumerated.
    level: u32,
    vars: Vec<usize>,
    sites: Vec<Site>,
    nested: bool,
    /// The arguments of the function on each world. Absent inside a lambda,
    /// where a body does not call its own function.
    inputs: Option<Rc<Vec<Vec<Value>>>>,
    /// Parts of example inputs for which no example says what the function returns.
    missed: BTreeSet<Vec<Value>>,
}

/// What a call of the function itself gives, as far as the examples say.
enum Recall {
    Known(Value),
    /// The call is sound, but no example gives its result.
    Unknown,
    /// The arguments are no smaller than the function's own: it would not end.
    Never,
}

/// A stand-in for a result of the function that no example gives: arbitrary,
/// but the same for the same arguments. With it, two bodies that use the
/// result differently come out different, which is all it is for.
fn guess(env: &ModuleEnv, prog: &Program, name: &str, ret: &Type, call: &[Value]) -> Option<Value> {
    let seed = Rng::seed_from(&call_text(name, call));
    match ret {
        // Large enough not to pass for 0, 1 or any number a spec is likely to name.
        Type::Int => Some(Value::Int(1000 + (seed % 8999) as i64)),
        _ => Gen::new(env, prog, seed, &Pool::default()).value(&ret.grounded(), 6),
    }
}

/// A measure of size. A body may call its own function only on arguments
/// that are smaller by it, which is what makes the calls come to an end.
fn weight(v: &Value) -> u128 {
    let sum = |parts: &mut dyn Iterator<Item = u128>| parts.fold(0u128, u128::saturating_add);
    match v {
        Value::Int(n) => n.unsigned_abs() as u128,
        Value::Text(s) => s.chars().count() as u128,
        Value::List(items) => sum(&mut items.iter().map(|item| 1 + weight(item))),
        Value::Data(d) => 1 + sum(&mut d.fields.iter().map(weight)),
        Value::Dict(d) => sum(&mut d.iter().map(|(k, v)| 1 + weight(k).saturating_add(weight(v)))),
        Value::Unit | Value::Bool(_) | Value::Float(_) | Value::Func(_) => 0,
    }
}

fn weights(values: &[Value]) -> u128 {
    values.iter().map(weight).fold(0u128, u128::saturating_add)
}

fn match_type(pattern: &Type, concrete: &Type, binds: &mut [Option<Type>]) -> bool {
    match (pattern, concrete) {
        (Type::Gen(i), _) => match &binds[*i as usize] {
            Some(bound) => bound == concrete,
            None => {
                binds[*i as usize] = Some(concrete.clone());
                true
            }
        },
        (Type::App(c1, a1), Type::App(c2, a2)) => c1 == c2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(p, c)| match_type(p, c, binds)),
        (Type::Named(n1, a1), Type::Named(n2, a2)) => n1 == n2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(p, c)| match_type(p, c, binds)),
        _ => pattern == concrete,
    }
}

fn bound(t: &Type, binds: &[Option<Type>]) -> Type {
    match t {
        Type::Gen(i) => binds[*i as usize].clone().unwrap_or_else(|| t.clone()),
        Type::App(con, args) => Type::App(*con, args.iter().map(|a| bound(a, binds)).collect()),
        Type::Named(name, args) => Type::Named(name.clone(), args.iter().map(|a| bound(a, binds)).collect()),
        _ => t.clone(),
    }
}

/// The ways to write `total` as an ordered sum of `parts` positive numbers.
fn splits(total: u32, parts: usize) -> Vec<Vec<u32>> {
    fn go(total: u32, parts: usize, prefix: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
        if parts == 1 {
            prefix.push(total);
            out.push(prefix.clone());
            prefix.pop();
            return;
        }
        for first in 1..=total - (parts as u32 - 1) {
            prefix.push(first);
            go(total - first, parts - 1, prefix, out);
            prefix.pop();
        }
    }
    let mut out = Vec::new();
    if parts > 0 && total >= parts as u32 {
        go(total, parts, &mut Vec::new(), &mut out);
    }
    out
}

fn lambda_expr(var: &str, body: Expr) -> Expr {
    // `x => f(x)` is just `f`.
    if let ExprKind::Call { callee, args } = &body.kind {
        if let ([Expr { kind: ExprKind::Var(arg), .. }], ExprKind::Var(_)) = (args.as_slice(), &callee.kind) {
            if arg == var {
                return (**callee).clone();
            }
        }
    }
    Expr::synth(ExprKind::Lambda(Rc::new(LambdaDef { params: vec![LambdaParam { name: Rc::from(var), ty: None, span: Span::NONE }], body })))
}

/// Rewrites `a + (b + c)` as `a + b + c`.
fn left_nested(e: Expr) -> Expr {
    match e.kind {
        ExprKind::Binary { op: BinOp::Add, lhs, rhs } => match rhs.kind {
            ExprKind::Binary { op: BinOp::Add, lhs: middle, rhs: last } => Expr::binary(BinOp::Add, left_nested(Expr::binary(BinOp::Add, *lhs, *middle)), *last),
            kind => Expr::binary(BinOp::Add, *lhs, Expr::new(kind, rhs.span)),
        },
        kind => Expr::new(kind, e.span),
    }
}

/// A readable name for the element of a list: `items` gives `item`.
fn element_name(list: &Expr, taken: &[String]) -> String {
    let base = match &list.kind {
        ExprKind::Var(name) | ExprKind::Field { name, .. } => name.strip_suffix('s').filter(|s| !s.is_empty()).map(str::to_string),
        _ => None,
    };
    let mut candidates: Vec<String> = base.into_iter().collect();
    candidates.extend(["x", "y", "z", "e", "elem", "elem2", "elem3"].iter().map(|s| s.to_string()));
    candidates.into_iter().find(|c| !taken.contains(c) && builtins::lookup(c).is_none()).unwrap_or_else(|| "elem9".to_string())
}

fn apply(tools: &mut Tools, op: &Op, args: Vec<Value>) -> Result<Value, Fault> {
    tools.it.set_fuel(EVAL_FUEL);
    match op {
        Op::Builtin(index) => (builtins::BUILTINS[*index].imp)(tools.it, &args),
        Op::Binary(op) => {
            let mut args = args.into_iter();
            let (a, b) = (args.next().unwrap(), args.next().unwrap());
            match (op, a, b) {
                (BinOp::And, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a && b)),
                (BinOp::Or, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a || b)),
                (op, a, b) => tools.it.binary(*op, a, b),
            }
        }
        Op::Not => match &args[0] {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            _ => Err(Fault::Other("not a Bool".to_string())),
        },
        Op::Neg => match &args[0] {
            Value::Int(n) => n.checked_neg().map(Value::Int).ok_or_else(|| crate::interp::overflow("-")),
            Value::Float(x) => Ok(Value::Float(-x)),
            _ => Err(Fault::Other("not a number".to_string())),
        },
        Op::User(name) => tools.it.call_fn(name, args),
        Op::Field(name) => match &args[0] {
            Value::Data(d) => d.ctor.fields.iter().position(|f| f == name).map(|i| d.fields[i].clone()).ok_or_else(|| Fault::Other("no such field".to_string())),
            _ => Err(Fault::Other("not a record".to_string())),
        },
        Op::Ctor(name, _) => match tools.it.prog.ctors.get(name) {
            Some(ctor) => Ok(Value::data(ctor.clone(), args)),
            None => Err(Fault::Other("no such constructor".to_string())),
        },
        Op::With(field) => {
            let mut args = args.into_iter();
            match (args.next(), args.next()) {
                (Some(Value::Data(d)), Some(v)) => {
                    let i = d.ctor.fields.iter().position(|f| f == field).ok_or_else(|| Fault::Other("no such field".to_string()))?;
                    let mut fields = d.fields.clone();
                    fields[i] = v;
                    Ok(Value::data(d.ctor.clone(), fields))
                }
                _ => Err(Fault::Other("not a record".to_string())),
            }
        }
        // Its value comes from the examples, not from running anything.
        Op::Rec(name) => Err(Fault::NotDerived(name.clone())),
    }
}

fn build_expr(setup_env: &ModuleEnv, op: &Op, args: Vec<Expr>) -> Expr {
    let mut args = args.into_iter();
    let mut next = || args.next().unwrap();
    match op {
        Op::Builtin(index) => Expr::call(builtins::BUILTINS[*index].name, args.collect()),
        Op::User(name) | Op::Rec(name) => Expr::call(name, args.collect()),
        Op::Binary(op) => {
            let lhs = next();
            Expr::binary(*op, lhs, next())
        }
        Op::Not => Expr::synth(ExprKind::Unary { op: UnOp::Not, expr: Box::new(next()) }),
        Op::Neg => Expr::synth(ExprKind::Unary { op: UnOp::Neg, expr: Box::new(next()) }),
        Op::Field(name) => Expr::synth(ExprKind::Field { recv: Box::new(next()), name: name.clone() }),
        Op::Ctor(name, named) => {
            let fields = &setup_env.ctors[name].fields;
            let args = args.enumerate().map(|(i, value)| CtorArg { name: named.then(|| fields[i].0.clone()), value }).collect();
            Expr::synth(ExprKind::Ctor { name: name.clone(), args })
        }
        Op::With(field) => {
            let recv = next();
            Expr::synth(ExprKind::With { recv: Box::new(recv), updates: vec![(field.clone(), next())] })
        }
    }
}

impl Enumerator {
    fn new(worlds: usize, nested: bool) -> Enumerator {
        Enumerator { worlds, terms: Vec::new(), index: BTreeMap::new(), seen: HashSet::new(), level: 0, vars: Vec::new(), sites: Vec::new(), nested, inputs: None, missed: BTreeSet::new() }
    }

    /// An enumerator for the body of the function on the given worlds, where it may call itself.
    fn for_body(worlds: &[World]) -> Enumerator {
        Enumerator { inputs: Some(Rc::new(worlds.iter().map(|w| w.args.clone()).collect())), ..Enumerator::new(worlds.len(), false) }
    }

    fn recall(&self, known: &Known, world: usize, call: &[Value]) -> Recall {
        let Some(inputs) = &self.inputs else { return Recall::Never };
        if weights(call) >= weights(&inputs[world]) {
            return Recall::Never;
        }
        known.get(call).map_or(Recall::Unknown, |result| Recall::Known(result.clone()))
    }

    fn ids(&self, ty: &Type, cost: u32) -> Option<Rc<Vec<usize>>> {
        self.index.get(ty).and_then(|by_cost| by_cost.get(cost as usize)).filter(|ids| !ids.is_empty()).cloned()
    }

    /// Adds a term unless an equivalent one exists. Returns its id if added.
    fn add(&mut self, setup: &Setup, term: Term) -> Option<usize> {
        if !setup.universe.allows(&term.ty) || term.vals.iter().all(Option::is_none) {
            return None;
        }
        if !self.seen.insert((term.ty.clone(), term.vals.clone(), term.pending)) {
            return None;
        }
        let id = self.terms.len();
        let by_cost = self.index.entry(term.ty.clone()).or_default();
        while by_cost.len() <= term.cost as usize {
            by_cost.push(Rc::new(Vec::new()));
        }
        Rc::make_mut(&mut by_cost[term.cost as usize]).push(id);
        if !self.nested && term.cost <= SITE_MAX_COST {
            if let Type::App(Con::List, args) = &term.ty {
                if setup.universe.allows(&args[0]) {
                    self.open_site(setup, id, &term, args[0].clone());
                }
            }
        }
        self.terms.push(term);
        Some(id)
    }

    /// Starts enumerating lambda bodies over the elements of a list term.
    fn open_site(&mut self, setup: &Setup, id: usize, list: &Term, elem: Type) {
        let mut owner = Vec::new();
        let mut elems = Vec::new();
        for (w, v) in list.vals.iter().enumerate() {
            if let Some(Value::List(items)) = v {
                for item in items.iter() {
                    owner.push(w);
                    elems.push(Some(item.clone()));
                }
            }
        }
        if owner.is_empty() || owner.len() > MAX_SITE_WORLDS {
            return;
        }
        let taken: Vec<String> = self.vars.iter().map(|v| expr_flat(&self.terms[*v].expr)).collect();
        let var = element_name(&list.expr, &taken);
        let mut inner = Enumerator::new(owner.len(), true);
        let mut seeds = vec![Term::plain(Rc::new(Expr::var(&var)), elem.clone(), VAR_COST, Rc::new(elems), false, true)];
        for v in &self.vars {
            let outer = &self.terms[*v];
            let vals = owner.iter().map(|w| outer.vals[*w].clone()).collect();
            seeds.push(Term::plain(outer.expr.clone(), outer.ty.clone(), VAR_COST, Rc::new(vals), false, false));
        }
        inner.seed(setup, seeds);
        self.sites.push(Site { list: id, elem, var, inner });
    }

    /// Enters the leaves: the variables, then the constants.
    fn seed(&mut self, setup: &Setup, vars: Vec<Term>) {
        // Variables must exist as terms even when two of them agree on every world.
        for var in vars {
            let id = self.terms.len();
            self.seen.insert((var.ty.clone(), var.vals.clone(), 0));
            let by_cost = self.index.entry(var.ty.clone()).or_default();
            while by_cost.len() <= VAR_COST as usize {
                by_cost.push(Rc::new(Vec::new()));
            }
            Rc::make_mut(&mut by_cost[VAR_COST as usize]).push(id);
            self.vars.push(id);
            self.terms.push(var);
        }
        if !self.nested {
            for v in self.vars.clone() {
                if let Type::App(Con::List, args) = &self.terms[v].ty {
                    if setup.universe.allows(&args[0]) {
                        let term = Term::plain(self.terms[v].expr.clone(), self.terms[v].ty.clone(), VAR_COST, self.terms[v].vals.clone(), false, false);
                        self.open_site(setup, v, &term, args[0].clone());
                    }
                }
            }
        }
        for (ty, value, expr, cost) in &setup.leaves {
            let vals = Rc::new(vec![Some(value.clone()); self.worlds]);
            self.add(setup, Term::plain(Rc::new(expr.clone()), ty.clone(), *cost, vals, true, false));
        }
        self.level = VAR_COST;
    }

    /// Enumerates the terms of the next cost. Returns the ids of the new terms.
    fn grow(&mut self, tools: &mut Tools, env: &ModuleEnv) -> Vec<usize> {
        let cost = self.level + 1;
        let mut added = Vec::new();
        let setup = tools.setup;
        let types: Vec<Type> = self.index.keys().cloned().collect();
        // At equal cost, `filter(xs, …)` is a likelier reading than index arithmetic.
        if !self.nested {
            self.grow_sites(tools, env, cost, &mut added);
        }
        for comp in &setup.comps {
            let arity = comp.params.len();
            if cost < comp.cost + arity as u32 {
                continue;
            }
            if matches!(comp.op, Op::Rec(_)) && (self.inputs.is_none() || cost > REC_MAX_COST) {
                continue;
            }
            for split in splits(cost - comp.cost, arity) {
                // `a + b` and `b + a` are the same; build only one of them.
                if comp.commutative && split[0] > split[1] {
                    continue;
                }
                let mut binds = vec![None; comp.generics];
                self.combine(tools, env, comp, &split, &types, &mut binds, &mut Vec::new(), &mut added);
                if *tools.budget == 0 {
                    self.level = cost;
                    return added;
                }
            }
        }
        self.level = cost;
        added
    }

    #[allow(clippy::too_many_arguments)]
    fn combine(&mut self, tools: &mut Tools, env: &ModuleEnv, comp: &Comp, split: &[u32], types: &[Type], binds: &mut Vec<Option<Type>>, chosen: &mut Vec<usize>, added: &mut Vec<usize>) {
        let i = chosen.len();
        if i == comp.params.len() {
            self.try_term(tools, env, comp, chosen, binds, added);
            return;
        }
        let pattern = bound(&comp.params[i], binds);
        let candidates: Vec<&Type> = if pattern.is_concrete() { vec![&pattern] } else { types.iter().collect() };
        for ty in candidates {
            let saved = binds.clone();
            if match_type(&comp.params[i], ty, binds) {
                if let Some(ids) = self.ids(ty, split[i]) {
                    for &id in ids.iter() {
                        if comp.commutative && i == 1 && split[0] == split[1] && id < chosen[0] {
                            continue;
                        }
                        chosen.push(id);
                        self.combine(tools, env, comp, split, types, binds, chosen, added);
                        chosen.pop();
                        if *tools.budget == 0 {
                            return;
                        }
                    }
                }
            }
            *binds = saved;
        }
    }

    fn try_term(&mut self, tools: &mut Tools, env: &ModuleEnv, comp: &Comp, chosen: &[usize], binds: &[Option<Type>], added: &mut Vec<usize>) {
        let ty = bound(&comp.ret, binds);
        if !ty.is_concrete() || !tools.setup.universe.allows(&ty) {
            return;
        }
        let args: Vec<&Term> = chosen.iter().map(|id| &self.terms[*id]).collect();
        // A term without variables is a constant; the spec supplies those.
        if args.iter().all(|a| a.closed) {
            return;
        }
        // `100 < x` is `x > 100`; only the form with the constant on the right is built.
        if matches!(comp.op, Op::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)) && args[0].closed {
            return;
        }
        let recursive = matches!(comp.op, Op::Rec(_));
        if !recursive && !tools.spend() {
            return;
        }
        let mut vals = Vec::with_capacity(self.worlds);
        let mut pending = 0u64;
        let mut missed: Vec<Vec<Value>> = Vec::new();
        // The function applied to parts of its own input, as in `size(left)`.
        let on_parts = recursive && args.iter().all(|a| matches!(a.expr.kind, ExprKind::Var(_)));
        for w in 0..self.worlds {
            let bit = 1u64 << w;
            let guessed = |a: &&Term| a.pending & bit != 0;
            // `false && …` is false and `true || …` is true: the right side is never evaluated.
            let decided = match (&comp.op, &args[0].vals[w]) {
                (Op::Binary(BinOp::And), Some(Value::Bool(false))) => Some(false),
                (Op::Binary(BinOp::Or), Some(Value::Bool(true))) => Some(true),
                _ => None,
            };
            let inputs: Option<Vec<Value>> = args.iter().map(|a| a.vals[w].clone()).collect();
            // A value made from a guess is a guess, and so is a fault a guess may have caused.
            let (value, rests_on_guess) = match (decided, inputs, &comp.op) {
                (Some(left), _, _) => (Some(Value::Bool(left)), guessed(&args[0])),
                (None, Some(inputs), Op::Rec(name)) if !args.iter().any(&guessed) => match self.recall(&tools.setup.known, w, &inputs) {
                    Recall::Known(result) => (Some(result), false),
                    Recall::Unknown => {
                        // Worth telling the author when it holds up an example.
                        if on_parts && self.inputs.as_ref().is_some_and(|own| tools.setup.known.contains_key(&own[w])) {
                            missed.push(inputs.clone());
                        }
                        (guess(env, tools.it.prog, name, &comp.ret, &inputs), true)
                    }
                    Recall::Never => (None, false),
                },
                (None, Some(inputs), Op::Rec(name)) => (guess(env, tools.it.prog, name, &comp.ret, &inputs), true),
                (None, Some(inputs), op) => (apply(tools, op, inputs).ok(), args.iter().any(&guessed)),
                // A missing argument that is not a guess is a fault, whatever else is guessed.
                (None, None, _) => (None, args.iter().all(|a| a.vals[w].is_some() || guessed(a))),
            };
            if rests_on_guess {
                pending |= bit;
            }
            vals.push(value);
        }
        self.missed.extend(missed.into_iter().take(8usize.saturating_sub(self.missed.len())));
        // A call of the function whose result no world knows says nothing; it is not a candidate.
        if recursive && ((0..self.worlds).all(|w| vals[w].is_none() || pending & (1 << w) != 0) || !tools.spend()) {
            return;
        }
        let vals: Vals = Rc::new(vals);
        if vals.iter().all(Option::is_none) || self.seen.contains(&(ty.clone(), vals.clone(), pending)) {
            return;
        }
        let mut operands: Vec<Expr> = args.iter().map(|a| (*a.expr).clone()).collect();
        // Write `x + 1`, not `1 + x`.
        if comp.commutative && args[0].closed {
            operands.swap(0, 1);
        }
        let mut expr = build_expr(env, &comp.op, operands);
        // Joining texts or lists is associative; write chains without parentheses.
        if matches!(comp.op, Op::Binary(BinOp::Add)) && !matches!(ty, Type::Int | Type::Float) {
            expr = left_nested(expr);
        }
        let calls = (recursive || args.iter().any(|a| a.rec())).then(|| {
            let on = |w: usize| {
                let mut made: Vec<Vec<Value>> = args.iter().filter_map(|a| a.calls.as_ref()).flat_map(|calls| calls[w].iter().cloned()).collect();
                made.extend(args.iter().map(|a| a.vals[w].clone()).collect::<Option<Vec<Value>>>().filter(|_| recursive));
                made
            };
            Rc::new((0..self.worlds).map(on).collect())
        });
        let term = Term { expr: Rc::new(expr), ty, cost: self.level + 1, vals, closed: false, uses_var: args.iter().any(|a| a.uses_var), pending, calls };
        if let Some(id) = self.add(tools.setup, term) {
            added.push(id);
        }
    }

    /// Builds `map`, `filter` and friends from the lambda bodies of each site.
    fn grow_sites(&mut self, tools: &mut Tools, env: &ModuleEnv, cost: u32, added: &mut Vec<usize>) {
        let mut sites = std::mem::take(&mut self.sites);
        for site in &mut sites {
            let list_cost = self.terms[site.list].cost;
            for (h, hof) in Hof::ALL.into_iter().enumerate() {
                let overhead = list_cost + tools.setup.hof_costs[h];
                if cost <= overhead || cost - overhead > MAX_BODY_COST {
                    continue;
                }
                let body_cost = cost - overhead;
                while site.inner.level < body_cost && *tools.budget > 0 {
                    site.inner.grow(tools, env);
                }
                if site.inner.level < body_cost {
                    break;
                }
                let bodies: Vec<usize> = site.inner.index.values().filter_map(|by_cost| by_cost.get(body_cost as usize)).flat_map(|ids| ids.iter().copied()).collect();
                for body_id in bodies {
                    let body = &site.inner.terms[body_id];
                    let list = &self.terms[site.list];
                    let ty = match (hof, &body.ty) {
                        _ if !body.uses_var => continue,
                        (Hof::Map, t) => Type::list(t.clone()),
                        (Hof::Filter, Type::Bool) => list.ty.clone(),
                        (Hof::Any | Hof::All, Type::Bool) => Type::Bool,
                        (Hof::Count, Type::Bool) => Type::Int,
                        (Hof::Find, Type::Bool) => Type::option(site.elem.clone()),
                        (Hof::SortBy, Type::Int | Type::Text | Type::Float) => list.ty.clone(),
                        _ => continue,
                    };
                    if !tools.setup.universe.allows(&ty) || !tools.spend() {
                        continue;
                    }
                    let vals: Vals = Rc::new(hof_vals(hof, &list.vals, &body.vals));
                    // Where the list is still unknown, so is what is made of it.
                    let (pending, calls) = (list.pending, list.calls.clone());
                    if vals.iter().all(Option::is_none) || self.seen.contains(&(ty.clone(), vals.clone(), pending)) {
                        continue;
                    }
                    let lambda = lambda_expr(&site.var, (*body.expr).clone());
                    let expr = Expr::call(hof.name(), vec![(*list.expr).clone(), lambda]);
                    if let Some(id) = self.add(tools.setup, Term { expr: Rc::new(expr), ty, cost, vals, closed: false, uses_var: false, pending, calls }) {
                        added.push(id);
                    }
                }
            }
        }
        // Lists found while building these became sites of their own.
        sites.append(&mut self.sites);
        self.sites = sites;
    }
}

/// The value of a higher-order call in each world, from the values of its
/// lambda body on each element.
fn hof_vals(hof: Hof, lists: &Vals, bodies: &Vals) -> Vec<Option<Value>> {
    let mut cursor = 0;
    let mut out = Vec::with_capacity(lists.len());
    for list in lists.iter() {
        let Some(Value::List(items)) = list else {
            out.push(None);
            continue;
        };
        let results = &bodies[cursor..cursor + items.len()];
        cursor += items.len();
        let Some(results) = results.iter().cloned().collect::<Option<Vec<Value>>>() else {
            out.push(None);
            continue;
        };
        let holds = |v: &Value| matches!(v, Value::Bool(true));
        out.push(Some(match hof {
            Hof::Map => Value::list(results),
            Hof::Filter => Value::list(items.iter().zip(&results).filter(|(_, r)| holds(r)).map(|(x, _)| x.clone()).collect()),
            Hof::Any => Value::Bool(results.iter().any(holds)),
            Hof::All => Value::Bool(results.iter().all(holds)),
            Hof::Count => Value::Int(results.iter().filter(|r| holds(r)).count() as i64),
            Hof::Find => Value::option(items.iter().zip(&results).find(|(_, r)| holds(r)).map(|(x, _)| x.clone())),
            Hof::SortBy => {
                let mut keyed: Vec<(&Value, &Value)> = results.iter().zip(items.iter()).collect();
                keyed.sort_by(|a, b| a.0.cmp(b.0));
                Value::list(keyed.into_iter().map(|(_, x)| x.clone()).collect())
            }
        }));
    }
    out
}

// ---- setting up a search ------------------------------------------------

/// One input the search evaluates candidates on.
#[derive(Clone, Debug)]
struct World {
    args: Vec<Value>,
    /// The required result, when the input comes from an example.
    expected: Option<Value>,
}

/// Reads `f(args) == expected`, `expected == f(args)`, `f(args)` and `!f(args)`.
pub(crate) fn io_example<'e>(name: &str, example: &'e Expr) -> Option<(Vec<&'e Expr>, Option<&'e Expr>, bool)> {
    fn call<'e>(name: &str, e: &'e Expr) -> Option<Vec<&'e Expr>> {
        match &e.peel().kind {
            ExprKind::Call { callee, args } if matches!(&callee.kind, ExprKind::Var(n) if n == name) => Some(args.iter().collect()),
            ExprKind::Method { recv, name: n, args } if n == name => Some(std::iter::once(&**recv).chain(args.iter()).collect()),
            _ => None,
        }
    }
    let mentions = |e: &Expr| free_names(e, &[]).iter().any(|n| n == name);
    let (args, expected, truth) = match &example.peel().kind {
        ExprKind::Binary { op: BinOp::Eq, lhs, rhs } => match (call(name, lhs), call(name, rhs)) {
            (Some(args), None) => (args, Some(&**rhs), true),
            (None, Some(args)) => (args, Some(&**lhs), true),
            _ => return None,
        },
        ExprKind::Unary { op: UnOp::Not, expr } => (call(name, expr)?, None, false),
        _ => (call(name, example)?, None, true),
    };
    if args.iter().any(|a| mentions(a)) || expected.is_some_and(mentions) {
        return None;
    }
    Some((args, expected, truth))
}

/// The expression that denotes a value. Values that hold a function have none.
fn value_expr(v: &Value) -> Option<Expr> {
    parse_expr(&v.literal()).ok()
}

/// Numbers and quoted phrases in an intent become constants the search may use.
fn mine_intent(intent: &str, ints: &mut Vec<i64>, floats: &mut Vec<f64>, texts: &mut Vec<String>) {
    let chars: Vec<char> = intent.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_ascii_digit() && (i == 0 || !chars[i - 1].is_alphanumeric()) {
            let start = i;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            let mut is_float = false;
            if i + 1 < chars.len() && chars[i] == '.' && chars[i + 1].is_ascii_digit() {
                is_float = true;
                i += 1;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                }
            }
            let text: String = chars[start..i].iter().collect();
            if is_float {
                floats.extend(text.parse::<f64>().ok());
            } else {
                ints.extend(text.parse::<i64>().ok());
            }
            continue;
        }
        if matches!(c, '"' | '\'' | '`') {
            if let Some(len) = chars[i + 1..].iter().position(|x| *x == c) {
                let phrase: String = chars[i + 1..i + 1 + len].iter().collect();
                // An apostrophe in a word is not a quotation mark.
                let apostrophe = c == '\'' && i > 0 && chars[i - 1].is_alphanumeric();
                if !phrase.is_empty() && !apostrophe {
                    texts.push(phrase);
                    i += len + 2;
                    continue;
                }
            }
        }
        i += 1;
    }
}

/// The parts of example outputs that no input supplies: for `greet("Bob")
/// == "Hello, Bob!"`, the phrases `"Hello, "` and `"!"`.
fn mine_outputs(worlds: &[World]) -> Vec<String> {
    let mut common: Option<Vec<String>> = None;
    for world in worlds {
        let Some(Value::Text(output)) = &world.expected else { continue };
        let mut inputs: Vec<String> = world
            .args
            .iter()
            .filter_map(|a| match a {
                Value::Text(s) if !s.is_empty() => Some(s.to_string()),
                Value::Int(n) => Some(n.to_string()),
                _ => None,
            })
            .collect();
        inputs.sort_by_key(|s| std::cmp::Reverse(s.len()));
        let mut pieces = vec![output.to_string()];
        for input in &inputs {
            pieces = pieces.iter().flat_map(|p| p.split(input.as_str())).filter(|p| !p.is_empty()).map(str::to_string).collect();
        }
        common = Some(match common {
            None => pieces,
            Some(prev) => prev.into_iter().filter(|p| pieces.contains(p)).collect(),
        });
    }
    let mut out = Vec::new();
    for piece in common.unwrap_or_default() {
        if !out.contains(&piece) {
            out.push(piece);
        }
    }
    out
}

fn literals_of(clauses: &[Expr], ints: &mut Vec<i64>, floats: &mut Vec<f64>, texts: &mut Vec<String>) {
    for clause in clauses {
        walk_expr(clause, &mut |e| match &e.kind {
            ExprKind::Int(n) => ints.push(*n),
            ExprKind::Float(x) => floats.push(*x),
            ExprKind::Text(s) => texts.push(s.clone()),
            _ => {}
        });
    }
}

fn collect_types(t: &Type, out: &mut Vec<Type>) {
    if !out.contains(t) {
        out.push(t.clone());
    }
    if let Type::App(_, args) | Type::Named(_, args) = t {
        args.iter().for_each(|a| collect_types(a, out));
    }
}

fn dedup<T: PartialEq>(items: Vec<T>, limit: usize) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for item in items {
        if out.len() < limit && !out.contains(&item) {
            out.push(item);
        }
    }
    out
}

fn add_comp(comps: &mut Vec<Comp>, universe: &Universe, op: Op, sig: &str, commutative: bool, cost: u32) {
    let s = Scheme::parse(sig);
    let fits = |t: &Type| !t.is_concrete() || universe.allows(t);
    if s.params.iter().all(fits) && fits(&s.ret) {
        comps.push(Comp { op, params: s.params, ret: s.ret, generics: s.generics as usize, commutative, cost });
    }
}

/// Operators the search may use: signature, whether the operands commute,
/// cost, and the words in an intent that suggest the operator.
const OPERATORS: &[(Op, &str, bool, u32, &str)] = &[
    (Op::Binary(BinOp::Add), "(Int, Int) -> Int", true, 2, "plus add adds added more increase increased"),
    (Op::Binary(BinOp::Sub), "(Int, Int) -> Int", false, 2, "minus subtract subtracted less difference decrease decreased"),
    (Op::Binary(BinOp::Mul), "(Int, Int) -> Int", true, 2, "times multiply multiplied product double twice triple square squared"),
    (Op::Binary(BinOp::Div), "(Int, Int) -> Int", false, 3, "divide divided half average mean per quotient"),
    (Op::Binary(BinOp::Rem), "(Int, Int) -> Int", false, 3, "remainder modulo mod divisible even odd multiple"),
    (Op::Binary(BinOp::Add), "(Float, Float) -> Float", true, 2, "plus add adds added more increase increased"),
    (Op::Binary(BinOp::Sub), "(Float, Float) -> Float", false, 2, "minus subtract subtracted less difference decrease decreased"),
    (Op::Binary(BinOp::Mul), "(Float, Float) -> Float", true, 2, "times multiply multiplied product double twice triple square squared"),
    (Op::Binary(BinOp::Div), "(Float, Float) -> Float", false, 3, "divide divided half average mean per quotient"),
    (Op::Binary(BinOp::Add), "(Text, Text) -> Text", false, 2, ""),
    (Op::Binary(BinOp::Add), "(List<A>, List<A>) -> List<A>", false, 3, "followed concatenate concatenated combined together"),
    (Op::Binary(BinOp::Eq), "(Int, Int) -> Bool", true, 2, "equal equals same is"),
    (Op::Binary(BinOp::Ne), "(Int, Int) -> Bool", true, 2, "differ different unequal not"),
    (Op::Binary(BinOp::Eq), "(Text, Text) -> Bool", true, 2, "equal equals same is"),
    (Op::Binary(BinOp::Lt), "(Int, Int) -> Bool", false, 2, "less below under smaller fewer negative"),
    (Op::Binary(BinOp::Le), "(Int, Int) -> Bool", false, 2, "most"),
    (Op::Binary(BinOp::Gt), "(Int, Int) -> Bool", false, 2, "greater more over above exceed exceeds larger bigger positive"),
    (Op::Binary(BinOp::Ge), "(Int, Int) -> Bool", false, 2, "least"),
    (Op::Binary(BinOp::Lt), "(Float, Float) -> Bool", false, 2, "less below under smaller negative"),
    (Op::Binary(BinOp::Gt), "(Float, Float) -> Bool", false, 2, "greater more over above exceed exceeds larger positive"),
    (Op::Binary(BinOp::And), "(Bool, Bool) -> Bool", false, 2, "and both"),
    (Op::Binary(BinOp::Or), "(Bool, Bool) -> Bool", false, 2, "or either"),
    (Op::Not, "(Bool) -> Bool", false, 2, "not no none"),
    (Op::Neg, "(Int) -> Int", false, 3, "negative negate negated opposite"),
];

/// Built-ins the search may use, with the same columns as `OPERATORS`.
const LIBRARY: &[(&str, &str, bool, u32, &str)] = &[
    ("abs", "(Int) -> Int", false, 3, "absolute magnitude distance"),
    ("min", "(Int, Int) -> Int", true, 3, "minimum smaller smallest lower least most clamp limit cap capped"),
    ("max", "(Int, Int) -> Int", true, 3, "maximum larger largest higher greatest least clamp limit"),
    ("length", "(List<A>) -> Int", false, 2, "length count number many size"),
    ("length", "(Text) -> Int", false, 2, "length long characters"),
    ("sum", "(List<Int>) -> Int", false, 2, "sum total"),
    ("fsum", "(List<Float>) -> Float", false, 2, "sum total"),
    ("to_float", "(Int) -> Float", false, 3, ""),
    ("round", "(Float) -> Int", false, 3, "round rounded nearest"),
    ("reverse", "(List<A>) -> List<A>", false, 3, "reverse reversed backwards"),
    ("reverse", "(Text) -> Text", false, 3, "reverse reversed backwards"),
    ("sort", "(List<Int>) -> List<Int>", false, 3, "sort sorted order ordered ascending"),
    ("sort", "(List<Text>) -> List<Text>", false, 3, "sort sorted order ordered ascending alphabetical alphabetically"),
    ("unique", "(List<A>) -> List<A>", false, 3, "unique distinct duplicate duplicates"),
    ("first", "(List<A>) -> Option<A>", false, 3, "first head"),
    ("last", "(List<A>) -> Option<A>", false, 3, "last final"),
    ("maximum", "(List<Int>) -> Option<Int>", false, 3, "maximum max largest biggest greatest highest"),
    ("minimum", "(List<Int>) -> Option<Int>", false, 3, "minimum min smallest least lowest"),
    ("is_empty", "(List<A>) -> Bool", false, 3, "empty"),
    ("is_empty", "(Text) -> Bool", false, 3, "empty blank"),
    ("take", "(List<A>, Int) -> List<A>", false, 3, "first take leading"),
    ("drop", "(List<A>, Int) -> List<A>", false, 3, "drop skip rest remaining without"),
    ("take", "(Text, Int) -> Text", false, 3, "first prefix leading initial initials"),
    ("drop", "(Text, Int) -> Text", false, 3, "drop skip rest remaining without"),
    ("get", "(List<A>, Int) -> Option<A>", false, 4, "index position nth"),
    ("contains", "(List<A>, A) -> Bool", false, 3, "contains contain includes include has member"),
    ("contains", "(Text, Text) -> Bool", false, 3, "contains contain includes include has substring"),
    ("append", "(List<A>, A) -> List<A>", false, 4, "append appended"),
    ("flatten", "(List<List<A>>) -> List<A>", false, 4, "flatten flattened"),
    ("range", "(Int, Int) -> List<Int>", false, 4, "range numbers integers through"),
    ("unwrap_or", "(Option<A>, A) -> A", false, 3, "default otherwise else"),
    ("is_some", "(Option<A>) -> Bool", false, 3, "present exists"),
    ("upper", "(Text) -> Text", false, 3, "upper uppercase capital capitals capitalized"),
    ("lower", "(Text) -> Text", false, 3, "lower lowercase"),
    ("trim", "(Text) -> Text", false, 3, "trim trimmed whitespace surrounding"),
    ("words", "(Text) -> List<Text>", false, 3, "word words"),
    ("chars", "(Text) -> List<Text>", false, 3, "character characters letter letters"),
    ("to_text", "(Int) -> Text", false, 2, ""),
    ("join", "(List<Text>, Text) -> Text", false, 3, "join joined separated concatenated"),
    ("split", "(Text, Text) -> List<Text>", false, 4, "split separated"),
    ("starts_with", "(Text, Text) -> Bool", false, 4, "starts begins start begin prefix"),
    ("ends_with", "(Text, Text) -> Bool", false, 4, "ends end suffix"),
    ("repeat", "(Text, Int) -> Text", false, 4, "repeat repeated copies"),
    ("replace", "(Text, Text, Text) -> Text", false, 4, "replace replaced replacing"),
    ("parse_int", "(Text) -> Option<Int>", false, 4, "parse number numeric"),
];

impl Setup {
    /// `constant_answer` admits the examples' common result as a constant: right
    /// for one case of a `match`, wrong for a function that should use its inputs.
    fn new(env: &ModuleEnv, prog: &Program, f: &FnDecl, worlds: &[World], constant_answer: bool, known: &Known) -> Setup {
        let sig = &env.fns[&f.name];
        let helpers = crate::spec::helpers(env, f);

        // Types.
        let mut given = Vec::new();
        let mut roots: Vec<Type> = sig.params.iter().map(|(_, t)| t.clone()).collect();
        roots.push(sig.ret.clone());
        // What a helper with type parameters works on is decided where it is used.
        for h in helpers.iter().filter(|h| h.generics.is_empty()) {
            roots.extend(h.params.iter().map(|(_, t)| t.clone()));
            roots.push(h.ret.clone());
        }
        roots.iter().for_each(|t| collect_types(t, &mut given));
        let named: Vec<Type> = env.reachable(&roots).into_iter().collect();
        for ty in &named {
            for ctor in env.ctors_of(ty) {
                env.ctor_fields(ctor, ty).iter().for_each(|(_, t)| collect_types(t, &mut given));
            }
        }
        given.retain(|t| !matches!(t, Type::Fn(..) | Type::Unit));
        let universe = Universe { float: given.contains(&Type::Float), text: given.contains(&Type::Text), named, given };

        // Constants. The ones the spec itself mentions are the likeliest to matter.
        let (mut ints, mut floats, mut texts) = (Vec::new(), Vec::new(), Vec::new());
        let intent = f.intent.as_deref().unwrap_or("");
        mine_intent(intent, &mut ints, &mut floats, &mut texts);
        literals_of(&f.requires, &mut ints, &mut floats, &mut texts);
        literals_of(&f.ensures, &mut ints, &mut floats, &mut texts);
        texts.extend(mine_outputs(worlds));
        let mut leaves: Vec<(Type, Value, Expr, u32)> = Vec::new();
        let mut leaf = |ty: Type, v: Value, cost: u32| match leaves.iter_mut().find(|(t, old, _, _)| *t == ty && *old == v) {
            // A constant that qualifies twice costs what the cheaper reason says.
            Some(known) => known.3 = known.3.min(cost),
            None => leaves.extend(value_expr(&v).map(|expr| (ty, v, expr, cost))),
        };
        // A function whose examples all give the same answer may simply be that
        // answer, unless its result is of a type parameter: a constant is of one type.
        let outputs: Vec<&Value> = worlds.iter().filter_map(|w| w.expected.as_ref()).collect();
        if let (true, Some(first)) = (constant_answer && sig.ret == sig.ret.grounded(), outputs.first()) {
            if outputs.iter().all(|o| o == first) && !matches!(first, Value::Func(_) | Value::Dict(_)) {
                leaf(sig.ret.clone(), (*first).clone(), CONST_COST);
            }
        }
        for n in dedup(ints, 6) {
            leaf(Type::Int, Value::Int(n), VAR_COST);
        }
        for (n, cost) in [(0, COMMON_CONST_COST), (1, COMMON_CONST_COST), (2, CONST_COST)] {
            leaf(Type::Int, Value::Int(n), cost);
        }
        leaf(Type::Bool, Value::Bool(true), COMMON_CONST_COST);
        leaf(Type::Bool, Value::Bool(false), COMMON_CONST_COST);
        if universe.float {
            for x in dedup(floats, 5) {
                leaf(Type::Float, Value::Float(x), VAR_COST);
            }
            for (x, cost) in [(0.0, COMMON_CONST_COST), (1.0, COMMON_CONST_COST), (2.0, CONST_COST)] {
                leaf(Type::Float, Value::Float(x), cost);
            }
        }
        if universe.text {
            for s in dedup(texts, 8) {
                leaf(Type::Text, Value::text(s), VAR_COST);
            }
            for (s, cost) in [("", COMMON_CONST_COST), (" ", CONST_COST)] {
                leaf(Type::Text, Value::text(s), cost);
            }
        }
        let mut ret_types = Vec::new();
        collect_types(&sig.ret, &mut ret_types);
        for t in &ret_types {
            match t {
                Type::App(Con::List, _) => leaf(t.clone(), Value::list(Vec::new()), COMMON_CONST_COST),
                Type::App(Con::Option, _) => leaf(t.clone(), Value::none(), COMMON_CONST_COST),
                _ => {}
            }
        }
        // Enum cases without fields are constants too.
        for ty in env.reachable(std::slice::from_ref(&sig.ret)) {
            for ctor in env.ctors_of(&ty) {
                if let (true, false, Some(info)) = (ctor.fields.is_empty(), ctor.is_record, prog.ctors.get(&ctor.name)) {
                    leaf(ty.clone(), Value::data(info.clone(), Vec::new()), COMMON_CONST_COST);
                }
            }
        }

        // Components. An operation the intent mentions costs one less.
        let words: Vec<String> = intent.to_lowercase().split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()).map(str::to_string).collect();
        let priced = |cost: u32, cues: &str| if cues.split(' ').any(|cue| words.iter().any(|w| w == cue)) { cost.max(2) - 1 } else { cost };
        let mut comps: Vec<Comp> = Vec::new();
        let plain = |op: Op, params: Vec<Type>, ret: Type, cost: u32| Comp { op, params, ret, generics: 0, commutative: false, cost };
        for h in &helpers {
            // The type parameters of a helper are for the search to fill in, like those of a built-in.
            let open: Vec<(String, Type)> = h.generics.iter().enumerate().map(|(i, g)| (g.clone(), Type::Gen(i as u8))).collect();
            let (params, ret): (Vec<Type>, Type) = (h.params.iter().map(|(_, t)| t.instantiate(&open)).collect(), h.ret.instantiate(&open));
            if params.iter().all(|t| !t.contains_fn()) && !ret.contains_fn() && ret != Type::Unit {
                comps.push(Comp { op: Op::User(h.name.clone()), params, ret, generics: open.len(), commutative: false, cost: 1 });
            }
        }
        for ty in &universe.named {
            for (field, ft) in env.fields_of(ty) {
                comps.push(plain(Op::Field(field), vec![ty.clone()], ft, 1));
            }
        }
        for t in &universe.given {
            if let Type::App(Con::Pair, _) = t {
                for (field, ft) in env.fields_of(t) {
                    comps.push(plain(Op::Field(field), vec![t.clone()], ft, 1));
                }
            }
        }
        for (op, sig, commutative, cost, cues) in OPERATORS {
            add_comp(&mut comps, &universe, op.clone(), sig, *commutative, priced(*cost, cues));
        }
        for (name, sig, commutative, cost, cues) in LIBRARY {
            let op = Op::Builtin(builtins::index(name).expect("library entries are built-ins"));
            add_comp(&mut comps, &universe, op, sig, *commutative, priced(*cost, cues));
        }
        // All a body can do with two values of a type parameter is ask whether they are equal.
        for generic in &sig.generics {
            let ty = Type::Param(generic.clone());
            comps.push(Comp { op: Op::Binary(BinOp::Eq), params: vec![ty.clone(), ty], ret: Type::Bool, generics: 0, commutative: true, cost: 2 });
        }
        // Ways to build the result.
        if ret_types.iter().any(|t| matches!(t, Type::App(Con::Option, _))) {
            comps.push(Comp { op: Op::Ctor("Some".to_string(), false), params: vec![Type::Gen(0)], ret: Type::option(Type::Gen(0)), generics: 1, commutative: false, cost: 2 });
        }
        for ty in env.reachable(std::slice::from_ref(&sig.ret)) {
            for ctor in env.ctors_of(&ty) {
                if !ctor.fields.is_empty() {
                    comps.push(plain(Op::Ctor(ctor.name.clone(), ctor.is_record), env.ctor_fields(ctor, &ty).into_iter().map(|(_, t)| t).collect(), ty.clone(), 2));
                }
            }
            for (field, ft) in env.fields_of(&ty) {
                comps.push(plain(Op::With(field), vec![ty.clone(), ft], ty.clone(), 3));
            }
        }
        let mut hof_costs = [3; 7];
        for (h, hof) in Hof::ALL.into_iter().enumerate() {
            hof_costs[h] = priced(3, hof.cues());
        }
        let mut named_fields: Vec<String> = Vec::new();
        for ty in &universe.named {
            for (field, _) in env.fields_of(ty) {
                let mentioned = field.len() >= 3 && words.iter().any(|w| *w == field || w.strip_suffix('s') == Some(field.as_str()));
                if mentioned && !named_fields.contains(&field) {
                    named_fields.push(field);
                }
            }
        }
        // The function itself, on arguments smaller than its own. What it returns
        // there is read off the examples, so they must show inputs of two sizes.
        let sizes: BTreeSet<u128> = known.keys().map(|args| weights(args)).collect();
        if sizes.len() >= 2 {
            comps.push(plain(Op::Rec(f.name.clone()), sig.params.iter().map(|(_, t)| t.clone()).collect(), sig.ret.clone(), REC_COST));
        }
        Setup { comps, leaves, hof_costs, universe, ret: sig.ret.clone(), named_fields, known: known.clone() }
    }
}

// ---- the search ---------------------------------------------------------

pub enum Step {
    /// A body that satisfies the spec on every world. Verify it in full.
    Candidate(Expr),
    /// Nothing more to offer, and why.
    Done(String),
}

/// A second body that also fits every world, and seems to behave differently.
pub struct Alternative {
    pub body: Expr,
    /// An input on which the search saw the two bodies part ways. Running
    /// both is what shows whether they really do.
    pub input: Vec<Value>,
}

pub struct Searcher<'a> {
    env: &'a ModuleEnv,
    f: &'a FnDecl,
    limits: Limits,
    setup: Setup,
    worlds: Vec<World>,
    main: Enumerator,
    budget: u64,
    spent_before: u64,
    max_cost: u32,
    restarts: u32,
    queue: VecDeque<(Expr, Vals)>,
    /// For each set of worlds a result-typed term gets right, the first such term.
    covers: BTreeMap<u64, usize>,
    /// The same, for terms that call the function itself.
    rec_covers: BTreeMap<u64, usize>,
    /// For each truth pattern over the worlds, the first condition with it.
    conditions: BTreeMap<u64, usize>,
    rejected: HashSet<String>,
    /// The values of the candidate offered last, for comparing alternatives.
    offered: Option<Vals>,
    offered_level: u32,
    param_names: Vec<Rc<str>>,
    result_name: Rc<str>,
    split_tried: bool,
    /// Parts of example inputs for which no example says what the function returns.
    missed: BTreeSet<Vec<Value>>,
    /// Cases of the parameter a `match` would split on that no example shows.
    unshown: Vec<String>,
}

impl<'a> Searcher<'a> {
    /// Prepares a search for the body of `f`, whose callees must already have bodies in `prog`.
    pub fn new(env: &'a ModuleEnv, prog: &Program, f: &'a FnDecl, limits: Limits, budget: Budget) -> Searcher<'a> {
        let mut worlds: Vec<World> = Vec::new();
        let mut it = Interp::new(prog);
        let mut eval = |e: &Expr| {
            it.set_fuel(limits.fuel);
            it.eval(e, &Env::empty()).ok()
        };
        for example in &f.examples {
            let Some((args, expected, truth)) = io_example(&f.name, example) else { continue };
            let Some(args) = args.into_iter().map(&mut eval).collect::<Option<Vec<Value>>>() else { continue };
            let expected = match expected {
                Some(e) => match eval(e) {
                    Some(v) => v,
                    None => continue,
                },
                None => Value::Bool(truth),
            };
            if !worlds.iter().any(|w| w.args == args) {
                worlds.push(World { args, expected: Some(expected) });
            }
        }
        // A few generated inputs: `ensures` must hold on them, and they tell apart
        // candidates that the examples alone cannot.
        let generated = valid_inputs(env, prog, f, limits.sample(120));
        for args in &generated {
            if worlds.len() >= MIN_WORLDS {
                break;
            }
            if !worlds.iter().any(|w| w.args == *args) {
                worlds.push(World { args: args.clone(), expected: None });
            }
        }
        // A `match` is solved case by case, so each case needs worlds of its own.
        let sig = &env.fns[&f.name];
        if let Some((index, ty)) = sig.params.iter().map(|(_, t)| t).enumerate().find(|(_, t)| env.ctors_of(t).len() >= 2) {
            for ctor in env.ctors_of(ty) {
                let is_case = |args: &[Value]| matches!(&args[index], Value::Data(d) if d.ctor.name == ctor.name);
                let mut have = worlds.iter().filter(|w| is_case(&w.args)).count();
                let nested = env.ctor_fields(ctor, ty).iter().any(|(_, field)| field == ty);
                let wanted = if nested { CASE_WORLDS.max(have + NESTED_CASE_PROBES) } else { CASE_WORLDS };
                for args in &generated {
                    if have >= wanted {
                        break;
                    }
                    if is_case(args) && !worlds.iter().any(|w| w.args == *args) {
                        worlds.push(World { args: args.clone(), expected: None });
                        have += 1;
                    }
                }
            }
        }
        let known: Known = Rc::new(worlds.iter().filter_map(|w| Some((w.args.clone(), w.expected.clone()?))).collect());
        let setup = Setup::new(env, prog, f, &worlds, env.fns[&f.name].params.is_empty(), &known);
        let mut searcher = Searcher {
            env,
            f,
            limits,
            setup,
            worlds,
            main: Enumerator::new(0, false),
            budget: budget.evals,
            spent_before: budget.evals,
            max_cost: budget.max_cost,
            restarts: 0,
            queue: VecDeque::new(),
            covers: BTreeMap::new(),
            rec_covers: BTreeMap::new(),
            conditions: BTreeMap::new(),
            rejected: HashSet::new(),
            offered: None,
            offered_level: 0,
            param_names: env.fns[&f.name].params.iter().map(|(n, _)| Rc::from(n.as_str())).collect(),
            result_name: Rc::from("result"),
            split_tried: false,
            missed: BTreeSet::new(),
            unshown: Vec::new(),
        };
        searcher.restart(prog);
        searcher
    }

    /// Candidates evaluated so far.
    pub fn evals(&self) -> u64 {
        self.spent_before - self.budget
    }

    fn all_worlds(&self) -> u64 {
        (1u64 << self.worlds.len()) - 1
    }

    fn restart(&mut self, prog: &Program) {
        let sig = &self.env.fns[&self.f.name];
        let count = self.worlds.len().min(60);
        self.worlds.truncate(count);
        let vars: Vec<Term> = sig
            .params
            .iter()
            .enumerate()
            .map(|(i, (name, ty))| {
                let vals = self.worlds.iter().map(|w| Some(w.args[i].clone())).collect();
                Term::plain(Rc::new(Expr::var(name)), ty.clone(), VAR_COST, Rc::new(vals), false, false)
            })
            .collect();
        self.main = Enumerator::for_body(&self.worlds);
        self.main.seed(&self.setup, vars);
        self.queue.clear();
        self.covers.clear();
        self.rec_covers.clear();
        self.conditions.clear();
        self.split_tried = false;
        let mut it = Interp::new(prog);
        for id in 0..self.main.terms.len() {
            self.note(&mut it, id);
        }
    }

    /// A body is expected to use every parameter and every field the intent
    /// names. A candidate that ignores one fits the examples by coincidence.
    fn acceptable(&self, body: &Expr) -> bool {
        let mut vars: Vec<String> = Vec::new();
        let mut fields: Vec<String> = Vec::new();
        walk_expr(body, &mut |e| match &e.kind {
            ExprKind::Var(name) => vars.push(name.clone()),
            ExprKind::Field { name, .. } => fields.push(name.clone()),
            ExprKind::With { updates, .. } => fields.extend(updates.iter().map(|(n, _)| n.clone())),
            _ => {}
        });
        self.param_names.iter().all(|p| vars.iter().any(|v| **v == **p)) && self.setup.named_fields.iter().all(|f| fields.contains(f))
    }

    /// Which worlds a result-typed term gets right.
    fn cover(&self, it: &mut Interp, term: &Term) -> u64 {
        self.cover_of(it, term, &(0..self.worlds.len()).collect::<Vec<_>>())
    }

    /// As `cover`, for a term whose values are listed for a subset of the worlds; bit `i` is for `subset[i]`.
    fn cover_of(&self, it: &mut Interp, term: &Term, subset: &[usize]) -> u64 {
        let mut mask = 0u64;
        for (w, world) in subset.iter().map(|w| &self.worlds[*w]).enumerate() {
            if term.pending & (1 << w) != 0 {
                // The value rests on a guess at what the function itself returns.
                // That cannot stand in for an example, and where nothing says what
                // is right it cannot be held against the term either: full
                // verification, which runs the body, settles it.
                if world.expected.is_none() {
                    mask |= 1 << w;
                }
                continue;
            }
            let Some(value) = &term.vals[w] else { continue };
            if world.expected.as_ref().is_some_and(|e| e != value) {
                continue;
            }
            if !self.f.ensures.is_empty() {
                let mut scope = Env::empty();
                for (name, arg) in self.param_names.iter().zip(&world.args) {
                    scope = scope.bind(name, arg.clone());
                }
                scope = scope.bind(&self.result_name, value.clone());
                let holds = self.f.ensures.iter().all(|clause| {
                    it.set_fuel(EVAL_FUEL);
                    // A clause that calls the function itself can only be judged
                    // once there is a body; full verification does that.
                    matches!(it.eval(clause, &scope), Ok(Value::Bool(true)) | Err(Fault::NotDerived(_)))
                });
                if !holds {
                    continue;
                }
            }
            mask |= 1 << w;
        }
        mask
    }

    /// Records what a new term is good for: a full answer, part of one, or a condition.
    fn note(&mut self, it: &mut Interp, id: usize) {
        let term = &self.main.terms[id];
        if term.ty == self.setup.ret {
            let (mask, rec) = (self.cover(it, term), term.rec());
            if mask == self.all_worlds() {
                self.queue.push_back(((*term.expr).clone(), term.vals.clone()));
            } else if mask != 0 {
                let covers = if rec { &mut self.rec_covers } else { &mut self.covers };
                covers.entry(mask).or_insert(id);
            }
        }
        let term = &self.main.terms[id];
        if term.ty == Type::Bool && !term.closed && term.pending == 0 {
            let mut truth = 0u64;
            for (w, v) in term.vals.iter().enumerate() {
                match v {
                    Some(Value::Bool(true)) => truth |= 1 << w,
                    Some(Value::Bool(false)) => {}
                    _ => return,
                }
            }
            if truth != 0 && truth != self.all_worlds() {
                self.conditions.entry(truth).or_insert(id);
            }
        }
    }

    /// The cheapest ways to write `if c { a } else { b }`, within `max_cost`,
    /// such that the branches together get every world right. More than one is
    /// returned when they behave differently, cheapest first.
    fn conditionals(&self, max_cost: u32) -> Vec<(Expr, Vals)> {
        let all = self.all_worlds();
        let terms = &self.main.terms;
        // The cheapest parts come first; the limits keep this step small next
        // to the enumeration it follows.
        let cheapest = |map: &BTreeMap<u64, usize>, limit: usize| {
            let mut entries: Vec<(usize, u64)> = map.iter().map(|(mask, id)| (*id, *mask)).collect();
            entries.sort();
            entries.truncate(limit);
            entries
        };
        let (mut covers, conditions) = (cheapest(&self.covers, 120), cheapest(&self.conditions, 300));
        covers.extend(cheapest(&self.rec_covers, 40));
        // Whether, on some example, the branch taken when the condition is
        // `taken` calls the function with arguments that take that branch again.
        let world_of: BTreeMap<&Vec<Value>, usize> = self.worlds.iter().enumerate().map(|(w, world)| (&world.args, w)).collect();
        let goes_on = |calls: &Calls, truth: u64, taken: bool| {
            let takes = |w: usize| (truth >> w) & 1 == taken as u64;
            (0..self.worlds.len()).any(|w| takes(w) && self.worlds[w].expected.is_some() && calls[w].iter().any(|call| world_of.get(call).is_some_and(|next| takes(*next))))
        };
        let mut fits: Vec<(u32, u32, usize, usize, usize)> = Vec::new();
        for &(then_id, then_mask) in &covers {
            for &(else_id, else_mask) in &covers {
                if then_mask | else_mask != all {
                    continue;
                }
                for &(cond_id, truth) in &conditions {
                    // The condition may be true only where `then` is right, and false only where `else` is.
                    if truth & !then_mask != 0 || !truth & all & !else_mask != 0 {
                        continue;
                    }
                    let (cond, then, els) = (&terms[cond_id], &terms[then_id], &terms[else_id]);
                    let full = IF_COST + cond.cost + then.cost + els.cost;
                    // A body that calls itself needs a way out, so the `if`, a small
                    // base case and its test come with the call at no charge. That
                    // holds for a call that leads to further calls: one that always
                    // lands in the base case is a roundabout way to write the base case.
                    let cost = match (&then.calls, &els.calls) {
                        (Some(calls), None) if cond.cost + els.cost <= BASE_CASE_COST && goes_on(calls, truth, true) => then.cost,
                        (None, Some(calls)) if cond.cost + then.cost <= BASE_CASE_COST && goes_on(calls, truth, false) => els.cost,
                        _ => full,
                    };
                    if cost <= max_cost {
                        fits.push((cost, full, cond_id, then_id, else_id));
                    }
                }
            }
        }
        fits.sort();
        let mut out: Vec<(Expr, Vals)> = Vec::new();
        let mut cheapest: Option<u32> = None;
        for (cost, _, cond_id, then_id, else_id) in fits {
            // One step past the cheapest is still "about as simple".
            if out.len() >= 3 || cheapest.is_some_and(|c| cost > c + 1) {
                break;
            }
            let vals: Vals = Rc::new(
                (0..self.worlds.len())
                    .map(|w| match &terms[cond_id].vals[w] {
                        Some(Value::Bool(true)) => terms[then_id].vals[w].clone(),
                        Some(Value::Bool(false)) => terms[else_id].vals[w].clone(),
                        _ => None,
                    })
                    .collect(),
            );
            let expr = Expr::synth(ExprKind::If {
                cond: Box::new((*terms[cond_id].expr).clone()),
                then: Box::new(Expr::block_of((*terms[then_id].expr).clone())),
                els: Some(Box::new(Expr::block_of((*terms[else_id].expr).clone()))),
            });
            if !self.rejected.contains(&expr_flat(&expr)) && !out.iter().any(|(_, seen)| *seen == vals) {
                cheapest.get_or_insert(cost);
                out.push((expr, vals));
            }
        }
        out
    }

    /// Tries `match p { Case(fields) => …, … }` on the first parameter whose
    /// type has several cases, solving each case as a problem of its own.
    /// Returns the cheapest such `match` first, followed by the variations in
    /// which one case has another answer of about the same cost.
    fn split(&mut self, prog: &Program) -> Vec<(Expr, Vals)> {
        let env = self.env;
        let sig = &env.fns[&self.f.name];
        let Some((index, ty)) = sig.params.iter().map(|(_, t)| t).enumerate().find(|(_, t)| env.ctors_of(t).len() >= 2) else {
            return Vec::new();
        };
        let param = sig.params[index].0.clone();
        // For each case: the worlds it covers, and its answers with their values there.
        let mut cases: Vec<CaseAnswers> = Vec::new();
        // Half of what is left, so that a failed split leaves room to keep searching.
        let reserve = self.budget / 2;
        // A case no example shows cannot be derived: anything would do.
        let shown = |name: &str| self.worlds.iter().any(|w| w.expected.is_some() && matches!(&w.args[index], Value::Data(d) if d.ctor.name == name));
        self.unshown = env.ctors_of(ty).iter().filter(|ctor| !shown(&ctor.name)).map(|ctor| ctor.name.clone()).collect();
        if !self.unshown.is_empty() {
            return Vec::new();
        }
        for ctor in env.ctors_of(ty) {
            let subset: Vec<usize> = (0..self.worlds.len()).filter(|w| matches!(&self.worlds[*w].args[index], Value::Data(d) if d.ctor.name == ctor.name)).collect();
            let worlds: Vec<World> = subset.iter().map(|w| self.worlds[*w].clone()).collect();
            let setup = Setup::new(env, prog, self.f, &worlds, true, &self.setup.known);
            let var = |name: &str, ty: &Type, vals: Vec<Option<Value>>| Term::plain(Rc::new(Expr::var(name)), ty.clone(), VAR_COST, Rc::new(vals), false, false);
            let mut vars: Vec<Term> = sig.params.iter().enumerate().map(|(i, (name, ty))| var(name, ty, worlds.iter().map(|w| Some(w.args[i].clone())).collect())).collect();
            let fields = env.ctor_fields(ctor, ty);
            let mut binders = Vec::new();
            for (i, (field, field_ty)) in fields.iter().enumerate() {
                // The names the body can refer to. What else the program declares must not matter here.
                let callable = |name: &str| name == self.f.name || self.f.calls.iter().any(|(helper, _)| helper == name);
                let taken = |name: &str| sig.params.iter().any(|(p, _)| p == name) || builtins::lookup(name).is_some() || callable(name);
                let binder = if taken(field) { format!("{}_{}", param, field) } else { field.clone() };
                let field_vals = worlds.iter().map(|w| match &w.args[index] {
                    Value::Data(d) => d.fields.get(i).cloned(),
                    _ => None,
                });
                vars.push(var(&binder, field_ty, field_vals.collect()));
                binders.push(binder);
            }
            let arm = |body: &Expr| {
                // Bind only the fields the case uses.
                let used = referenced_names(body);
                let args = binders.iter().map(|b| Pattern { kind: if used.contains(b) { PatKind::Bind(Rc::from(b.as_str())) } else { PatKind::Wild }, span: Span::NONE }).collect();
                Arm { pat: Pattern { kind: PatKind::Ctor { name: ctor.name.clone(), args }, span: Span::NONE }, body: body.clone() }
            };
            let mut branch = Enumerator::for_body(&worlds);
            branch.seed(&setup, vars);
            let all = (1u64 << worlds.len()) - 1;
            let mut it = Interp::new(prog);
            let mut pending: Vec<usize> = (0..branch.terms.len()).collect();
            let mut answers: Vec<(Arm, Vals)> = Vec::new();
            // Stop one level past the first answer: that far, another answer is a rival.
            let mut last_level = self.max_cost;
            loop {
                for id in pending {
                    let term = &branch.terms[id];
                    if term.ty == setup.ret && answers.len() < 4 && self.cover_of(&mut it, term, &subset) == all {
                        answers.push((arm(&term.expr), term.vals.clone()));
                        last_level = last_level.min(term.cost.max(branch.level) + 1);
                    }
                }
                if branch.level >= last_level || self.budget <= reserve {
                    break;
                }
                let mut tools = Tools { setup: &setup, it: &mut it, budget: &mut self.budget };
                pending = branch.grow(&mut tools, env);
            }
            self.missed.append(&mut branch.missed);
            if answers.is_empty() {
                return Vec::new();
            }
            cases.push((subset, answers));
        }
        let combine = |choice: &dyn Fn(usize) -> usize| {
            let mut vals: Vec<Option<Value>> = vec![None; self.worlds.len()];
            let mut arms = Vec::new();
            for (c, (subset, answers)) in cases.iter().enumerate() {
                let (arm, arm_vals) = &answers[choice(c)];
                arms.push(arm.clone());
                for (k, w) in subset.iter().enumerate() {
                    vals[*w] = arm_vals[k].clone();
                }
            }
            (Expr::synth(ExprKind::Match { scrutinee: Box::new(Expr::var(&param)), arms }), Rc::new(vals))
        };
        let mut out = vec![combine(&|_| 0)];
        for (c, (_, answers)) in cases.iter().enumerate() {
            for other in 1..answers.len() {
                out.push(combine(&|case| if case == c { other } else { 0 }));
            }
        }
        out
    }

    fn stopped(&self) -> String {
        let what = if self.worlds.iter().any(|w| w.expected.is_some()) { "the examples" } else { "the contract" };
        let limit = if self.budget == 0 { "the search budget ran out" } else { "larger bodies are not searched" };
        // The shortest to read of the results a body that calls itself would have needed.
        let mut missed: Vec<String> = self.missed.iter().map(|args| call_text(&self.f.name, args)).collect();
        missed.sort_by_key(|call| (call.len(), call.clone()));
        let missing = match (missed.first(), self.unshown.as_slice()) {
            (_, [first, rest @ ..]) => {
                let cases = rest.iter().fold(format!("`{}`", first), |list, case| format!("{}, `{}`", list, case));
                format!("; no example shows what it returns for {}, and a `match` needs one for each case", cases)
            }
            (Some(call), []) => format!("; no example says what `{}` is, which a body that calls itself on the parts of its input would need", call),
            (None, []) => String::new(),
        };
        format!("no simple body fits {} ({} candidates tried; {}){}", what, self.evals(), limit, missing)
    }

    /// The next candidate body, cheapest first.
    pub fn next(&mut self, prog: &Program) -> Step {
        loop {
            if let Some((expr, vals)) = self.queue.pop_front() {
                if self.rejected.contains(&expr_flat(&expr)) || !self.acceptable(&expr) {
                    continue;
                }
                self.offered = Some(vals);
                self.offered_level = self.main.level;
                if std::env::var_os("WRIT_TRACE_SEARCH").is_some() {
                    eprintln!("search {}: offering `{}` at cost {}", self.f.name, expr_flat(&expr), self.main.level);
                }
                return Step::Candidate(expr);
            }
            if self.worlds.is_empty() {
                return Step::Done("there is nothing to search from: no example could be read as input and output, and no input could be generated".to_string());
            }
            if !self.split_tried && (self.main.level >= SPLIT_AFTER || self.budget == 0) {
                self.split_tried = true;
                let found = self.split(prog);
                if !found.is_empty() {
                    self.queue.extend(found);
                    continue;
                }
            }
            if self.budget == 0 || self.main.level >= self.max_cost {
                return Step::Done(self.stopped());
            }
            let mut it = Interp::new(prog);
            let added = {
                let mut tools = Tools { setup: &self.setup, it: &mut it, budget: &mut self.budget };
                self.main.grow(&mut tools, self.env)
            };
            for id in added {
                self.note(&mut it, id);
            }
            if std::env::var_os("WRIT_TRACE_SEARCH").is_some() {
                eprintln!("search {}: cost {} terms {} sites {} tried {}", self.f.name, self.main.level, self.main.terms.len(), self.main.sites.len(), self.evals());
            }
            // Every plain body up to this cost has been seen and none fits, so a
            // conditional within this cost is the cheapest answer there is.
            if self.queue.is_empty() {
                let found = self.conditionals(self.main.level);
                self.queue.extend(found);
            }
        }
    }

    /// Reports that the last candidate failed full verification. A failing
    /// input becomes a world, so no later candidate repeats the mistake.
    pub fn reject(&mut self, prog: &Program, candidate: &Expr, counterexample: Option<Vec<Value>>) {
        self.rejected.insert(expr_flat(candidate));
        if let Some(args) = counterexample {
            if self.restarts < MAX_RESTARTS && !self.worlds.iter().any(|w| w.args == args) {
                self.restarts += 1;
                self.worlds.push(World { args, expected: None });
                self.restart(prog);
            }
        }
    }

    /// After a candidate was accepted: another body of about the same cost that
    /// also fits every world but computes something different, if there is
    /// one. Two answers of like simplicity that disagree mean the spec leaves
    /// the behaviour open.
    pub fn alternative(&mut self, prog: &Program) -> Option<Alternative> {
        let accepted = self.offered.clone()?;
        let last_level = (self.offered_level + 1).min(self.max_cost);
        let allowance = self.budget.min(ALTERNATIVE_EVALS);
        let floor = self.budget - allowance;
        loop {
            while let Some((expr, vals)) = self.queue.pop_front() {
                if !self.acceptable(&expr) || self.rejected.contains(&expr_flat(&expr)) {
                    continue;
                }
                // The input that tells the two apart, and the shortest such to read.
                let size = |w: &usize| self.worlds[*w].args.iter().map(|a| a.literal().len()).sum::<usize>();
                let differs = (0..self.worlds.len()).filter(|w| vals[*w] != accepted[*w] && vals[*w].is_some() && accepted[*w].is_some()).min_by_key(size);
                if let Some(w) = differs {
                    return Some(Alternative { body: expr, input: self.worlds[w].args.clone() });
                }
            }
            if self.main.level >= last_level || self.budget <= floor {
                return None;
            }
            let mut it = Interp::new(prog);
            let mut spare = self.budget - floor;
            let added = {
                let mut tools = Tools { setup: &self.setup, it: &mut it, budget: &mut spare };
                self.main.grow(&mut tools, self.env)
            };
            self.budget = floor + spare;
            for id in added {
                self.note(&mut it, id);
            }
        }
    }

    pub fn limits(&self) -> Limits {
        self.limits
    }
}
