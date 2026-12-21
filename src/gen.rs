//! Deterministic input generation.
//!
//! Contracts and laws are checked on generated inputs. Generation is seeded by
//! the name of the thing under test and nothing else, so the same inputs are
//! produced on every machine and for every version of a function.

use crate::ast::*;
use crate::check::{CtorSig, ModuleEnv, MAX_TYPE_DEPTH};
use crate::interp::Program;
use crate::types::{Con, Type};
use crate::value::Value;
use std::collections::{BTreeMap, HashSet};
use std::rc::Rc;

/// SplitMix64: small, fast, and identical everywhere.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    /// A seed derived from a name (FNV-1a).
    pub fn seed_from(text: &str) -> u64 {
        text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3))
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number in `0..n`; `n` must not be zero.
    pub fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n
    }

    pub fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }

    fn between(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo + 1) as u64) as i64
    }
}

/// Literals worth trying as inputs, gathered from the spec under test.
#[derive(Clone, Debug, Default)]
pub struct Pool {
    pub ints: Vec<i64>,
    pub floats: Vec<f64>,
    pub texts: Vec<String>,
}

impl Pool {
    fn add_int(&mut self, n: i64) {
        for m in [n, n.saturating_sub(1), n.saturating_add(1)] {
            if !self.ints.contains(&m) {
                self.ints.push(m);
            }
        }
    }

    fn add_text(&mut self, s: &str) {
        if !s.is_empty() && !self.texts.iter().any(|t| t == s) {
            self.texts.push(s.to_string());
        }
    }

    fn add_pattern(&mut self, p: &Pattern) {
        match &p.kind {
            PatKind::Int(n) => self.add_int(*n),
            PatKind::Text(s) => self.add_text(s),
            PatKind::Ctor { args, .. } => args.iter().for_each(|a| self.add_pattern(a)),
            _ => {}
        }
    }

    /// Collects the literals of an expression.
    pub fn harvest(&mut self, e: &Expr) {
        walk_expr(e, &mut |e| match &e.kind {
            ExprKind::Int(n) => self.add_int(*n),
            ExprKind::Float(x) => {
                if !self.floats.contains(x) {
                    self.floats.push(*x);
                }
            }
            ExprKind::Text(s) => {
                self.add_text(s);
                for word in s.split_whitespace().filter(|w| *w != s.as_str()) {
                    self.add_text(word);
                }
            }
            ExprKind::Match { arms, .. } => arms.iter().for_each(|a| self.add_pattern(&a.pat)),
            _ => {}
        });
    }

    /// Adds the literals of another pool.
    pub fn merge(&mut self, other: &Pool) {
        for n in &other.ints {
            if !self.ints.contains(n) {
                self.ints.push(*n);
            }
        }
        for x in &other.floats {
            if !self.floats.contains(x) {
                self.floats.push(*x);
            }
        }
        for s in &other.texts {
            self.add_text(s);
        }
    }

    pub fn of_fn(f: &FnDecl) -> Pool {
        let mut pool = Pool::default();
        for e in f.requires.iter().chain(&f.ensures).chain(&f.examples).chain(f.body.as_ref()) {
            pool.harvest(e);
        }
        pool
    }
}

const ALPHABET: &[char] = &['a', 'a', 'b', 'b', 'c', 'd', 'e', 'e', 'x', 'y', 'z', ' ', ' ', 'A', 'B', 'Z', '0', '1', '9', '-', '_', ',', '.', '!'];

pub struct Gen<'a> {
    env: &'a ModuleEnv,
    prog: &'a Program,
    rng: Rng,
    pool: &'a Pool,
}

impl<'a> Gen<'a> {
    pub fn new(env: &'a ModuleEnv, prog: &'a Program, seed: u64, pool: &'a Pool) -> Gen<'a> {
        Gen { env, prog, rng: Rng::new(seed), pool }
    }

    fn int(&mut self, size: u32) -> i64 {
        if size == 0 {
            0
        } else if !self.pool.ints.is_empty() && self.rng.chance(30) {
            self.pool.ints[self.rng.below(self.pool.ints.len() as u64) as usize]
        } else if self.rng.chance(8) {
            let magnitude = if self.rng.chance(20) { 1_000_000 } else { 1_000 };
            self.rng.between(-magnitude, magnitude)
        } else {
            let reach = size as i64 * 2 + 1;
            self.rng.between(-reach, reach)
        }
    }

    fn float(&mut self, size: u32) -> f64 {
        if size == 0 {
            0.0
        } else if !self.pool.floats.is_empty() && self.rng.chance(30) {
            self.pool.floats[self.rng.below(self.pool.floats.len() as u64) as usize]
        } else {
            // Quarters are exact in binary; tenths are not, which is worth trying too.
            let divisor = if self.rng.chance(80) { 4.0 } else { 10.0 };
            self.int(size) as f64 / divisor
        }
    }

    fn random_text(&mut self, max_len: u64) -> String {
        let len = self.rng.below(max_len + 1);
        (0..len).map(|_| ALPHABET[self.rng.below(ALPHABET.len() as u64) as usize]).collect()
    }

    fn text(&mut self, size: u32) -> String {
        if size == 0 {
            return String::new();
        }
        let max_len = (size as u64).min(8);
        if self.pool.texts.is_empty() || !self.rng.chance(40) {
            return self.random_text(max_len);
        }
        let base = self.pool.texts[self.rng.below(self.pool.texts.len() as u64) as usize].clone();
        let chars: Vec<char> = base.chars().collect();
        match self.rng.below(8) {
            // Variations on a text the spec mentions are far likelier to reach
            // interesting behaviour than random characters are.
            0 => chars[..self.rng.below(chars.len() as u64 + 1) as usize].iter().collect(),
            1 => chars[self.rng.below(chars.len() as u64 + 1) as usize..].iter().collect(),
            2 => format!("{}{}", base, self.random_text(3)),
            3 => format!("{}{}", self.random_text(3), base),
            4 => {
                let other = self.pool.texts[self.rng.below(self.pool.texts.len() as u64) as usize].clone();
                format!("{} {}", base, other)
            }
            5 => base.to_uppercase(),
            _ => base,
        }
    }

    /// A value of the type, or `None` for types that cannot be generated
    /// (functions). Larger sizes give larger values; size 0 gives the smallest.
    pub fn value(&mut self, ty: &Type, size: u32) -> Option<Value> {
        let inner = size / 2;
        Some(match ty {
            Type::Int => Value::Int(self.int(size)),
            Type::Float => Value::Float(self.float(size)),
            Type::Bool => Value::Bool(size > 0 && self.rng.chance(50)),
            Type::Text => Value::text(self.text(size)),
            Type::Unit => Value::Unit,
            Type::App(Con::List, args) => {
                let len = self.rng.below((size as u64).min(6) + 1);
                Value::list((0..len).map(|_| self.value(&args[0], inner)).collect::<Option<Vec<_>>>()?)
            }
            Type::App(Con::Option, args) => {
                if size == 0 || self.rng.chance(25) {
                    Value::none()
                } else {
                    Value::some(self.value(&args[0], size - 1)?)
                }
            }
            Type::App(Con::Result, args) => {
                // Out of size, the side with the smaller smallest value ends the
                // recursion. A side that cannot be generated leaves the other.
                let ok_first = if size == 0 { self.env.min_depth(&args[0]) <= self.env.min_depth(&args[1]) } else { self.rng.chance(70) };
                let mut side = |ok: bool| self.value(&args[if ok { 0 } else { 1 }], size.saturating_sub(1)).map(|v| if ok { Value::ok(v) } else { Value::err(v) });
                match side(ok_first) {
                    Some(value) => value,
                    None => side(!ok_first)?,
                }
            }
            Type::App(Con::Pair, args) => Value::pair(self.value(&args[0], size.saturating_sub(1))?, self.value(&args[1], size.saturating_sub(1))?),
            Type::App(Con::Dict, args) => {
                let len = self.rng.below((size as u64).min(5) + 1);
                let mut map = BTreeMap::new();
                for _ in 0..len {
                    map.insert(self.value(&args[0], inner)?, self.value(&args[1], inner)?);
                }
                Value::Dict(Rc::new(map))
            }
            Type::Named(_, args) => {
                let env = self.env;
                let ctors = env.ctors_of(ty);
                // Out of size, only the constructors that end the recursion soonest
                // will do. And where the type has arguments, a constructor may be
                // one that no value can be built with at all.
                let choices: Vec<&CtorSig> = if size > 0 && args.is_empty() {
                    ctors
                } else {
                    let depths: Vec<Option<u32>> = ctors.iter().map(|c| env.ctor_depth(c, ty)).collect();
                    let smallest = depths.iter().flatten().min().copied();
                    ctors.into_iter().zip(depths).filter(|(_, depth)| depth.is_some() && (size > 0 || *depth == smallest)).map(|(c, _)| c).collect()
                };
                if choices.is_empty() {
                    return None;
                }
                let ctor = choices[self.rng.below(choices.len() as u64) as usize];
                let fields = env.ctor_fields(ctor, ty).iter().map(|(_, ft)| self.value(ft, inner)).collect::<Option<Vec<_>>>()?;
                Value::data(self.prog.ctors.get(&ctor.name)?.clone(), fields)
            }
            Type::Fn(..) | Type::Var(_) | Type::Gen(_) | Type::Param(_) => return None,
        })
    }
}

/// Every value of a type, when there are at most `limit` of them. Numbers,
/// texts and collections have no end, and neither has a type that contains
/// itself. `inside` lists the declared types the values are part of.
fn every_value(env: &ModuleEnv, prog: &Program, ty: &Type, limit: usize, inside: &mut Vec<Type>) -> Option<Vec<Value>> {
    // Every way to fill a list of fields, the first field varying slowest.
    fn every_tuple(env: &ModuleEnv, prog: &Program, types: &[Type], limit: usize, inside: &mut Vec<Type>) -> Option<Vec<Vec<Value>>> {
        let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
        for ty in types {
            let values = every_value(env, prog, ty, limit, inside)?;
            if tuples.len().checked_mul(values.len())? > limit {
                return None;
            }
            tuples = tuples.iter().flat_map(|tuple| values.iter().map(move |v| tuple.iter().cloned().chain([v.clone()]).collect())).collect();
        }
        Some(tuples)
    }
    let values = match ty {
        Type::Unit => vec![Value::Unit],
        Type::Bool => vec![Value::Bool(false), Value::Bool(true)],
        Type::App(Con::Option, args) => std::iter::once(Value::none()).chain(every_value(env, prog, &args[0], limit, inside)?.into_iter().map(Value::some)).collect(),
        Type::App(Con::Result, args) => {
            let ok = every_value(env, prog, &args[0], limit, inside)?.into_iter().map(Value::ok);
            ok.chain(every_value(env, prog, &args[1], limit, inside)?.into_iter().map(Value::err)).collect()
        }
        Type::App(Con::Pair, args) => every_tuple(env, prog, args, limit, inside)?.into_iter().map(|mut pair| Value::pair(pair.remove(0), pair.remove(0))).collect(),
        Type::Named(..) => {
            // The same type with other arguments is another type, as `Box<Bool>`
            // is inside `Box<Box<Bool>>`; one that grows as it holds itself has no end.
            if inside.contains(ty) || ty.depth() > MAX_TYPE_DEPTH {
                return None;
            }
            inside.push(ty.clone());
            let mut values = Vec::new();
            for ctor in env.ctors_of(ty) {
                let types: Vec<Type> = env.ctor_fields(ctor, ty).into_iter().map(|(_, t)| t).collect();
                let info = prog.ctors.get(&ctor.name)?;
                values.extend(every_tuple(env, prog, &types, limit, inside)?.into_iter().map(|fields| Value::data(info.clone(), fields)));
                if values.len() > limit {
                    return None;
                }
            }
            inside.pop();
            values
        }
        _ => return None,
    };
    (values.len() <= limit).then_some(values)
}

/// Every argument list for the parameters, in order, when there are at most
/// `limit` of them. An Int parameter counts as finite when `bounds` confines it.
pub fn every_case(env: &ModuleEnv, prog: &Program, params: &[(String, Type)], bounds: &BTreeMap<String, (i64, i64)>, limit: usize) -> Option<Vec<Vec<Value>>> {
    let mut cases: Vec<Vec<Value>> = vec![Vec::new()];
    for (name, ty) in params {
        let values: Vec<Value> = match (ty, bounds.get(name)) {
            (Type::Int, Some((lo, hi))) => {
                if (*hi as i128 - *lo as i128 + 1) > limit as i128 {
                    return None;
                }
                (*lo..=*hi).map(Value::Int).collect()
            }
            _ => every_value(env, prog, ty, limit, &mut Vec::new())?,
        };
        if cases.len().checked_mul(values.len())? > limit {
            return None;
        }
        cases = cases.iter().flat_map(|case| values.iter().map(move |v| case.iter().cloned().chain([v.clone()]).collect())).collect();
    }
    Some(cases)
}

/// Up to `count` distinct argument lists for the parameters, smallest first.
/// `None` when some parameter has a type that cannot be generated.
pub fn generate_cases(env: &ModuleEnv, prog: &Program, name: &str, params: &[(String, Type)], pool: &Pool, count: usize) -> Option<Vec<Vec<Value>>> {
    let mut gen = Gen::new(env, prog, Rng::seed_from(name), pool);
    let mut seen: HashSet<Vec<Value>> = HashSet::new();
    let mut cases = Vec::new();
    let attempts = count * 3;
    for attempt in 0..attempts {
        if cases.len() >= count {
            break;
        }
        // Sizes ramp from 0 to 12 over the run, so small inputs come first.
        let size = if attempt == 0 { 0 } else { 1 + (attempt * 12 / attempts) as u32 };
        let args = params.iter().map(|(_, t)| gen.value(t, size)).collect::<Option<Vec<_>>>()?;
        if seen.insert(args.clone()) {
            cases.push(args);
        }
    }
    Some(cases)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::check_module;
    use crate::parser::parse_module;

    fn setup(src: &str) -> (Module, ModuleEnv, Program) {
        let mut module = parse_module(src).unwrap();
        let env = check_module(&mut module).unwrap();
        let prog = Program::from_module(&module, &env);
        (module, env, prog)
    }

    const TYPES: &str = "
type Item = { name: Text, price: Int, qty: Int }
type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)
type Chain = { next: Option<Chain>, value: Int }
";

    fn cases(types: &[Type], count: usize) -> Vec<String> {
        let (_, env, prog) = setup(TYPES);
        let params: Vec<(String, Type)> = types.iter().enumerate().map(|(i, t)| (format!("p{}", i), t.clone())).collect();
        generate_cases(&env, &prog, "test", &params, &Pool::default(), count).unwrap().iter().map(|args| args.iter().map(Value::literal).collect::<Vec<_>>().join(", ")).collect()
    }

    #[test]
    fn generation_is_deterministic_and_starts_small() {
        let a = cases(&[Type::Int, Type::list(Type::Text)], 50);
        let b = cases(&[Type::Int, Type::list(Type::Text)], 50);
        assert_eq!(a, b);
        assert_eq!(a[0], "0, []");
        assert_eq!(a.len(), 50);
        let distinct: HashSet<&String> = a.iter().collect();
        assert_eq!(distinct.len(), a.len());
    }

    #[test]
    fn generates_every_kind_of_value() {
        let named = Type::named;
        let trees = cases(&[named("Tree")], 60);
        assert_eq!(trees[0], "Leaf");
        assert!(trees.iter().any(|t| t.starts_with("Node(Node(")), "{trees:?}");
        let chains = cases(&[named("Chain")], 40);
        assert_eq!(chains[0], "Chain(next: None, value: 0)");
        assert!(chains.iter().any(|c| c.contains("Some(Chain(")));
        let items = cases(&[Type::list(named("Item"))], 40);
        assert!(items.iter().any(|i| i.contains("Item(name: ")));
        let dicts = cases(&[Type::App(Con::Dict, vec![Type::Text, Type::Int])], 40);
        assert!(dicts.iter().any(|d| d.starts_with("dict_from([Pair(")));
        let mixed = cases(&[Type::Bool, Type::Float, Type::option(Type::pair(Type::Int, Type::Unit))], 40);
        assert!(mixed.iter().any(|m| m.contains("Some(Pair(")));
        assert!(mixed.iter().any(|m| m.contains(".25") || m.contains(".5") || m.contains(".75")));
    }

    #[test]
    fn generates_values_of_types_that_take_arguments() {
        let (_, env, prog) = setup("type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)\ntype Both<A, B> = { a: A, b: B }\ntype Light = Red | Green");
        let tree = |of: Type| Type::Named("Tree".to_string(), vec![of]);
        let cases = |ty: Type| generate_cases(&env, &prog, "t", &[("x".to_string(), ty)], &Pool::default(), 60).map(|cases| cases.iter().map(|c| c[0].literal()).collect::<Vec<_>>());
        // The fields of a case are of the types its arguments make them.
        let texts = cases(tree(Type::Text)).unwrap();
        assert_eq!(texts[0], "Leaf");
        assert!(texts.iter().any(|t| t.starts_with("Node(") && t.contains('"')), "{texts:?}");
        let nested = cases(tree(tree(Type::Bool))).unwrap();
        assert!(nested.iter().any(|t| t.contains(", Node(") && (t.contains("true") || t.contains("false"))), "{nested:?}");
        // Where the arguments have few values, so has the type.
        let both = Type::Named("Both".to_string(), vec![Type::Bool, Type::named("Light")]);
        let all = every_case(&env, &prog, &[("x".to_string(), both)], &BTreeMap::new(), 100).unwrap();
        assert_eq!(all.iter().map(|c| c[0].literal()).collect::<Vec<_>>(), ["Both(a: false, b: Red)", "Both(a: false, b: Green)", "Both(a: true, b: Red)", "Both(a: true, b: Green)"]);
        // A type parameter stands for no type in particular: nothing can be generated for it.
        assert!(cases(tree(Type::Param("T".to_string()))).is_none());
    }

    #[test]
    fn the_smallest_value_of_a_type_depends_on_its_arguments() {
        // The shortest way to a `Nest<Root>` is not through `Value`, which needs a
        // `Root`, but through `Again`, which gets by with an empty list.
        let (_, env, prog) = setup("type Nest<T> = Value(value: T) | Again(inner: Nest<List<T>>)\ntype Root = { node: Nest<Root> }\ntype Box<T> = { value: T }");
        assert_eq!(env.depths["Root"], 3);
        let nest = |of: Type| Type::Named("Nest".to_string(), vec![of]);
        assert_eq!((env.min_depth(&nest(Type::named("Root"))), env.min_depth(&nest(Type::Int))), (Some(2), Some(1)));
        let pool = Pool::default();
        let mut gen = Gen::new(&env, &prog, 7, &pool);
        assert_eq!(gen.value(&Type::named("Root"), 0).unwrap().literal(), "Root(node: Again(Value([])))");
        assert!((1..40).all(|size| gen.value(&Type::named("Root"), size).is_some()));
        // The same type with other arguments is another type: one box in another is not a box in itself.
        let boxed = |of: Type| Type::Named("Box".to_string(), vec![of]);
        let all = every_case(&env, &prog, &[("x".to_string(), boxed(boxed(Type::Bool)))], &BTreeMap::new(), 100).unwrap();
        assert_eq!(all.iter().map(|c| c[0].literal()).collect::<Vec<_>>(), ["Box(value: Box(value: false))", "Box(value: Box(value: true))"]);
        // A type that grows as it holds itself has no end of values.
        assert!(every_case(&env, &prog, &[("x".to_string(), nest(Type::Bool))], &BTreeMap::new(), 100).is_none());
    }

    #[test]
    fn functions_cannot_be_generated() {
        let (_, env, prog) = setup(TYPES);
        let params = vec![("f".to_string(), Type::func(vec![Type::Int], Type::Int))];
        assert!(generate_cases(&env, &prog, "t", &params, &Pool::default(), 10).is_none());
        assert_eq!(generate_cases(&env, &prog, "t", &[], &Pool::default(), 10).unwrap(), vec![Vec::<Value>::new()]);
    }

    #[test]
    fn the_pool_feeds_generation() {
        let (module, env, prog) = setup("fn f(code: Text, n: Int) -> Int example f(\"SAVE10\", 4200) == 1 { match code { \"VIP\" => n, _ => 0 } }");
        let pool = Pool::of_fn(module.find_fn("f").unwrap());
        assert!(pool.texts.contains(&"SAVE10".to_string()) && pool.texts.contains(&"VIP".to_string()));
        assert!(pool.ints.contains(&4200) && pool.ints.contains(&4199) && pool.ints.contains(&4201));
        let params = env.fns["f"].params.clone();
        let cases = generate_cases(&env, &prog, "f", &params, &pool, 200).unwrap();
        assert!(cases.iter().any(|c| c[0] == Value::text("VIP")));
        assert!(cases.iter().any(|c| c[0] == Value::text("SAVE10")));
        assert!(cases.iter().any(|c| c[1] == Value::Int(4200)));
    }

    #[test]
    fn a_result_that_contains_its_own_type_ends() {
        let (_, env, prog) = setup("type Chain = { next: Result<Chain, Int> }\ntype Other = { next: Result<Int, Other> }");
        let pool = Pool::default();
        let mut gen = Gen::new(&env, &prog, 7, &pool);
        assert_eq!(gen.value(&Type::named("Chain"), 0).unwrap().literal(), "Chain(next: Err(0))");
        assert_eq!(gen.value(&Type::named("Other"), 0).unwrap().literal(), "Other(next: Ok(0))");
        assert!((1..40).all(|size| gen.value(&Type::named("Chain"), size).is_some()));
    }
}
