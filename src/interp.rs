//! The evaluator.
//!
//! One tree-walking interpreter serves both compile time (checking examples,
//! contracts and laws; searching for bodies) and run time. Compile-time
//! evaluation is bounded by fuel and has no host, so it cannot loop forever
//! or touch the outside world.

use crate::ast::*;
use crate::builtins;
use crate::check::ModuleEnv;
use crate::printer::expr_flat;
use crate::value::*;
use std::collections::HashMap;
use std::fmt;
use std::rc::Rc;

/// Deepest allowed nesting of function calls.
pub const MAX_DEPTH: u32 = 10_000;

/// The most elements or bytes a built-in function may produce at once.
pub const MAX_RESULT: usize = 1 << 28;

/// Why an evaluation stopped without a value.
#[derive(Clone, Debug, PartialEq)]
pub enum Fault {
    /// A caller broke a `requires` clause.
    Requires {
        func: String,
        clause: String,
    },
    /// A function broke its own `ensures` clause; `result` is what it returned.
    Ensures {
        func: String,
        clause: String,
        result: String,
    },
    Arithmetic(String),
    Index {
        index: i64,
        len: usize,
    },
    OutOfFuel,
    TooDeep,
    /// A derived function was called before it had a body.
    NotDerived(String),
    /// An effect was attempted where none is available.
    Effect(String),
    Other(String),
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Fault::Requires { func, clause } => write!(f, "`{}` was called outside its contract (requires {})", func, clause),
            Fault::Ensures { func, clause, result } => write!(f, "`{}` returned {}, which breaks its contract (ensures {})", func, result, clause),
            Fault::Arithmetic(what) => f.write_str(what),
            Fault::Index { index, len } => write!(f, "index {} is out of range for a list of length {}", index, len),
            Fault::OutOfFuel => f.write_str("evaluation did not finish within the step limit"),
            Fault::TooDeep => write!(f, "calls nested deeper than {}", MAX_DEPTH),
            Fault::NotDerived(name) => write!(f, "`{}` has no body yet", name),
            Fault::Effect(name) => write!(f, "the `{}` effect is not available here", name),
            Fault::Other(what) => f.write_str(what),
        }
    }
}

pub fn overflow(op: &str) -> Fault {
    Fault::Arithmetic(format!("integer overflow in `{}`", op))
}

fn internal(what: &str) -> Fault {
    Fault::Other(format!("internal error: {}", what))
}

/// The outside world, as seen by effectful built-ins.
pub trait Host {
    fn print(&mut self, text: &str);
    fn read_line(&mut self) -> Option<String>;
    fn args(&mut self) -> Vec<String>;
    fn read_file(&mut self, path: &str) -> Result<String, String>;
    fn write_file(&mut self, path: &str, content: &str) -> Result<(), String>;
    fn now(&mut self) -> i64;
    fn random(&mut self) -> u64;
}

/// The real world: standard streams, the file system, the clock.
pub struct RealHost {
    pub args: Vec<String>,
    seed: u64,
}

impl RealHost {
    pub fn new(args: Vec<String>) -> RealHost {
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(1);
        RealHost { args, seed: nanos | 1 }
    }
}

impl Host for RealHost {
    fn print(&mut self, text: &str) {
        println!("{}", text);
    }

    fn read_line(&mut self) -> Option<String> {
        let mut line = String::new();
        match std::io::stdin().read_line(&mut line) {
            Ok(n) if n > 0 => Some(line.trim_end_matches(['\n', '\r']).to_string()),
            _ => None,
        }
    }

    fn args(&mut self) -> Vec<String> {
        self.args.clone()
    }

    fn read_file(&mut self, path: &str) -> Result<String, String> {
        std::fs::read_to_string(path).map_err(|e| e.to_string())
    }

    fn write_file(&mut self, path: &str, content: &str) -> Result<(), String> {
        std::fs::write(path, content).map_err(|e| e.to_string())
    }

    fn now(&mut self) -> i64 {
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_millis() as i64).unwrap_or(0)
    }

    fn random(&mut self) -> u64 {
        self.seed ^= self.seed << 13;
        self.seed ^= self.seed >> 7;
        self.seed ^= self.seed << 17;
        self.seed.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

/// A scripted world for tests: records output, replays input.
#[derive(Default)]
pub struct ScriptedHost {
    pub output: Rc<std::cell::RefCell<Vec<String>>>,
    pub input: Vec<String>,
    pub args: Vec<String>,
    pub files: HashMap<String, String>,
}

impl Host for ScriptedHost {
    fn print(&mut self, text: &str) {
        self.output.borrow_mut().push(text.to_string());
    }

    fn read_line(&mut self) -> Option<String> {
        if self.input.is_empty() {
            None
        } else {
            Some(self.input.remove(0))
        }
    }

    fn args(&mut self) -> Vec<String> {
        self.args.clone()
    }

    fn read_file(&mut self, path: &str) -> Result<String, String> {
        self.files.get(path).cloned().ok_or_else(|| "no such file".to_string())
    }

    fn write_file(&mut self, path: &str, content: &str) -> Result<(), String> {
        self.files.insert(path.to_string(), content.to_string());
        Ok(())
    }

    fn now(&mut self) -> i64 {
        0
    }

    fn random(&mut self) -> u64 {
        0
    }
}

pub struct Clause {
    pub expr: Expr,
    pub text: String,
}

pub struct FnDef {
    pub name: String,
    pub params: Vec<Rc<str>>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    /// `None` until a derived function has been given a body.
    pub body: Option<Rc<Expr>>,
}

/// Everything the evaluator needs to run a module.
#[derive(Default)]
pub struct Program {
    pub ctors: HashMap<String, Rc<CtorInfo>>,
    pub fns: HashMap<String, FnDef>,
}

impl Program {
    pub fn from_module(module: &Module, env: &ModuleEnv) -> Program {
        let mut prog = Program::default();
        for name in ["None", "Some", "Ok", "Err", "Pair"] {
            prog.ctors.insert(name.to_string(), builtin_ctor(name).unwrap());
        }
        for (name, sig) in &env.ctors {
            // The built-in ones are in already.
            if !prog.ctors.contains_key(name) {
                let info = CtorInfo { name: name.clone(), type_name: sig.type_name.clone(), tag: sig.tag, fields: sig.fields.iter().map(|(n, _)| n.clone()).collect(), is_record: sig.is_record };
                prog.ctors.insert(name.clone(), Rc::new(info));
            }
        }
        for f in module.fns() {
            let clauses = |list: &[Expr]| list.iter().map(|e| Clause { expr: e.clone(), text: expr_flat(e) }).collect();
            prog.fns.insert(
                f.name.clone(),
                FnDef {
                    name: f.name.clone(),
                    params: f.params.iter().map(|p| Rc::from(p.name.as_str())).collect(),
                    requires: clauses(&f.requires),
                    ensures: clauses(&f.ensures),
                    body: f.body.clone().map(Rc::new),
                },
            );
        }
        prog
    }

    pub fn set_body(&mut self, name: &str, body: Option<Expr>) {
        if let Some(f) = self.fns.get_mut(name) {
            f.body = body.map(Rc::new);
        }
    }
}

pub struct Interp<'p> {
    pub prog: &'p Program,
    host: Option<Box<dyn Host + 'p>>,
    fuel: u64,
    /// False while the fuel is unlimited: then nothing needs weighing.
    metered: bool,
    depth: u32,
    in_contract: bool,
    closures: u64,
    result_name: Rc<str>,
}

impl<'p> Interp<'p> {
    /// An evaluator for pure code: no host, so effects fault.
    pub fn new(prog: &'p Program) -> Interp<'p> {
        Interp { prog, host: None, fuel: u64::MAX, metered: false, depth: 0, in_contract: false, closures: 0, result_name: Rc::from("result") }
    }

    pub fn with_host(prog: &'p Program, host: Box<dyn Host + 'p>) -> Interp<'p> {
        Interp { host: Some(host), ..Interp::new(prog) }
    }

    /// Limits the work the next evaluations may do.
    pub fn set_fuel(&mut self, fuel: u64) {
        self.fuel = fuel;
        self.metered = fuel != u64::MAX;
    }

    pub fn fuel(&self) -> u64 {
        self.fuel
    }

    /// Pays for `n` units of work. Built-ins pay for what they are about to
    /// build, so this is also where a result too large to hold is refused.
    pub fn charge(&mut self, n: usize) -> Result<(), Fault> {
        match self.fuel.checked_sub(n as u64) {
            Some(_) if n > MAX_RESULT => Err(Fault::Other(format!("a result of {} elements is more than a value can hold ({})", n, MAX_RESULT))),
            Some(left) => {
                self.fuel = left;
                Ok(())
            }
            None => {
                self.fuel = 0;
                Err(Fault::OutOfFuel)
            }
        }
    }

    /// Pays for work that grows with the whole of a value, such as comparing
    /// or rendering it: one unit for each of its parts.
    pub fn weigh(&mut self, v: &Value) -> Result<(), Fault> {
        if !self.metered {
            return Ok(());
        }
        self.charge(1)?;
        match v {
            Value::Text(s) => self.charge(s.len() / 8),
            Value::List(items) => items.iter().try_for_each(|item| self.weigh(item)),
            Value::Data(d) => d.fields.iter().try_for_each(|field| self.weigh(field)),
            Value::Dict(d) => d.iter().try_for_each(|(key, value)| self.weigh(key).and_then(|_| self.weigh(value))),
            _ => Ok(()),
        }
    }

    pub fn host(&mut self, effect: &str) -> Result<&mut (dyn Host + 'p), Fault> {
        match self.host.as_mut() {
            Some(h) => Ok(h.as_mut()),
            None => Err(Fault::Effect(effect.to_string())),
        }
    }

    /// Calls a function by name, checking its contract.
    pub fn call_fn(&mut self, name: &str, args: Vec<Value>) -> Result<Value, Fault> {
        let prog: &'p Program = self.prog;
        match prog.fns.get(name) {
            Some(f) => self.call_user(f, args),
            None => match builtins::index(name) {
                Some(i) => (builtins::BUILTINS[i].imp)(self, &args),
                None => Err(Fault::Other(format!("unknown function `{}`", name))),
            },
        }
    }

    /// Whether the arguments satisfy every `requires` clause of the function.
    pub fn requires_hold(&mut self, name: &str, args: &[Value]) -> Result<bool, Fault> {
        let prog: &'p Program = self.prog;
        let Some(f) = prog.fns.get(name) else { return Ok(true) };
        let env = bind_params(&f.params, args.to_vec());
        for clause in &f.requires {
            if !self.contract(&clause.expr, &env)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn call_user(&mut self, f: &'p FnDef, args: Vec<Value>) -> Result<Value, Fault> {
        let Some(body) = &f.body else { return Err(Fault::NotDerived(f.name.clone())) };
        if args.len() != f.params.len() {
            return Err(internal("wrong number of arguments"));
        }
        if self.depth >= MAX_DEPTH {
            return Err(Fault::TooDeep);
        }
        let env = bind_params(&f.params, args);
        // Contracts are not checked while a contract is being evaluated; this
        // keeps self-referential clauses such as `ensures f(result) == result` finite.
        let checked = !self.in_contract;
        if checked {
            for clause in &f.requires {
                if !self.contract(&clause.expr, &env)? {
                    return Err(Fault::Requires { func: f.name.clone(), clause: clause.text.clone() });
                }
            }
        }
        self.depth += 1;
        let result = self.eval(body, &env);
        self.depth -= 1;
        let value = result?;
        if checked && !f.ensures.is_empty() {
            let env = env.bind(&self.result_name, value.clone());
            for clause in &f.ensures {
                if !self.contract(&clause.expr, &env)? {
                    return Err(Fault::Ensures { func: f.name.clone(), clause: clause.text.clone(), result: value.literal() });
                }
            }
        }
        Ok(value)
    }

    fn contract(&mut self, clause: &Expr, env: &Env) -> Result<bool, Fault> {
        let saved = std::mem::replace(&mut self.in_contract, true);
        let result = self.eval(clause, env);
        self.in_contract = saved;
        match result? {
            Value::Bool(b) => Ok(b),
            _ => Err(internal("a contract clause did not evaluate to Bool")),
        }
    }

    /// Calls a function value.
    pub fn call_value(&mut self, f: &Value, args: Vec<Value>) -> Result<Value, Fault> {
        let Value::Func(func) = f else { return Err(internal("called a value that is not a function")) };
        self.charge(1)?;
        match &**func {
            Func::Closure { def, env, .. } => {
                if def.params.len() != args.len() {
                    return Err(internal("wrong number of arguments to a lambda"));
                }
                if self.depth >= MAX_DEPTH {
                    return Err(Fault::TooDeep);
                }
                let mut env = env.clone();
                for (p, a) in def.params.iter().zip(args) {
                    env = env.bind(&p.name, a);
                }
                self.depth += 1;
                let result = self.eval(&def.body, &env);
                self.depth -= 1;
                result
            }
            Func::User(name) => self.call_fn(name, args),
            Func::Builtin(index) => (builtins::BUILTINS[*index].imp)(self, &args),
        }
    }

    fn eval_args(&mut self, args: &[Expr], env: &Env) -> Result<Vec<Value>, Fault> {
        let mut out = Vec::with_capacity(args.len());
        for a in args {
            out.push(self.eval(a, env)?);
        }
        Ok(out)
    }

    pub fn eval(&mut self, e: &Expr, env: &Env) -> Result<Value, Fault> {
        self.charge(1)?;
        match &e.kind {
            ExprKind::Int(n) => Ok(Value::Int(*n)),
            ExprKind::Float(x) => Ok(Value::Float(*x)),
            ExprKind::Text(s) => Ok(Value::text(s)),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Unit => Ok(Value::Unit),
            ExprKind::Var(name) => {
                if let Some(v) = env.get(name) {
                    Ok(v.clone())
                } else if self.prog.fns.contains_key(name) {
                    Ok(Value::Func(Rc::new(Func::User(name.clone()))))
                } else if let Some(index) = builtins::index(name) {
                    Ok(Value::Func(Rc::new(Func::Builtin(index))))
                } else {
                    Err(Fault::Other(format!("unknown name `{}`", name)))
                }
            }
            ExprKind::Ctor { name, args } => self.eval_ctor(name, args, env),
            ExprKind::Call { callee, args } => {
                if let ExprKind::Var(name) = &callee.kind {
                    if env.get(name).is_none() {
                        let args = self.eval_args(args, env)?;
                        return self.call_fn(name, args);
                    }
                }
                let f = self.eval(callee, env)?;
                let args = self.eval_args(args, env)?;
                self.call_value(&f, args)
            }
            // The checker has turned calls of a field's value into plain calls,
            // so this is `name(recv, args)`.
            ExprKind::Method { recv, name, args } => {
                let recv = self.eval(recv, env)?;
                let mut all = Vec::with_capacity(args.len() + 1);
                all.push(recv);
                for a in args {
                    all.push(self.eval(a, env)?);
                }
                match env.get(name) {
                    Some(f) => {
                        let f = f.clone();
                        self.call_value(&f, all)
                    }
                    None => self.call_fn(name, all),
                }
            }
            ExprKind::Field { recv, name } => match self.eval(recv, env)? {
                Value::Data(d) => match d.ctor.fields.iter().position(|f| f == name) {
                    Some(i) => Ok(d.fields[i].clone()),
                    None => Err(internal("no such field")),
                },
                _ => Err(internal("field access on a value without fields")),
            },
            ExprKind::Index { recv, index } => match (self.eval(recv, env)?, self.eval(index, env)?) {
                (Value::List(items), Value::Int(i)) => match usize::try_from(i).ok().and_then(|i| items.get(i)) {
                    Some(v) => Ok(v.clone()),
                    None => Err(Fault::Index { index: i, len: items.len() }),
                },
                _ => Err(internal("indexing needs a list and an Int")),
            },
            ExprKind::With { recv, updates } => {
                let Value::Data(d) = self.eval(recv, env)? else { return Err(internal("`with` needs a record")) };
                let mut fields = d.fields.clone();
                for (name, value) in updates {
                    let i = d.ctor.fields.iter().position(|f| f == name).ok_or_else(|| internal("no such field"))?;
                    fields[i] = self.eval(value, env)?;
                }
                Ok(Value::data(d.ctor.clone(), fields))
            }
            ExprKind::Unary { op, expr } => match (op, self.eval(expr, env)?) {
                (UnOp::Neg, Value::Int(n)) => n.checked_neg().map(Value::Int).ok_or_else(|| overflow("-")),
                (UnOp::Neg, Value::Float(x)) => Ok(Value::Float(-x)),
                (UnOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                _ => Err(internal("bad operand to a unary operator")),
            },
            ExprKind::Binary { op, lhs, rhs } => {
                let left = self.eval(lhs, env)?;
                match (op, &left) {
                    (BinOp::And, Value::Bool(false)) => return Ok(Value::Bool(false)),
                    (BinOp::Or, Value::Bool(true)) => return Ok(Value::Bool(true)),
                    (BinOp::And | BinOp::Or, Value::Bool(_)) => return self.eval(rhs, env),
                    _ => {}
                }
                let right = self.eval(rhs, env)?;
                self.binary(*op, left, right)
            }
            ExprKind::If { cond, then, els } => match (self.eval(cond, env)?, els) {
                (Value::Bool(true), _) => self.eval(then, env),
                (Value::Bool(false), Some(els)) => self.eval(els, env),
                (Value::Bool(false), None) => Ok(Value::Unit),
                _ => Err(internal("`if` condition is not a Bool")),
            },
            ExprKind::Match { scrutinee, arms } => {
                let value = self.eval(scrutinee, env)?;
                for arm in arms {
                    if let Some(env) = bind_pattern(&arm.pat, &value, env.clone()) {
                        return self.eval(&arm.body, &env);
                    }
                }
                Err(Fault::Other(format!("no `match` arm fits {}", value.literal())))
            }
            ExprKind::Lambda(def) => {
                self.closures += 1;
                Ok(Value::Func(Rc::new(Func::Closure { id: self.closures, def: def.clone(), env: env.clone() })))
            }
            ExprKind::List(items) => Ok(Value::list(self.eval_args(items, env)?)),
            ExprKind::Block(stmts) => {
                let mut env = env.clone();
                let mut last = Value::Unit;
                for stmt in stmts {
                    last = Value::Unit;
                    match stmt {
                        Stmt::Let { name, value, .. } => {
                            let v = self.eval(value, &env)?;
                            env = env.bind(name, v);
                        }
                        Stmt::For { var, iter, body, .. } => {
                            let Value::List(items) = self.eval(iter, &env)? else { return Err(internal("`for` needs a list")) };
                            for item in items.iter() {
                                self.eval(body, &env.bind(var, item.clone()))?;
                            }
                        }
                        Stmt::Expr(e) => last = self.eval(e, &env)?,
                    }
                }
                Ok(last)
            }
        }
    }

    fn eval_ctor(&mut self, name: &str, args: &[CtorArg], env: &Env) -> Result<Value, Fault> {
        let ctor = self.prog.ctors.get(name).cloned().ok_or_else(|| Fault::Other(format!("unknown constructor `{}`", name)))?;
        let mut fields: Vec<Option<Value>> = vec![None; ctor.fields.len()];
        for (i, arg) in args.iter().enumerate() {
            let value = self.eval(&arg.value, env)?;
            let slot = match &arg.name {
                Some(n) => ctor.fields.iter().position(|f| f == n),
                None => Some(i),
            };
            match slot.and_then(|s| fields.get_mut(s)) {
                Some(field) => *field = Some(value),
                None => return Err(internal("constructor argument has no field")),
            }
        }
        let fields: Option<Vec<Value>> = fields.into_iter().collect();
        Ok(Value::data(ctor, fields.ok_or_else(|| internal("constructor is missing a field"))?))
    }

    /// Applies a binary operator other than `&&` and `||`.
    pub fn binary(&mut self, op: BinOp, a: Value, b: Value) -> Result<Value, Fault> {
        use Value::{Bool, Float, Int, List, Text};
        let finite = |x: f64| if x.is_finite() { Ok(Float(x)) } else { Err(Fault::Arithmetic(format!("float overflow in `{}`", op.symbol()))) };
        let zero = || Fault::Arithmetic("division by zero".to_string());
        match (op, a, b) {
            (BinOp::Add, Int(x), Int(y)) => x.checked_add(y).map(Int).ok_or_else(|| overflow("+")),
            (BinOp::Sub, Int(x), Int(y)) => x.checked_sub(y).map(Int).ok_or_else(|| overflow("-")),
            (BinOp::Mul, Int(x), Int(y)) => x.checked_mul(y).map(Int).ok_or_else(|| overflow("*")),
            (BinOp::Div | BinOp::Rem, Int(_), Int(0)) => Err(zero()),
            (BinOp::Div, Int(x), Int(y)) => x.checked_div(y).map(Int).ok_or_else(|| overflow("/")),
            (BinOp::Rem, Int(x), Int(y)) => x.checked_rem(y).map(Int).ok_or_else(|| overflow("%")),
            (BinOp::Add, Float(x), Float(y)) => finite(x + y),
            (BinOp::Sub, Float(x), Float(y)) => finite(x - y),
            (BinOp::Mul, Float(x), Float(y)) => finite(x * y),
            (BinOp::Div | BinOp::Rem, Float(_), Float(0.0)) => Err(zero()),
            (BinOp::Div, Float(x), Float(y)) => finite(x / y),
            (BinOp::Rem, Float(x), Float(y)) => finite(x % y),
            (BinOp::Add, Text(x), Text(y)) => {
                self.charge(x.len() + y.len())?;
                let mut s = String::with_capacity(x.len() + y.len());
                s.push_str(&x);
                s.push_str(&y);
                Ok(Value::text(s))
            }
            (BinOp::Add, List(x), List(y)) => {
                self.charge(x.len() + y.len())?;
                let mut items = Vec::with_capacity(x.len() + y.len());
                items.extend(x.iter().cloned());
                items.extend(y.iter().cloned());
                Ok(Value::list(items))
            }
            (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, a, b) => {
                // A comparison stops at the first difference, so it does no more work than either side holds.
                self.weigh(&a)?;
                Ok(Bool(match op {
                    BinOp::Eq => a == b,
                    BinOp::Ne => a != b,
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    _ => a >= b,
                }))
            }
            (op, a, b) => Err(internal(&format!("cannot apply `{}` to {} and {}", op.symbol(), a.literal(), b.literal()))),
        }
    }
}

fn bind_params(params: &[Rc<str>], args: Vec<Value>) -> Env {
    let mut env = Env::empty();
    for (p, a) in params.iter().zip(args) {
        env = env.bind(p, a);
    }
    env
}

fn bind_pattern(pat: &Pattern, value: &Value, env: Env) -> Option<Env> {
    match (&pat.kind, value) {
        (PatKind::Wild, _) => Some(env),
        (PatKind::Bind(name), _) => Some(env.bind(name, value.clone())),
        (PatKind::Int(n), Value::Int(m)) => (n == m).then_some(env),
        (PatKind::Text(s), Value::Text(t)) => (s.as_str() == &**t).then_some(env),
        (PatKind::Bool(b), Value::Bool(c)) => (b == c).then_some(env),
        (PatKind::Ctor { name, args }, Value::Data(d)) if d.ctor.name == *name && d.fields.len() == args.len() => args.iter().zip(&d.fields).try_fold(env, |env, (p, v)| bind_pattern(p, v, env)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::{check_expr, check_module};
    use crate::diag::render_all;
    use crate::parser::{parse_expr, parse_module};

    const MODULE: &str = r#"
type Item = { name: Text, price: Int, qty: Int }
type Shape = Circle(radius: Float) | Rect(w: Float, h: Float) | Dot
type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)

fn fact(n: Int) -> Int requires n >= 0 ensures result >= 1 { if n == 0 { 1 } else { n * fact(n - 1) } }
fn forever(n: Int) -> Int { forever(n + 1) }
fn area(s: Shape) -> Float { match s { Circle(r) => 3 * r * r, Rect(w, h) => w * h, Dot => 0 } }
fn insert(t: Tree, v: Int) -> Tree {
  match t {
    Leaf => Node(Leaf, v, Leaf)
    Node(l, x, r) => if v < x { Node(insert(l, v), x, r) } else { Node(l, x, insert(r, v)) }
  }
}
fn walk(t: Tree) -> List<Int> { match t { Leaf => [], Node(l, x, r) => walk(l) + [x] + walk(r) } }
fn tree_sort(xs: List<Int>) -> List<Int> { walk(fold(xs, Leaf, insert)) }
fn liar(x: Int) -> Int ensures result > x { x }
fn slug(s: Text) -> Text ensures slug(result) == result { lower(replace(trim(s), " ", "-")) }
fn total(items: List<Item>) -> Int { items.map(i => i.price * i.qty).sum() }
fn adder(n: Int) -> (Int) -> Int { x => x + n }
fn greet(names: List<Text>) uses io {
  for name in names { print("hello " + name) }
  print(length(names))
}
"#;

    fn run_with(host: Option<ScriptedHost>, expr: &str) -> String {
        let mut module = parse_module(MODULE).unwrap_or_else(|d| panic!("{}", d.render(MODULE, "module")));
        let env = check_module(&mut module).unwrap_or_else(|d| panic!("{}", render_all(&d, MODULE, "module")));
        let prog = Program::from_module(&module, &env);
        let mut e = parse_expr(expr).unwrap_or_else(|d| panic!("{}", d.render(expr, "expr")));
        let mut it = match host {
            Some(h) => Interp::with_host(&prog, Box::new(h)),
            None => {
                check_expr(&env, &mut e).unwrap_or_else(|d| panic!("{}", render_all(&d, expr, "expr")));
                Interp::new(&prog)
            }
        };
        it.set_fuel(2_000_000);
        match it.eval(&e, &Env::empty()) {
            Ok(v) => v.literal(),
            Err(f) => format!("fault: {}", f),
        }
    }

    fn run(expr: &str) -> String {
        run_with(None, expr)
    }

    #[test]
    fn integer_arithmetic_is_checked() {
        assert_eq!(run("7 / 2"), "3");
        assert_eq!(run("-7 / 2"), "-3");
        assert_eq!(run("-7 % 2"), "-1");
        assert_eq!(run("2 + 3 * 4 - 1"), "13");
        assert_eq!(run("1 / 0"), "fault: division by zero");
        assert_eq!(run("1 % 0"), "fault: division by zero");
        assert_eq!(run("9223372036854775807 + 1"), "fault: integer overflow in `+`");
        assert_eq!(run("-9223372036854775807 - 2"), "fault: integer overflow in `-`");
        assert_eq!(run("4611686018427387904 * 2"), "fault: integer overflow in `*`");
    }

    #[test]
    fn floats_stay_finite() {
        assert_eq!(run("1.5 + 2"), "3.5");
        assert_eq!(run("1 / 4.0"), "0.25");
        assert_eq!(run("7.5 % 2"), "1.5");
        assert_eq!(run("1.0 / 0"), "fault: division by zero");
        assert_eq!(run("1e308 * 10"), "fault: float overflow in `*`");
        assert_eq!(run("0.0 == -0.0"), "true");
    }

    #[test]
    fn text_lists_and_comparisons() {
        assert_eq!(run("\"ab\" + \"cd\""), "\"abcd\"");
        assert_eq!(run("\"apple\" < \"banana\""), "true");
        assert_eq!(run("[1, 2] + [3]"), "[1, 2, 3]");
        assert_eq!(run("[10, 20, 30][1]"), "20");
        assert_eq!(run("[10, 20][2]"), "fault: index 2 is out of range for a list of length 2");
        assert_eq!(run("[10, 20][-1]"), "fault: index -1 is out of range for a list of length 2");
        assert_eq!(run("[1, 2] == [1, 2] && [1] != [2]"), "true");
        assert_eq!(run("false && 1 / 0 == 0"), "false");
        assert_eq!(run("true || 1 / 0 == 0"), "true");
        assert_eq!(run("!(1 < 2)"), "false");
    }

    #[test]
    fn records_enums_and_patterns() {
        assert_eq!(run("Item(qty: 2, name: \"pen\", price: 3)"), "Item(name: \"pen\", price: 3, qty: 2)");
        assert_eq!(run("Item(\"pen\", 3, 2).price"), "3");
        assert_eq!(run("Item(\"pen\", 3, 2) with (qty: 9, price: 1)"), "Item(name: \"pen\", price: 1, qty: 9)");
        assert_eq!(run("total([Item(\"pen\", 3, 2), Item(\"ink\", 10, 1)])"), "16");
        assert_eq!(run("area(Circle(2))"), "12.0");
        assert_eq!(run("area(Rect(w: 2, h: 2.5))"), "5.0");
        assert_eq!(run("area(Dot)"), "0.0");
        assert_eq!(run("match Some(Pair(1, \"a\")) { Some(Pair(n, _)) => n, None => 0 }"), "1");
        assert_eq!(run("match 5 { 0 => \"zero\", -5 => \"minus\", n => to_text(n) }"), "\"5\"");
        assert_eq!(run("match \"b\" { \"a\" => 1, \"b\" => 2, _ => 3 }"), "2");
        assert_eq!(run("Pair(1, 2).second"), "2");
        assert_eq!(run("tree_sort([3, 1, 2, 1])"), "[1, 1, 2, 3]");
    }

    #[test]
    fn functions_closures_and_methods() {
        assert_eq!(run("fact(10)"), "3628800");
        assert_eq!(run("adder(10)(5)"), "15");
        assert_eq!(run("map([1, 2, 3], adder(1))"), "[2, 3, 4]");
        assert_eq!(run("fold([1, 2, 3], 0, (acc, x) => acc + x * x)"), "14");
        assert_eq!(run("[3, 1, 2].sort().reverse().map(x => x * 10)"), "[30, 20, 10]");
        assert_eq!(run("{ let x = 1; let x = x + 1; let f = y => x * y; f(21) }"), "42");
        assert_eq!(run("sort_by([\"ccc\", \"a\", \"bb\"], length)"), "[\"a\", \"bb\", \"ccc\"]");
        assert_eq!(run("map(Some(2), x => x + 1)"), "Some(3)");
        assert_eq!(run("filter(range(0, 10), x => x % 3 == 0)"), "[0, 3, 6, 9]");
        assert_eq!(run("entries(group_by([1, 2, 3, 4], x => x % 2))"), "[Pair(0, [2, 4]), Pair(1, [1, 3])]");
    }

    #[test]
    fn contracts_are_enforced() {
        assert_eq!(run("fact(-1)"), "fault: `fact` was called outside its contract (requires n >= 0)");
        assert_eq!(run("liar(1)"), "fault: `liar` returned 1, which breaks its contract (ensures result > x)");
        // A clause that refers to its own function does not recurse forever.
        assert_eq!(run("slug(\"  Hello World \")"), "\"hello-world\"");
    }

    #[test]
    fn evaluation_is_bounded() {
        assert_eq!(run("forever(0)"), format!("fault: calls nested deeper than {}", MAX_DEPTH));
        assert_eq!(run("sum(range(0, 100000000))"), "fault: evaluation did not finish within the step limit");
        assert_eq!(run("fold(range(0, 40), \"x\", (s, i) => s + s)"), "fault: evaluation did not finish within the step limit");
        assert_eq!(run("repeat(\"ab\", 1000000000)"), "fault: evaluation did not finish within the step limit");
        // Work that grows with the size of a value is paid for, however compactly the value was built.
        let doubled = "fold(range(0, 40), Leaf, (t, i) => Node(t, i, t))";
        assert_eq!(run(&format!("{{ let t = {}; t == t }}", doubled)), "fault: evaluation did not finish within the step limit");
        assert_eq!(run(&format!("length(to_text({}))", doubled)), "fault: evaluation did not finish within the step limit");
        assert_eq!(run(&format!("contains([{}], Leaf)", doubled)), "fault: evaluation did not finish within the step limit");
        assert_eq!(run("length(fold(range(0, 1000), range(0, 10000), (ys, i) => map(ys, abs)))"), "fault: evaluation did not finish within the step limit");
    }

    #[test]
    fn a_result_too_large_to_hold_is_a_fault_even_without_a_step_limit() {
        let mut module = parse_module(MODULE).unwrap();
        let env = check_module(&mut module).unwrap();
        let prog = Program::from_module(&module, &env);
        for source in ["repeat(\"xx\", 4611686018427387904)", "range(0, 4611686018427387904)", "pad_left(\"\", 9223372036854775807, \"x\")"] {
            let mut e = parse_expr(source).unwrap();
            check_expr(&env, &mut e).unwrap();
            let fault = Interp::new(&prog).eval(&e, &Env::empty()).err().unwrap().to_string();
            assert!(fault.ends_with("is more than a value can hold (268435456)"), "{source}: {fault}");
        }
    }

    #[test]
    fn a_method_call_is_the_call_the_checker_resolved() {
        // A field that holds a function is called, on records and pairs alike.
        assert_eq!(run("Pair((x: Int) => x + 1, 0).first(41)"), "42");
        assert_eq!(run("Pair(0, () => 7).second()"), "7");
        // Anything else is the function of that name, checked like any call.
        assert_eq!(run("[3, 1, 2].sort().first()"), "Some(1)");
        assert_eq!(run("4.sqrt()"), "2.0");
        assert_eq!(run("(1 + 3).sqrt()"), "2.0");
    }

    #[test]
    fn the_smallest_int_can_be_written() {
        assert_eq!(run("-9223372036854775808"), "-9223372036854775808");
        assert_eq!(run("-9223372036854775807 - 1 == -9223372036854775808"), "true");
        assert_eq!(run("match -9223372036854775808 { -9223372036854775808 => 1, _ => 0 }"), "1");
        assert!(parse_expr("9223372036854775808").is_err());
        assert!(parse_expr("match x { 9223372036854775808 => 1, _ => 0 }").is_err());
    }

    #[test]
    fn effects_go_through_the_host() {
        let host = ScriptedHost::default();
        let output = host.output.clone();
        assert_eq!(run_with(Some(host), "greet([\"ada\", \"bob\"])"), "()");
        assert_eq!(*output.borrow(), ["hello ada", "hello bob", "2"]);
        let host = ScriptedHost { input: vec!["line one".into()], ..Default::default() };
        assert_eq!(run_with(Some(host), "[read_line(), read_line()]"), "[Some(\"line one\"), None]");
        let host = ScriptedHost::default();
        assert_eq!(run_with(Some(host), "{ let w = write_file(\"a.txt\", \"hi\"); [read_file(\"a.txt\"), read_file(\"b.txt\")] }"), "[Ok(\"hi\"), Err(\"no such file\")]");
    }
}
