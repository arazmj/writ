//! Run-time values.
//!
//! Values are immutable and carry enough information to print, compare and
//! hash themselves. All values have a total order, which makes sorting, set
//! and dictionary operations deterministic.

use crate::ast::LambdaDef;
use crate::printer::text_literal;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

/// What a value needs to know about the constructor that built it.
#[derive(Debug, PartialEq)]
pub struct CtorInfo {
    pub name: String,
    pub type_name: String,
    /// Position among the constructors of the type; orders its values.
    pub tag: u32,
    pub fields: Vec<String>,
    /// Records print their field names; enum variants print positionally.
    pub is_record: bool,
}

pub struct Data {
    pub ctor: Rc<CtorInfo>,
    pub fields: Vec<Value>,
}

pub enum Func {
    Closure { id: u64, def: Rc<LambdaDef>, env: Env },
    User(String),
    Builtin(usize),
}

#[derive(Clone)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(i64),
    Float(f64),
    Text(Rc<str>),
    List(Rc<Vec<Value>>),
    Data(Rc<Data>),
    Dict(Rc<BTreeMap<Value, Value>>),
    Func(Rc<Func>),
}

thread_local! {
    static BUILTIN_CTORS: [Rc<CtorInfo>; 5] = {
        let ctor = |name: &str, type_name: &str, tag: u32, fields: &[&str]| {
            Rc::new(CtorInfo { name: name.into(), type_name: type_name.into(), tag, fields: fields.iter().map(|f| f.to_string()).collect(), is_record: false })
        };
        [
            ctor("None", "Option", 0, &[]),
            ctor("Some", "Option", 1, &["value"]),
            ctor("Ok", "Result", 0, &["value"]),
            ctor("Err", "Result", 1, &["error"]),
            ctor("Pair", "Pair", 0, &["first", "second"]),
        ]
    };
}

/// The constructors of `Option`, `Result` and `Pair`.
pub fn builtin_ctor(name: &str) -> Option<Rc<CtorInfo>> {
    BUILTIN_CTORS.with(|ctors| ctors.iter().find(|c| c.name == name).cloned())
}

fn builtin(index: usize, fields: Vec<Value>) -> Value {
    Value::Data(Rc::new(Data { ctor: BUILTIN_CTORS.with(|c| c[index].clone()), fields }))
}

impl Value {
    pub fn text(s: impl AsRef<str>) -> Value {
        Value::Text(Rc::from(s.as_ref()))
    }

    pub fn list(items: Vec<Value>) -> Value {
        Value::List(Rc::new(items))
    }

    pub fn none() -> Value {
        builtin(0, Vec::new())
    }

    pub fn some(v: Value) -> Value {
        builtin(1, vec![v])
    }

    pub fn option(v: Option<Value>) -> Value {
        v.map(Value::some).unwrap_or_else(Value::none)
    }

    pub fn ok(v: Value) -> Value {
        builtin(2, vec![v])
    }

    pub fn err(v: Value) -> Value {
        builtin(3, vec![v])
    }

    pub fn pair(a: Value, b: Value) -> Value {
        builtin(4, vec![a, b])
    }

    pub fn data(ctor: Rc<CtorInfo>, fields: Vec<Value>) -> Value {
        Value::Data(Rc::new(Data { ctor, fields }))
    }

    /// The payload of `Some(x)`; `None` for anything else.
    pub fn as_some(&self) -> Option<&Value> {
        match self {
            Value::Data(d) if d.ctor.type_name == "Option" && d.ctor.tag == 1 => d.fields.first(),
            _ => None,
        }
    }

    fn rank(&self) -> u8 {
        match self {
            Value::Unit => 0,
            Value::Bool(_) => 1,
            Value::Int(_) => 2,
            Value::Float(_) => 3,
            Value::Text(_) => 4,
            Value::List(_) => 5,
            Value::Data(_) => 6,
            Value::Dict(_) => 7,
            Value::Func(_) => 8,
        }
    }

    /// Writ source that evaluates to this value.
    pub fn literal(&self) -> String {
        let mut out = String::new();
        self.write_literal(&mut out);
        out
    }

    fn write_literal(&self, out: &mut String) {
        let join = |out: &mut String, items: &mut dyn Iterator<Item = &Value>| {
            for (i, v) in items.enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                v.write_literal(out);
            }
        };
        match self {
            Value::Unit => out.push_str("()"),
            Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Value::Int(n) => out.push_str(&n.to_string()),
            Value::Float(x) => out.push_str(&format!("{:?}", x)),
            Value::Text(s) => out.push_str(&text_literal(s)),
            Value::List(items) => {
                out.push('[');
                join(out, &mut items.iter());
                out.push(']');
            }
            Value::Data(d) => {
                out.push_str(&d.ctor.name);
                if d.fields.is_empty() {
                    return;
                }
                out.push('(');
                for (i, v) in d.fields.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    if d.ctor.is_record {
                        out.push_str(&d.ctor.fields[i]);
                        out.push_str(": ");
                    }
                    v.write_literal(out);
                }
                out.push(')');
            }
            Value::Dict(map) if map.is_empty() => out.push_str("dict()"),
            Value::Dict(map) => {
                out.push_str("dict_from([");
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str("Pair(");
                    k.write_literal(out);
                    out.push_str(", ");
                    v.write_literal(out);
                    out.push(')');
                }
                out.push_str("])");
            }
            Value::Func(_) => out.push_str("<function>"),
        }
    }

    /// What `to_text` produces: text as it is, anything else as its literal.
    pub fn to_text(&self) -> String {
        match self {
            Value::Text(s) => s.to_string(),
            other => other.literal(),
        }
    }
}

impl Func {
    fn key(&self) -> (u8, u64, &str) {
        match self {
            Func::Closure { id, .. } => (0, *id, ""),
            Func::Builtin(index) => (1, *index as u64, ""),
            Func::User(name) => (2, 0, name),
        }
    }
}

impl Ord for Value {
    fn cmp(&self, other: &Value) -> Ordering {
        match (self, other) {
            (Value::Unit, Value::Unit) => Ordering::Equal,
            (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
            (Value::Int(a), Value::Int(b)) => a.cmp(b),
            // Floats are always finite, so this order is total. It treats -0.0 as 0.0.
            (Value::Float(a), Value::Float(b)) => a.partial_cmp(b).unwrap_or(Ordering::Equal),
            (Value::Text(a), Value::Text(b)) => a.cmp(b),
            (Value::List(a), Value::List(b)) => a.iter().cmp(b.iter()),
            (Value::Data(a), Value::Data(b)) => {
                a.ctor.type_name.cmp(&b.ctor.type_name).then(a.ctor.tag.cmp(&b.ctor.tag)).then_with(|| a.ctor.name.cmp(&b.ctor.name)).then_with(|| a.fields.iter().cmp(b.fields.iter()))
            }
            (Value::Dict(a), Value::Dict(b)) => a.iter().cmp(b.iter()),
            (Value::Func(a), Value::Func(b)) => a.key().cmp(&b.key()),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Value) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for Value {
    fn eq(&self, other: &Value) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Value {}

impl Hash for Value {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.rank().hash(h);
        match self {
            Value::Unit => {}
            Value::Bool(b) => b.hash(h),
            Value::Int(n) => n.hash(h),
            Value::Float(x) => (if *x == 0.0 { 0.0f64 } else { *x }).to_bits().hash(h),
            Value::Text(s) => s.hash(h),
            Value::List(items) => {
                items.len().hash(h);
                items.iter().for_each(|v| v.hash(h));
            }
            Value::Data(d) => {
                d.ctor.name.hash(h);
                d.fields.iter().for_each(|v| v.hash(h));
            }
            Value::Dict(map) => {
                map.len().hash(h);
                map.iter().for_each(|(k, v)| {
                    k.hash(h);
                    v.hash(h);
                });
            }
            Value::Func(f) => f.key().hash(h),
        }
    }
}

impl std::fmt::Debug for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.literal())
    }
}

/// An immutable chain of variable bindings.
#[derive(Clone, Default)]
pub struct Env(Option<Rc<EnvNode>>);

struct EnvNode {
    name: Rc<str>,
    value: Value,
    next: Env,
}

impl Env {
    pub fn empty() -> Env {
        Env(None)
    }

    pub fn bind(&self, name: &Rc<str>, value: Value) -> Env {
        Env(Some(Rc::new(EnvNode { name: name.clone(), value, next: self.clone() })))
    }

    pub fn get(&self, name: &str) -> Option<&Value> {
        let mut cur = &self.0;
        while let Some(node) = cur {
            if &*node.name == name {
                return Some(&node.value);
            }
            cur = &node.next.0;
        }
        None
    }
}

impl Drop for Env {
    // Unlinks long chains iteratively so that dropping one cannot overflow the stack.
    fn drop(&mut self) {
        let mut cur = self.0.take();
        while let Some(node) = cur {
            match Rc::try_unwrap(node) {
                Ok(mut node) => cur = node.next.0.take(),
                Err(_) => break,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::hash_map::DefaultHasher;

    fn hash(v: &Value) -> u64 {
        let mut h = DefaultHasher::new();
        v.hash(&mut h);
        h.finish()
    }

    fn item(name: &str, qty: i64) -> Value {
        let ctor = Rc::new(CtorInfo { name: "Item".into(), type_name: "Item".into(), tag: 0, fields: vec!["name".into(), "qty".into()], is_record: true });
        Value::data(ctor, vec![Value::text(name), Value::Int(qty)])
    }

    #[test]
    fn literals_are_writ_source() {
        assert_eq!(Value::list(vec![Value::Int(-1), Value::Float(2.0), Value::text("a\"b")]).literal(), "[-1, 2.0, \"a\\\"b\"]");
        assert_eq!(item("pen", 2).literal(), "Item(name: \"pen\", qty: 2)");
        assert_eq!(Value::some(Value::pair(Value::Int(1), Value::none())).literal(), "Some(Pair(1, None))");
        let dict: BTreeMap<Value, Value> = [(Value::text("b"), Value::Int(2)), (Value::text("a"), Value::Int(1))].into_iter().collect();
        assert_eq!(Value::Dict(Rc::new(dict)).literal(), "dict_from([Pair(\"a\", 1), Pair(\"b\", 2)])");
        assert_eq!(Value::text("raw").to_text(), "raw");
        assert_eq!(Value::Int(3).to_text(), "3");
    }

    #[test]
    fn equality_order_and_hash_agree() {
        assert_eq!(item("pen", 2), item("pen", 2));
        assert_eq!(hash(&item("pen", 2)), hash(&item("pen", 2)));
        assert_ne!(item("pen", 2), item("pen", 3));
        assert!(item("ink", 9) < item("pen", 2));
        assert!(Value::none() < Value::some(Value::Int(0)));
        assert_eq!(Value::Float(0.0), Value::Float(-0.0));
        assert_eq!(hash(&Value::Float(0.0)), hash(&Value::Float(-0.0)));
        assert!(Value::list(vec![Value::Int(1)]) < Value::list(vec![Value::Int(1), Value::Int(0)]));
        assert_ne!(Value::Int(1), Value::Float(1.0));
    }

    #[test]
    fn env_lookup_finds_the_innermost_binding() {
        let x: Rc<str> = Rc::from("x");
        let y: Rc<str> = Rc::from("y");
        let env = Env::empty().bind(&x, Value::Int(1)).bind(&y, Value::Int(2)).bind(&x, Value::Int(3));
        assert_eq!(env.get("x"), Some(&Value::Int(3)));
        assert_eq!(env.get("y"), Some(&Value::Int(2)));
        assert_eq!(env.get("z"), None);
        let mut long = Env::empty();
        for i in 0..200_000 {
            long = long.bind(&x, Value::Int(i));
        }
        drop(long);
    }
}
