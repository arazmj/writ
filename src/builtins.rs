//! Built-in functions: signatures, documentation and implementations.
//!
//! Everything a pure built-in allocates is paid for in fuel first, so
//! compile-time evaluation of an arbitrary candidate body stays bounded.

use crate::interp::{overflow, Fault, Interp};
use crate::types::Scheme;
use crate::value::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::OnceLock;

pub type Imp = fn(&mut Interp, &[Value]) -> Result<Value, Fault>;

pub struct Builtin {
    pub name: &'static str,
    /// One signature per overload. The first argument selects the overload.
    pub sigs: &'static [&'static str],
    pub effect: Option<&'static str>,
    pub doc: &'static str,
    pub imp: Imp,
}

/// The effects a function can declare with `uses`.
pub const EFFECTS: &[&str] = &["io", "fs", "clock", "random"];

const fn pure(name: &'static str, sigs: &'static [&'static str], doc: &'static str, imp: Imp) -> Builtin {
    Builtin { name, sigs, effect: None, doc, imp }
}

const fn effect(name: &'static str, sigs: &'static [&'static str], effect: &'static str, doc: &'static str, imp: Imp) -> Builtin {
    Builtin { name, sigs, effect: Some(effect), doc, imp }
}

pub fn index(name: &str) -> Option<usize> {
    static INDEX: OnceLock<HashMap<&'static str, usize>> = OnceLock::new();
    INDEX.get_or_init(|| BUILTINS.iter().enumerate().map(|(i, b)| (b.name, i)).collect()).get(name).copied()
}

pub fn lookup(name: &str) -> Option<&'static Builtin> {
    index(name).map(|i| &BUILTINS[i])
}

/// The parsed signatures of a built-in, one per overload.
pub fn schemes(name: &str) -> &'static [Scheme] {
    static SCHEMES: OnceLock<Vec<Vec<Scheme>>> = OnceLock::new();
    let all = SCHEMES.get_or_init(|| BUILTINS.iter().map(|b| b.sigs.iter().map(|s| Scheme::parse(s)).collect()).collect());
    index(name).map(|i| all[i].as_slice()).unwrap_or(&[])
}

fn bad(name: &str) -> Fault {
    Fault::Other(format!("internal error: bad arguments to `{}`", name))
}

fn count(n: usize) -> Value {
    Value::Int(n as i64)
}

fn text(s: String) -> Value {
    Value::Text(Rc::from(s))
}

/// Clamps `[start, end)` to a sequence of `len` items.
fn bounds(len: usize, start: i64, end: i64) -> (usize, usize) {
    let lo = start.clamp(0, len as i64) as usize;
    let hi = end.clamp(0, len as i64) as usize;
    (lo, hi.max(lo))
}

fn char_range(s: &str, lo: usize, hi: usize) -> Value {
    text(s.chars().skip(lo).take(hi - lo).collect())
}

fn float_to_int(x: f64, what: &str) -> Result<Value, Fault> {
    // 2^63, the first Float beyond the Int range on either side.
    if (-9.223372036854776e18..9.223372036854776e18).contains(&x) {
        Ok(Value::Int(x as i64))
    } else {
        Err(overflow(what))
    }
}

fn truth(v: Value) -> Result<bool, Fault> {
    match v {
        Value::Bool(b) => Ok(b),
        _ => Err(bad("a predicate")),
    }
}

fn call1(it: &mut Interp, f: &Value, x: &Value) -> Result<Value, Fault> {
    it.call_value(f, vec![x.clone()])
}

fn parse_int(s: &str) -> Option<i64> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

fn parse_float(s: &str) -> Option<f64> {
    if !s.bytes().any(|b| b.is_ascii_digit()) || !s.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-')) {
        return None;
    }
    s.parse::<f64>().ok().filter(|x| x.is_finite())
}

fn pad(it: &mut Interp, s: &str, width: i64, fill: &str, left: bool) -> Result<Value, Fault> {
    let len = s.chars().count() as i64;
    if width <= len || fill.is_empty() {
        return Ok(Value::text(s));
    }
    let need = (width - len) as usize;
    it.charge(need)?;
    let filler: String = fill.chars().cycle().take(need).collect();
    Ok(text(if left { filler + s } else { s.to_string() + &filler }))
}

pub static BUILTINS: &[Builtin] = &[
    // ---- numbers --------------------------------------------------------
    pure("abs", &["(Int) -> Int", "(Float) -> Float"], "absolute value", |_, a| match a {
        [Value::Int(n)] => n.checked_abs().map(Value::Int).ok_or_else(|| overflow("abs")),
        [Value::Float(x)] => Ok(Value::Float(x.abs())),
        _ => Err(bad("abs")),
    }),
    pure("min", &["(Int, Int) -> Int", "(Float, Float) -> Float", "(Text, Text) -> Text"], "the smaller of two values", |_, a| match a {
        [x, y] => Ok(if y < x { y.clone() } else { x.clone() }),
        _ => Err(bad("min")),
    }),
    pure("max", &["(Int, Int) -> Int", "(Float, Float) -> Float", "(Text, Text) -> Text"], "the larger of two values", |_, a| match a {
        [x, y] => Ok(if y > x { y.clone() } else { x.clone() }),
        _ => Err(bad("max")),
    }),
    pure("clamp", &["(Int, Int, Int) -> Int", "(Float, Float, Float) -> Float"], "clamp(x, lo, hi): x limited to lo..hi; lo must not exceed hi", |_, a| match a {
        [_, lo, hi] if lo > hi => Err(Fault::Other("clamp: lo is greater than hi".to_string())),
        [x, lo, hi] => Ok(if x < lo {
            lo.clone()
        } else if x > hi {
            hi.clone()
        } else {
            x.clone()
        }),
        _ => Err(bad("clamp")),
    }),
    pure("pow", &["(Int, Int) -> Int"], "pow(base, exponent); the exponent must not be negative", |_, a| match a {
        [Value::Int(_), Value::Int(e)] if *e < 0 => Err(Fault::Arithmetic("pow: negative exponent".to_string())),
        [Value::Int(b), Value::Int(e)] => match (u32::try_from(*e), *b) {
            (Ok(e), b) => b.checked_pow(e).map(Value::Int).ok_or_else(|| overflow("pow")),
            (Err(_), 0 | 1) => Ok(Value::Int(*b)),
            (Err(_), -1) => Ok(Value::Int(if e % 2 == 0 { 1 } else { -1 })),
            _ => Err(overflow("pow")),
        },
        _ => Err(bad("pow")),
    }),
    pure("sqrt", &["(Float) -> Float"], "square root; the argument must not be negative", |_, a| match a {
        [Value::Float(x)] if *x >= 0.0 => Ok(Value::Float(x.sqrt())),
        [Value::Float(_)] => Err(Fault::Arithmetic("sqrt of a negative number".to_string())),
        _ => Err(bad("sqrt")),
    }),
    pure("to_float", &["(Int) -> Float"], "convert an Int to a Float", |_, a| match a {
        [Value::Int(n)] => Ok(Value::Float(*n as f64)),
        _ => Err(bad("to_float")),
    }),
    pure("round", &["(Float) -> Int"], "the nearest Int; halves round away from zero", |_, a| match a {
        [Value::Float(x)] => float_to_int(x.round(), "round"),
        _ => Err(bad("round")),
    }),
    pure("floor", &["(Float) -> Int"], "the largest Int not above the argument", |_, a| match a {
        [Value::Float(x)] => float_to_int(x.floor(), "floor"),
        _ => Err(bad("floor")),
    }),
    pure("ceil", &["(Float) -> Int"], "the smallest Int not below the argument", |_, a| match a {
        [Value::Float(x)] => float_to_int(x.ceil(), "ceil"),
        _ => Err(bad("ceil")),
    }),
    pure("trunc", &["(Float) -> Int"], "drop the fractional part", |_, a| match a {
        [Value::Float(x)] => float_to_int(x.trunc(), "trunc"),
        _ => Err(bad("trunc")),
    }),
    // ---- text -----------------------------------------------------------
    pure("length", &["(List<A>) -> Int", "(Text) -> Int", "(Dict<K, V>) -> Int"], "number of elements, characters or entries", |it, a| match a {
        [Value::List(xs)] => Ok(count(xs.len())),
        [Value::Text(s)] => {
            it.charge(s.len() / 8)?;
            Ok(count(s.chars().count()))
        }
        [Value::Dict(d)] => Ok(count(d.len())),
        _ => Err(bad("length")),
    }),
    pure("is_empty", &["(List<A>) -> Bool", "(Text) -> Bool", "(Dict<K, V>) -> Bool"], "whether there are no elements, characters or entries", |_, a| match a {
        [Value::List(xs)] => Ok(Value::Bool(xs.is_empty())),
        [Value::Text(s)] => Ok(Value::Bool(s.is_empty())),
        [Value::Dict(d)] => Ok(Value::Bool(d.is_empty())),
        _ => Err(bad("is_empty")),
    }),
    pure("upper", &["(Text) -> Text"], "upper-case", |it, a| match a {
        [Value::Text(s)] => {
            it.charge(s.len())?;
            Ok(text(s.to_uppercase()))
        }
        _ => Err(bad("upper")),
    }),
    pure("lower", &["(Text) -> Text"], "lower-case", |it, a| match a {
        [Value::Text(s)] => {
            it.charge(s.len())?;
            Ok(text(s.to_lowercase()))
        }
        _ => Err(bad("lower")),
    }),
    pure("trim", &["(Text) -> Text"], "remove leading and trailing whitespace", |_, a| match a {
        [Value::Text(s)] => Ok(Value::text(s.trim())),
        _ => Err(bad("trim")),
    }),
    pure("split", &["(Text, Text) -> List<Text>"], "split(text, separator); an empty separator splits into characters", |it, a| match a {
        [Value::Text(s), Value::Text(sep)] => {
            it.charge(s.len())?;
            Ok(Value::list(if sep.is_empty() { s.chars().map(|c| text(c.to_string())).collect() } else { s.split(&**sep).map(Value::text).collect() }))
        }
        _ => Err(bad("split")),
    }),
    pure("join", &["(List<Text>, Text) -> Text"], "join(texts, separator)", |it, a| match a {
        [Value::List(xs), Value::Text(sep)] => {
            let mut out = String::new();
            for (i, x) in xs.iter().enumerate() {
                let Value::Text(s) = x else { return Err(bad("join")) };
                it.charge(s.len() + sep.len())?;
                if i > 0 {
                    out.push_str(sep);
                }
                out.push_str(s);
            }
            Ok(text(out))
        }
        _ => Err(bad("join")),
    }),
    pure("contains", &["(List<A>, A) -> Bool", "(Text, Text) -> Bool"], "whether a list has an element, or a text has a substring", |it, a| match a {
        [list @ Value::List(xs), x] => {
            it.weigh(list)?;
            Ok(Value::Bool(xs.contains(x)))
        }
        [Value::Text(s), Value::Text(sub)] => {
            it.charge(s.len())?;
            Ok(Value::Bool(s.contains(&**sub)))
        }
        _ => Err(bad("contains")),
    }),
    pure("starts_with", &["(Text, Text) -> Bool"], "starts_with(text, prefix)", |_, a| match a {
        [Value::Text(s), Value::Text(p)] => Ok(Value::Bool(s.starts_with(&**p))),
        _ => Err(bad("starts_with")),
    }),
    pure("ends_with", &["(Text, Text) -> Bool"], "ends_with(text, suffix)", |_, a| match a {
        [Value::Text(s), Value::Text(p)] => Ok(Value::Bool(s.ends_with(&**p))),
        _ => Err(bad("ends_with")),
    }),
    pure("replace", &["(Text, Text, Text) -> Text"], "replace(text, from, to): replace every occurrence of from", |it, a| match a {
        [s @ Value::Text(_), Value::Text(from), _] if from.is_empty() => Ok(s.clone()),
        [Value::Text(s), Value::Text(from), Value::Text(to)] => {
            it.charge(s.len() + s.matches(&**from).count() * to.len())?;
            Ok(text(s.replace(&**from, to)))
        }
        _ => Err(bad("replace")),
    }),
    pure("chars", &["(Text) -> List<Text>"], "the characters of a text", |it, a| match a {
        [Value::Text(s)] => {
            it.charge(s.len())?;
            Ok(Value::list(s.chars().map(|c| text(c.to_string())).collect()))
        }
        _ => Err(bad("chars")),
    }),
    pure("slice", &["(List<A>, Int, Int) -> List<A>", "(Text, Int, Int) -> Text"], "slice(xs, start, end): items from index start up to, not including, end; bounds are clamped", |it, a| match a {
        [Value::List(xs), Value::Int(s), Value::Int(e)] => {
            let (lo, hi) = bounds(xs.len(), *s, *e);
            it.charge(hi - lo)?;
            Ok(Value::list(xs[lo..hi].to_vec()))
        }
        [Value::Text(t), Value::Int(s), Value::Int(e)] => {
            it.charge(t.len())?;
            let (lo, hi) = bounds(t.chars().count(), *s, *e);
            Ok(char_range(t, lo, hi))
        }
        _ => Err(bad("slice")),
    }),
    pure("take", &["(List<A>, Int) -> List<A>", "(Text, Int) -> Text"], "the first n items", |it, a| match a {
        [Value::List(xs), Value::Int(n)] => {
            let (_, hi) = bounds(xs.len(), 0, *n);
            it.charge(hi)?;
            Ok(Value::list(xs[..hi].to_vec()))
        }
        [Value::Text(t), Value::Int(n)] => {
            it.charge(t.len())?;
            let (_, hi) = bounds(t.chars().count(), 0, *n);
            Ok(char_range(t, 0, hi))
        }
        _ => Err(bad("take")),
    }),
    pure("drop", &["(List<A>, Int) -> List<A>", "(Text, Int) -> Text"], "everything after the first n items", |it, a| match a {
        [Value::List(xs), Value::Int(n)] => {
            let (lo, _) = bounds(xs.len(), *n, 0);
            it.charge(xs.len() - lo)?;
            Ok(Value::list(xs[lo..].to_vec()))
        }
        [Value::Text(t), Value::Int(n)] => {
            it.charge(t.len())?;
            let len = t.chars().count();
            let (lo, _) = bounds(len, *n, 0);
            Ok(char_range(t, lo, len))
        }
        _ => Err(bad("drop")),
    }),
    pure("index_of", &["(List<A>, A) -> Option<Int>", "(Text, Text) -> Option<Int>"], "position of the first occurrence, if any", |it, a| match a {
        [list @ Value::List(xs), x] => {
            it.weigh(list)?;
            Ok(Value::option(xs.iter().position(|y| y == x).map(count)))
        }
        [Value::Text(s), Value::Text(sub)] => {
            it.charge(s.len())?;
            Ok(Value::option(s.find(&**sub).map(|byte| count(s[..byte].chars().count()))))
        }
        _ => Err(bad("index_of")),
    }),
    pure("repeat", &["(Text, Int) -> Text"], "repeat(text, n): the text n times", |it, a| match a {
        [Value::Text(s), Value::Int(n)] => {
            let n = usize::try_from(*n).unwrap_or(0);
            it.charge(s.len().saturating_mul(n))?;
            Ok(text(s.repeat(n)))
        }
        _ => Err(bad("repeat")),
    }),
    pure("to_text", &["(A) -> Text"], "render any value as text", |it, a| match a {
        [v] => {
            it.weigh(v)?;
            let s = v.to_text();
            it.charge(s.len())?;
            Ok(text(s))
        }
        _ => Err(bad("to_text")),
    }),
    pure("parse_int", &["(Text) -> Option<Int>"], "read a whole number such as \"-42\"; None if the text is not one", |_, a| match a {
        [Value::Text(s)] => Ok(Value::option(parse_int(s).map(Value::Int))),
        _ => Err(bad("parse_int")),
    }),
    pure("parse_float", &["(Text) -> Option<Float>"], "read a number such as \"3.14\"; None if the text is not one", |_, a| match a {
        [Value::Text(s)] => Ok(Value::option(parse_float(s).map(Value::Float))),
        _ => Err(bad("parse_float")),
    }),
    pure("pad_left", &["(Text, Int, Text) -> Text"], "pad_left(text, width, fill): prepend fill until the text has width characters", |it, a| match a {
        [Value::Text(s), Value::Int(w), Value::Text(fill)] => pad(it, s, *w, fill, true),
        _ => Err(bad("pad_left")),
    }),
    pure("pad_right", &["(Text, Int, Text) -> Text"], "pad_right(text, width, fill): append fill until the text has width characters", |it, a| match a {
        [Value::Text(s), Value::Int(w), Value::Text(fill)] => pad(it, s, *w, fill, false),
        _ => Err(bad("pad_right")),
    }),
    pure("words", &["(Text) -> List<Text>"], "split on runs of whitespace", |it, a| match a {
        [Value::Text(s)] => {
            it.charge(s.len())?;
            Ok(Value::list(s.split_whitespace().map(Value::text).collect()))
        }
        _ => Err(bad("words")),
    }),
    pure("lines", &["(Text) -> List<Text>"], "split into lines", |it, a| match a {
        [Value::Text(s)] => {
            it.charge(s.len())?;
            Ok(Value::list(s.lines().map(Value::text).collect()))
        }
        _ => Err(bad("lines")),
    }),
    pure("is_digit", &["(Text) -> Bool"], "non-empty and every character is 0-9", |_, a| match a {
        [Value::Text(s)] => Ok(Value::Bool(!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))),
        _ => Err(bad("is_digit")),
    }),
    pure("is_alpha", &["(Text) -> Bool"], "non-empty and every character is a letter", |_, a| match a {
        [Value::Text(s)] => Ok(Value::Bool(!s.is_empty() && s.chars().all(char::is_alphabetic))),
        _ => Err(bad("is_alpha")),
    }),
    pure("is_space", &["(Text) -> Bool"], "non-empty and every character is whitespace", |_, a| match a {
        [Value::Text(s)] => Ok(Value::Bool(!s.is_empty() && s.chars().all(char::is_whitespace))),
        _ => Err(bad("is_space")),
    }),
    pure("char_code", &["(Text) -> Int"], "code point of the first character; the text must not be empty", |_, a| match a {
        [Value::Text(s)] => s.chars().next().map(|c| Value::Int(c as i64)).ok_or_else(|| Fault::Other("char_code of an empty text".to_string())),
        _ => Err(bad("char_code")),
    }),
    pure("from_char_code", &["(Int) -> Text"], "the character with the given code point", |_, a| match a {
        [Value::Int(n)] => u32::try_from(*n).ok().and_then(char::from_u32).map(|c| text(c.to_string())).ok_or_else(|| Fault::Other(format!("{} is not a character code", n))),
        _ => Err(bad("from_char_code")),
    }),
    // ---- lists ----------------------------------------------------------
    pure("map", &["(List<A>, (A) -> B) -> List<B>", "(Option<A>, (A) -> B) -> Option<B>"], "apply a function to every element (or to the value inside Some)", |it, a| match a {
        [Value::List(xs), f] => {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                out.push(call1(it, f, x)?);
            }
            Ok(Value::list(out))
        }
        [opt @ Value::Data(_), f] => match opt.as_some() {
            Some(x) => Ok(Value::some(call1(it, f, x)?)),
            None => Ok(Value::none()),
        },
        _ => Err(bad("map")),
    }),
    pure("filter", &["(List<A>, (A) -> Bool) -> List<A>"], "keep the elements for which the function is true", |it, a| match a {
        [Value::List(xs), f] => {
            let mut out = Vec::new();
            for x in xs.iter() {
                if truth(call1(it, f, x)?)? {
                    out.push(x.clone());
                }
            }
            Ok(Value::list(out))
        }
        _ => Err(bad("filter")),
    }),
    pure("fold", &["(List<A>, B, (B, A) -> B) -> B"], "fold(xs, start, (acc, x) => next): combine the elements from left to right", |it, a| match a {
        [Value::List(xs), start, f] => {
            let mut acc = start.clone();
            for x in xs.iter() {
                acc = it.call_value(f, vec![acc, x.clone()])?;
            }
            Ok(acc)
        }
        _ => Err(bad("fold")),
    }),
    pure("sum", &["(List<Int>) -> Int"], "sum of a list of Int; 0 if empty", |it, a| match a {
        [Value::List(xs)] => {
            it.charge(xs.len())?;
            let mut total = 0i64;
            for x in xs.iter() {
                let Value::Int(n) = x else { return Err(bad("sum")) };
                total = total.checked_add(*n).ok_or_else(|| overflow("sum"))?;
            }
            Ok(Value::Int(total))
        }
        _ => Err(bad("sum")),
    }),
    pure("fsum", &["(List<Float>) -> Float"], "sum of a list of Float; 0.0 if empty", |it, a| match a {
        [Value::List(xs)] => {
            it.charge(xs.len())?;
            let mut total = 0f64;
            for x in xs.iter() {
                let Value::Float(n) = x else { return Err(bad("fsum")) };
                total += n;
            }
            if total.is_finite() {
                Ok(Value::Float(total))
            } else {
                Err(Fault::Arithmetic("float overflow in `fsum`".to_string()))
            }
        }
        _ => Err(bad("fsum")),
    }),
    pure("product", &["(List<Int>) -> Int"], "product of a list of Int; 1 if empty", |it, a| match a {
        [Value::List(xs)] => {
            it.charge(xs.len())?;
            let mut total = 1i64;
            for x in xs.iter() {
                let Value::Int(n) = x else { return Err(bad("product")) };
                total = total.checked_mul(*n).ok_or_else(|| overflow("product"))?;
            }
            Ok(Value::Int(total))
        }
        _ => Err(bad("product")),
    }),
    pure("reverse", &["(List<A>) -> List<A>", "(Text) -> Text"], "reverse a list or a text", |it, a| match a {
        [Value::List(xs)] => {
            it.charge(xs.len())?;
            Ok(Value::list(xs.iter().rev().cloned().collect()))
        }
        [Value::Text(s)] => {
            it.charge(s.len())?;
            Ok(text(s.chars().rev().collect()))
        }
        _ => Err(bad("reverse")),
    }),
    pure("sort", &["(List<A>) -> List<A>"], "sort ascending", |it, a| match a {
        [list @ Value::List(xs)] => {
            it.charge(xs.len() * 4)?;
            it.weigh(list)?;
            let mut items = (**xs).clone();
            items.sort();
            Ok(Value::list(items))
        }
        _ => Err(bad("sort")),
    }),
    pure("sort_by", &["(List<A>, (A) -> B) -> List<A>"], "sort ascending by a key; ties keep their order", |it, a| match a {
        [Value::List(xs), f] => {
            it.charge(xs.len() * 4)?;
            let mut keyed = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                let key = call1(it, f, x)?;
                it.weigh(&key)?;
                keyed.push((key, x.clone()));
            }
            keyed.sort_by(|a, b| a.0.cmp(&b.0));
            Ok(Value::list(keyed.into_iter().map(|(_, x)| x).collect()))
        }
        _ => Err(bad("sort_by")),
    }),
    pure("first", &["(List<A>) -> Option<A>"], "the first element, if any", |_, a| match a {
        [Value::List(xs)] => Ok(Value::option(xs.first().cloned())),
        _ => Err(bad("first")),
    }),
    pure("last", &["(List<A>) -> Option<A>"], "the last element, if any", |_, a| match a {
        [Value::List(xs)] => Ok(Value::option(xs.last().cloned())),
        _ => Err(bad("last")),
    }),
    pure("get", &["(List<A>, Int) -> Option<A>", "(Dict<K, V>, K) -> Option<V>"], "the element at an index, or the value for a key, if present", |it, a| match a {
        [Value::List(xs), Value::Int(i)] => Ok(Value::option(usize::try_from(*i).ok().and_then(|i| xs.get(i)).cloned())),
        [Value::Dict(d), k] => it.weigh(k).map(|_| Value::option(d.get(k).cloned())),
        _ => Err(bad("get")),
    }),
    pure("at", &["(List<A>, Int) -> A"], "the element at an index, which must be in range; same as xs[i]", |_, a| match a {
        [Value::List(xs), Value::Int(i)] => usize::try_from(*i).ok().and_then(|i| xs.get(i)).cloned().ok_or(Fault::Index { index: *i, len: xs.len() }),
        _ => Err(bad("at")),
    }),
    pure("concat", &["(List<A>, List<A>) -> List<A>", "(Text, Text) -> Text"], "join two lists or two texts; same as +", |it, a| match a {
        [x, y] => it.binary(crate::ast::BinOp::Add, x.clone(), y.clone()),
        _ => Err(bad("concat")),
    }),
    pure("flatten", &["(List<List<A>>) -> List<A>"], "concatenate a list of lists", |it, a| match a {
        [Value::List(xss)] => {
            let mut out = Vec::new();
            for xs in xss.iter() {
                let Value::List(xs) = xs else { return Err(bad("flatten")) };
                it.charge(xs.len() + 1)?;
                out.extend(xs.iter().cloned());
            }
            Ok(Value::list(out))
        }
        _ => Err(bad("flatten")),
    }),
    pure("flat_map", &["(List<A>, (A) -> List<B>) -> List<B>"], "map, then flatten", |it, a| match a {
        [Value::List(xs), f] => {
            let mut out = Vec::new();
            for x in xs.iter() {
                let Value::List(ys) = call1(it, f, x)? else { return Err(bad("flat_map")) };
                it.charge(ys.len() + 1)?;
                out.extend(ys.iter().cloned());
            }
            Ok(Value::list(out))
        }
        _ => Err(bad("flat_map")),
    }),
    pure("range", &["(Int, Int) -> List<Int>"], "range(a, b): the integers from a up to, not including, b", |it, a| match a {
        [Value::Int(lo), Value::Int(hi)] => {
            let len = (*hi as i128 - *lo as i128).max(0);
            it.charge(usize::try_from(len).unwrap_or(usize::MAX))?;
            Ok(Value::list((*lo..*hi).map(Value::Int).collect()))
        }
        _ => Err(bad("range")),
    }),
    pure("zip", &["(List<A>, List<B>) -> List<Pair<A, B>>"], "pair up elements; stops at the shorter list", |it, a| match a {
        [Value::List(xs), Value::List(ys)] => {
            it.charge(xs.len().min(ys.len()))?;
            Ok(Value::list(xs.iter().zip(ys.iter()).map(|(x, y)| Value::pair(x.clone(), y.clone())).collect()))
        }
        _ => Err(bad("zip")),
    }),
    pure("enumerate", &["(List<A>) -> List<Pair<Int, A>>"], "pair each element with its index, counting from 0", |it, a| match a {
        [Value::List(xs)] => {
            it.charge(xs.len())?;
            Ok(Value::list(xs.iter().enumerate().map(|(i, x)| Value::pair(count(i), x.clone())).collect()))
        }
        _ => Err(bad("enumerate")),
    }),
    pure("any", &["(List<A>, (A) -> Bool) -> Bool"], "whether the function is true for some element", |it, a| match a {
        [Value::List(xs), f] => {
            for x in xs.iter() {
                if truth(call1(it, f, x)?)? {
                    return Ok(Value::Bool(true));
                }
            }
            Ok(Value::Bool(false))
        }
        _ => Err(bad("any")),
    }),
    pure("all", &["(List<A>, (A) -> Bool) -> Bool"], "whether the function is true for every element", |it, a| match a {
        [Value::List(xs), f] => {
            for x in xs.iter() {
                if !truth(call1(it, f, x)?)? {
                    return Ok(Value::Bool(false));
                }
            }
            Ok(Value::Bool(true))
        }
        _ => Err(bad("all")),
    }),
    pure("count", &["(List<A>, (A) -> Bool) -> Int"], "number of elements for which the function is true", |it, a| match a {
        [Value::List(xs), f] => {
            let mut n = 0;
            for x in xs.iter() {
                if truth(call1(it, f, x)?)? {
                    n += 1;
                }
            }
            Ok(count(n))
        }
        _ => Err(bad("count")),
    }),
    pure("find", &["(List<A>, (A) -> Bool) -> Option<A>"], "the first element for which the function is true", |it, a| match a {
        [Value::List(xs), f] => {
            for x in xs.iter() {
                if truth(call1(it, f, x)?)? {
                    return Ok(Value::some(x.clone()));
                }
            }
            Ok(Value::none())
        }
        _ => Err(bad("find")),
    }),
    pure("unique", &["(List<A>) -> List<A>"], "drop repeated elements, keeping first occurrences", |it, a| match a {
        [list @ Value::List(xs)] => {
            it.charge(xs.len() * 4)?;
            it.weigh(list)?;
            let mut seen = BTreeSet::new();
            Ok(Value::list(xs.iter().filter(|x| seen.insert((*x).clone())).cloned().collect()))
        }
        _ => Err(bad("unique")),
    }),
    pure("append", &["(List<A>, A) -> List<A>"], "add an element at the end", |it, a| match a {
        [Value::List(xs), x] => {
            it.charge(xs.len())?;
            let mut items = Vec::with_capacity(xs.len() + 1);
            items.extend(xs.iter().cloned());
            items.push(x.clone());
            Ok(Value::list(items))
        }
        _ => Err(bad("append")),
    }),
    pure("prepend", &["(List<A>, A) -> List<A>"], "add an element at the front", |it, a| match a {
        [Value::List(xs), x] => {
            it.charge(xs.len())?;
            let mut items = Vec::with_capacity(xs.len() + 1);
            items.push(x.clone());
            items.extend(xs.iter().cloned());
            Ok(Value::list(items))
        }
        _ => Err(bad("prepend")),
    }),
    pure("maximum", &["(List<A>) -> Option<A>"], "the largest element, if any", |it, a| match a {
        [list @ Value::List(xs)] => {
            it.weigh(list)?;
            Ok(Value::option(xs.iter().max().cloned()))
        }
        _ => Err(bad("maximum")),
    }),
    pure("minimum", &["(List<A>) -> Option<A>"], "the smallest element, if any", |it, a| match a {
        [list @ Value::List(xs)] => {
            it.weigh(list)?;
            Ok(Value::option(xs.iter().min().cloned()))
        }
        _ => Err(bad("minimum")),
    }),
    pure("group_by", &["(List<A>, (A) -> K) -> Dict<K, List<A>>"], "group elements by a key", |it, a| match a {
        [Value::List(xs), f] => {
            it.charge(xs.len() * 4)?;
            let mut groups: BTreeMap<Value, Vec<Value>> = BTreeMap::new();
            for x in xs.iter() {
                let key = call1(it, f, x)?;
                it.weigh(&key)?;
                groups.entry(key).or_default().push(x.clone());
            }
            Ok(Value::Dict(Rc::new(groups.into_iter().map(|(k, v)| (k, Value::list(v))).collect())))
        }
        _ => Err(bad("group_by")),
    }),
    // ---- options and results --------------------------------------------
    pure("unwrap_or", &["(Option<A>, A) -> A", "(Result<A, E>, A) -> A"], "the value inside Some or Ok, or else the given default", |_, a| match a {
        [Value::Data(d), default] => Ok(match (d.ctor.name.as_str(), d.fields.first()) {
            ("Some" | "Ok", Some(v)) => v.clone(),
            _ => default.clone(),
        }),
        _ => Err(bad("unwrap_or")),
    }),
    pure("is_some", &["(Option<A>) -> Bool"], "whether an Option holds a value", |_, a| match a {
        [Value::Data(d)] => Ok(Value::Bool(d.ctor.name == "Some")),
        _ => Err(bad("is_some")),
    }),
    pure("is_none", &["(Option<A>) -> Bool"], "whether an Option is None", |_, a| match a {
        [Value::Data(d)] => Ok(Value::Bool(d.ctor.name == "None")),
        _ => Err(bad("is_none")),
    }),
    pure("is_ok", &["(Result<A, E>) -> Bool"], "whether a Result is Ok", |_, a| match a {
        [Value::Data(d)] => Ok(Value::Bool(d.ctor.name == "Ok")),
        _ => Err(bad("is_ok")),
    }),
    pure("is_err", &["(Result<A, E>) -> Bool"], "whether a Result is Err", |_, a| match a {
        [Value::Data(d)] => Ok(Value::Bool(d.ctor.name == "Err")),
        _ => Err(bad("is_err")),
    }),
    // ---- dictionaries ---------------------------------------------------
    pure("dict", &["() -> Dict<K, V>"], "an empty dictionary", |_, a| match a {
        [] => Ok(Value::Dict(Rc::new(BTreeMap::new()))),
        _ => Err(bad("dict")),
    }),
    pure("put", &["(Dict<K, V>, K, V) -> Dict<K, V>"], "put(d, key, value): a copy of the dictionary with the key set", |it, a| match a {
        [Value::Dict(d), k, v] => {
            it.charge(d.len() + 1)?;
            it.weigh(k)?;
            let mut map = (**d).clone();
            map.insert(k.clone(), v.clone());
            Ok(Value::Dict(Rc::new(map)))
        }
        _ => Err(bad("put")),
    }),
    pure("has", &["(Dict<K, V>, K) -> Bool"], "whether a key is present", |it, a| match a {
        [Value::Dict(d), k] => it.weigh(k).map(|_| Value::Bool(d.contains_key(k))),
        _ => Err(bad("has")),
    }),
    pure("remove", &["(Dict<K, V>, K) -> Dict<K, V>"], "a copy of the dictionary without the key", |it, a| match a {
        [Value::Dict(d), k] => {
            it.charge(d.len())?;
            it.weigh(k)?;
            let mut map = (**d).clone();
            map.remove(k);
            Ok(Value::Dict(Rc::new(map)))
        }
        _ => Err(bad("remove")),
    }),
    pure("keys", &["(Dict<K, V>) -> List<K>"], "the keys in ascending order", |it, a| match a {
        [Value::Dict(d)] => {
            it.charge(d.len())?;
            Ok(Value::list(d.keys().cloned().collect()))
        }
        _ => Err(bad("keys")),
    }),
    pure("values", &["(Dict<K, V>) -> List<V>"], "the values in ascending order of their keys", |it, a| match a {
        [Value::Dict(d)] => {
            it.charge(d.len())?;
            Ok(Value::list(d.values().cloned().collect()))
        }
        _ => Err(bad("values")),
    }),
    pure("entries", &["(Dict<K, V>) -> List<Pair<K, V>>"], "the key/value pairs in ascending order of key", |it, a| match a {
        [Value::Dict(d)] => {
            it.charge(d.len())?;
            Ok(Value::list(d.iter().map(|(k, v)| Value::pair(k.clone(), v.clone())).collect()))
        }
        _ => Err(bad("entries")),
    }),
    pure("dict_from", &["(List<Pair<K, V>>) -> Dict<K, V>"], "build a dictionary from pairs; later pairs win", |it, a| match a {
        [list @ Value::List(pairs)] => {
            it.charge(pairs.len() * 4)?;
            it.weigh(list)?;
            let mut map = BTreeMap::new();
            for p in pairs.iter() {
                match p {
                    Value::Data(d) if d.fields.len() == 2 => map.insert(d.fields[0].clone(), d.fields[1].clone()),
                    _ => return Err(bad("dict_from")),
                };
            }
            Ok(Value::Dict(Rc::new(map)))
        }
        _ => Err(bad("dict_from")),
    }),
    // ---- effects --------------------------------------------------------
    effect("print", &["(A) -> Unit"], "io", "write a value and a line break to standard output", |it, a| match a {
        [v] => {
            let s = v.to_text();
            it.host("io")?.print(&s);
            Ok(Value::Unit)
        }
        _ => Err(bad("print")),
    }),
    effect("read_line", &["() -> Option<Text>"], "io", "read a line from standard input; None at the end of input", |it, a| match a {
        [] => Ok(Value::option(it.host("io")?.read_line().map(Value::text))),
        _ => Err(bad("read_line")),
    }),
    effect("args", &["() -> List<Text>"], "io", "the program's command-line arguments", |it, a| match a {
        [] => Ok(Value::list(it.host("io")?.args().into_iter().map(Value::text).collect())),
        _ => Err(bad("args")),
    }),
    effect("read_file", &["(Text) -> Result<Text, Text>"], "fs", "the contents of a file, or an error message", |it, a| match a {
        [Value::Text(path)] => Ok(match it.host("fs")?.read_file(path) {
            Ok(s) => Value::ok(text(s)),
            Err(e) => Value::err(text(e)),
        }),
        _ => Err(bad("read_file")),
    }),
    effect("write_file", &["(Text, Text) -> Result<Unit, Text>"], "fs", "write_file(path, contents)", |it, a| match a {
        [Value::Text(path), Value::Text(contents)] => Ok(match it.host("fs")?.write_file(path, contents) {
            Ok(()) => Value::ok(Value::Unit),
            Err(e) => Value::err(text(e)),
        }),
        _ => Err(bad("write_file")),
    }),
    effect("now", &["() -> Int"], "clock", "milliseconds since 1970-01-01 UTC", |it, a| match a {
        [] => Ok(Value::Int(it.host("clock")?.now())),
        _ => Err(bad("now")),
    }),
    effect("random_int", &["(Int, Int) -> Int"], "random", "random_int(lo, hi): a random Int from lo to hi inclusive", |it, a| match a {
        [Value::Int(lo), Value::Int(hi)] if lo <= hi => {
            let span = (*hi as i128 - *lo as i128 + 1) as u128;
            let pick = it.host("random")?.random() as u128 % span;
            Ok(Value::Int((*lo as i128 + pick as i128) as i64))
        }
        [Value::Int(_), Value::Int(_)] => Err(Fault::Other("random_int: lo is greater than hi".to_string())),
        _ => Err(bad("random_int")),
    }),
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::Program;

    fn call(name: &str, args: Vec<Value>) -> Result<Value, Fault> {
        let prog = Program::default();
        let mut it = Interp::new(&prog);
        it.set_fuel(100_000);
        it.call_fn(name, args)
    }

    fn lit(name: &str, args: Vec<Value>) -> String {
        call(name, args).map(|v| v.literal()).unwrap_or_else(|f| format!("fault: {}", f))
    }

    fn t(s: &str) -> Value {
        Value::text(s)
    }

    fn ints(xs: &[i64]) -> Value {
        Value::list(xs.iter().map(|n| Value::Int(*n)).collect())
    }

    #[test]
    fn every_signature_parses_and_names_are_unique() {
        let mut names = BTreeSet::new();
        for b in BUILTINS {
            assert!(names.insert(b.name), "duplicate built-in `{}`", b.name);
            assert_eq!(schemes(b.name).len(), b.sigs.len());
            assert!(!b.doc.is_empty());
            if let Some(e) = b.effect {
                assert!(EFFECTS.contains(&e));
            }
            let arities: BTreeSet<usize> = schemes(b.name).iter().map(|s| s.params.len()).collect();
            assert_eq!(arities.len(), 1, "overloads of `{}` must take the same number of arguments", b.name);
        }
    }

    #[test]
    fn numbers() {
        assert_eq!(lit("abs", vec![Value::Int(-3)]), "3");
        assert_eq!(lit("abs", vec![Value::Int(i64::MIN)]), "fault: integer overflow in `abs`");
        assert_eq!(lit("min", vec![t("b"), t("a")]), "\"a\"");
        assert_eq!(lit("max", vec![Value::Float(1.5), Value::Float(-2.0)]), "1.5");
        assert_eq!(lit("clamp", vec![Value::Int(12), Value::Int(0), Value::Int(10)]), "10");
        assert_eq!(lit("pow", vec![Value::Int(2), Value::Int(10)]), "1024");
        assert_eq!(lit("pow", vec![Value::Int(2), Value::Int(64)]), "fault: integer overflow in `pow`");
        assert_eq!(lit("pow", vec![Value::Int(2), Value::Int(-1)]), "fault: pow: negative exponent");
        assert_eq!(lit("round", vec![Value::Float(2.5)]), "3");
        assert_eq!(lit("round", vec![Value::Float(-2.5)]), "-3");
        assert_eq!(lit("floor", vec![Value::Float(-0.5)]), "-1");
        assert_eq!(lit("trunc", vec![Value::Float(1e30)]), "fault: integer overflow in `trunc`");
        assert_eq!(lit("sqrt", vec![Value::Float(-1.0)]), "fault: sqrt of a negative number");
    }

    #[test]
    fn text_is_handled_by_character() {
        assert_eq!(lit("length", vec![t("héllo")]), "5");
        assert_eq!(lit("slice", vec![t("héllo"), Value::Int(1), Value::Int(3)]), "\"él\"");
        assert_eq!(lit("slice", vec![t("abc"), Value::Int(-5), Value::Int(99)]), "\"abc\"");
        assert_eq!(lit("slice", vec![t("abc"), Value::Int(2), Value::Int(1)]), "\"\"");
        assert_eq!(lit("take", vec![t("héllo"), Value::Int(2)]), "\"hé\"");
        assert_eq!(lit("drop", vec![t("héllo"), Value::Int(2)]), "\"llo\"");
        assert_eq!(lit("index_of", vec![t("héllo"), t("l")]), "Some(2)");
        assert_eq!(lit("reverse", vec![t("héllo")]), "\"olléh\"");
        assert_eq!(lit("split", vec![t("a,b,,c"), t(",")]), "[\"a\", \"b\", \"\", \"c\"]");
        assert_eq!(lit("split", vec![t("ab"), t("")]), "[\"a\", \"b\"]");
        assert_eq!(lit("words", vec![t("  two  words ")]), "[\"two\", \"words\"]");
        assert_eq!(lit("join", vec![Value::list(vec![t("a"), t("b")]), t("-")]), "\"a-b\"");
        assert_eq!(lit("replace", vec![t("a.b.c"), t("."), t("::")]), "\"a::b::c\"");
        assert_eq!(lit("replace", vec![t("abc"), t(""), t("x")]), "\"abc\"");
        assert_eq!(lit("pad_left", vec![t("7"), Value::Int(3), t("0")]), "\"007\"");
        assert_eq!(lit("pad_right", vec![t("ab"), Value::Int(5), t("xy")]), "\"abxyx\"");
        assert_eq!(lit("repeat", vec![t("ab"), Value::Int(3)]), "\"ababab\"");
        assert_eq!(lit("repeat", vec![t("ab"), Value::Int(-1)]), "\"\"");
        assert_eq!(lit("to_text", vec![ints(&[1, 2])]), "\"[1, 2]\"");
        assert_eq!(lit("to_text", vec![t("x")]), "\"x\"");
        assert_eq!(lit("char_code", vec![t("A")]), "65");
        assert_eq!(lit("from_char_code", vec![Value::Int(233)]), "\"é\"");
        assert_eq!(lit("is_digit", vec![t("2024")]), "true");
        assert_eq!(lit("is_digit", vec![t("")]), "false");
    }

    #[test]
    fn parsing_numbers_is_strict() {
        assert_eq!(lit("parse_int", vec![t("-42")]), "Some(-42)");
        for bad in ["", "-", "+5", " 5", "5 ", "1.0", "99999999999999999999"] {
            assert_eq!(lit("parse_int", vec![t(bad)]), "None", "{bad:?}");
        }
        assert_eq!(lit("parse_float", vec![t("3.5")]), "Some(3.5)");
        assert_eq!(lit("parse_float", vec![t("1e3")]), "Some(1000.0)");
        for bad in ["", "inf", "NaN", "abc", "1e999", "."] {
            assert_eq!(lit("parse_float", vec![t(bad)]), "None", "{bad:?}");
        }
    }

    #[test]
    fn lists() {
        assert_eq!(lit("sum", vec![ints(&[1, 2, 3])]), "6");
        assert_eq!(lit("sum", vec![ints(&[i64::MAX, 1])]), "fault: integer overflow in `sum`");
        assert_eq!(lit("fsum", vec![Value::list(vec![])]), "0.0");
        assert_eq!(lit("product", vec![ints(&[])]), "1");
        assert_eq!(lit("sort", vec![ints(&[3, 1, 2])]), "[1, 2, 3]");
        assert_eq!(lit("unique", vec![ints(&[3, 1, 3, 2, 1])]), "[3, 1, 2]");
        assert_eq!(lit("range", vec![Value::Int(2), Value::Int(5)]), "[2, 3, 4]");
        assert_eq!(lit("range", vec![Value::Int(5), Value::Int(2)]), "[]");
        assert_eq!(lit("range", vec![Value::Int(0), Value::Int(i64::MAX)]), "fault: evaluation did not finish within the step limit");
        assert_eq!(lit("get", vec![ints(&[7, 8]), Value::Int(1)]), "Some(8)");
        assert_eq!(lit("get", vec![ints(&[7, 8]), Value::Int(-1)]), "None");
        assert_eq!(lit("at", vec![ints(&[7, 8]), Value::Int(2)]), "fault: index 2 is out of range for a list of length 2");
        assert_eq!(lit("take", vec![ints(&[1, 2, 3]), Value::Int(-2)]), "[]");
        assert_eq!(lit("drop", vec![ints(&[1, 2, 3]), Value::Int(9)]), "[]");
        assert_eq!(lit("zip", vec![ints(&[1, 2]), Value::list(vec![t("a")])]), "[Pair(1, \"a\")]");
        assert_eq!(lit("enumerate", vec![Value::list(vec![t("a")])]), "[Pair(0, \"a\")]");
        assert_eq!(lit("maximum", vec![ints(&[1, 5, 2])]), "Some(5)");
        assert_eq!(lit("minimum", vec![ints(&[])]), "None");
        assert_eq!(lit("flatten", vec![Value::list(vec![ints(&[1]), ints(&[]), ints(&[2, 3])])]), "[1, 2, 3]");
        assert_eq!(lit("concat", vec![ints(&[1]), ints(&[2])]), "[1, 2]");
        assert_eq!(lit("index_of", vec![ints(&[4, 5]), Value::Int(5)]), "Some(1)");
    }

    #[test]
    fn dictionaries_and_options() {
        let d = call("dict", vec![]).unwrap();
        let d = call("put", vec![d, t("b"), Value::Int(2)]).unwrap();
        let d = call("put", vec![d, t("a"), Value::Int(1)]).unwrap();
        assert_eq!(lit("keys", vec![d.clone()]), "[\"a\", \"b\"]");
        assert_eq!(lit("get", vec![d.clone(), t("a")]), "Some(1)");
        assert_eq!(lit("has", vec![d.clone(), t("z")]), "false");
        assert_eq!(lit("entries", vec![call("remove", vec![d.clone(), t("a")]).unwrap()]), "[Pair(\"b\", 2)]");
        assert_eq!(call("dict_from", vec![call("entries", vec![d.clone()]).unwrap()]).unwrap(), d);
        assert_eq!(lit("unwrap_or", vec![Value::some(Value::Int(1)), Value::Int(9)]), "1");
        assert_eq!(lit("unwrap_or", vec![Value::none(), Value::Int(9)]), "9");
        assert_eq!(lit("unwrap_or", vec![Value::err(t("e")), Value::Int(9)]), "9");
        assert_eq!(lit("is_ok", vec![Value::ok(Value::Unit)]), "true");
    }

    #[test]
    fn effects_fault_without_a_host() {
        assert_eq!(lit("print", vec![t("hi")]), "fault: the `io` effect is not available here");
        assert_eq!(lit("now", vec![]), "fault: the `clock` effect is not available here");
    }
}
