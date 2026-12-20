//! The lock file: derived bodies, each pinned to the spec it was derived from.
//!
//! The lock is ordinary Writ. Anything in it could have been written by hand,
//! and nothing in it is trusted: every body is type-checked and verified
//! against the current spec on every build.

use crate::ast::Expr;
use crate::diag::Diag;
use crate::lexer::Tok;
use crate::parser::{normalize_body, Parser};
use crate::printer::{body_pretty, text_literal};

pub const VERSION: u64 = 1;

#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: String,
    /// What produced the body: `search/1`, `llm:<model>` or `kept`.
    pub engine: String,
    pub spec: String,
    pub ask: String,
    pub body: Expr,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Lock {
    pub entries: Vec<Entry>,
}

impl Lock {
    pub fn get(&self, name: &str) -> Option<&Entry> {
        self.entries.iter().find(|e| e.name == name)
    }

    pub fn parse(src: &str) -> Result<Lock, Diag> {
        let mut p = Parser::new(src)?;
        let word = |p: &mut Parser, expected: &str| -> Result<(), Diag> {
            match p.peek() {
                Tok::Ident(w) if w == expected => {
                    p.bump();
                    Ok(())
                }
                _ => Err(p.unexpected(&format!("expected `{}`", expected))),
            }
        };
        let text = |p: &mut Parser| -> Result<String, Diag> {
            match p.peek().clone() {
                Tok::Str(s) => {
                    p.bump();
                    Ok(s)
                }
                _ => Err(p.unexpected("expected a text literal")),
            }
        };
        word(&mut p, "writ_lock")?;
        match p.peek() {
            Tok::Int(VERSION) => {
                p.bump();
            }
            _ => return Err(p.unexpected(&format!("this compiler reads lock version {}", VERSION))),
        }
        let mut lock = Lock::default();
        while !p.at(&Tok::Eof) {
            word(&mut p, "derived")?;
            let (name, span) = p.ident("a function name")?;
            if lock.get(&name).is_some() {
                return Err(Diag::new(span, format!("`{}` appears twice in the lock file", name)));
            }
            word(&mut p, "by")?;
            let engine = text(&mut p)?;
            word(&mut p, "spec")?;
            let spec = text(&mut p)?;
            word(&mut p, "ask")?;
            let ask = text(&mut p)?;
            let body = normalize_body(p.block()?);
            lock.entries.push(Entry { name, engine, spec, ask, body });
        }
        Ok(lock)
    }

    pub fn render(&self, source_name: &str) -> String {
        let mut out = format!(
            "// Lock file for {}. Written by `writ build`; do not edit.\n// Each body below was derived by the compiler and is re-verified on every build.\nwrit_lock {}\n",
            source_name, VERSION
        );
        for e in &self.entries {
            out.push_str(&format!("\nderived {} by {} spec {} ask {}\n{{\n{}\n}}\n", e.name, text_literal(&e.engine), text_literal(&e.spec), text_literal(&e.ask), body_pretty(&e.body, 2)));
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_body;
    use crate::printer::expr_flat;

    fn entry(name: &str, engine: &str, body: &str) -> Entry {
        Entry { name: name.into(), engine: engine.into(), spec: "0123456789abcdef0123".into(), ask: "fedcba98765432100000".into(), body: parse_body(body).unwrap() }
    }

    #[test]
    fn round_trips() {
        let lock = Lock {
            entries: vec![
                entry("line", "search/1", "item.price * item.qty"),
                entry(
                    "receipt",
                    "llm:some-model",
                    "let lines = map(order.items, i => i.name + \": \" + to_text(i.qty))\nmatch order.coupon { Some(c) => join(lines, \"\\n\") + c, None => join(lines, \"\\n\") }",
                ),
            ],
        };
        let text = lock.render("shop.writ");
        assert!(text.contains("derived line by \"search/1\" spec \"0123456789abcdef0123\" ask \"fedcba98765432100000\"\n{\n  item.price * item.qty\n}\n"), "{text}");
        let back = Lock::parse(&text).unwrap_or_else(|d| panic!("{}", d.render(&text, "lock")));
        assert_eq!(back.entries.len(), 2);
        for (a, b) in lock.entries.iter().zip(&back.entries) {
            assert_eq!((&a.name, &a.engine, &a.spec, &a.ask), (&b.name, &b.engine, &b.spec, &b.ask));
            assert_eq!(expr_flat(&a.body), expr_flat(&b.body));
        }
        assert_eq!(back.render("shop.writ"), text);
    }

    #[test]
    fn rejects_malformed_locks() {
        assert!(Lock::parse("").unwrap_err().msg.contains("expected `writ_lock`"));
        assert!(Lock::parse("writ_lock 2").unwrap_err().msg.contains("reads lock version 1"));
        assert!(Lock::parse("writ_lock 1\nderived f by \"x\" spec \"a\" { 1 }").unwrap_err().msg.contains("expected `ask`"));
        let twice = "writ_lock 1\nderived f by \"x\" spec \"a\" ask \"b\" { 1 }\nderived f by \"x\" spec \"a\" ask \"b\" { 2 }";
        assert!(Lock::parse(twice).unwrap_err().msg.contains("appears twice"));
        assert_eq!(Lock::parse("writ_lock 1\n").unwrap(), Lock::default());
    }
}
