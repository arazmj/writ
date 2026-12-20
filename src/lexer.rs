//! Tokenizer.
//!
//! Newlines are not tokens. Each token records whether a line break precedes
//! it, which is all the parser needs to end statements without semicolons.

use crate::diag::{Diag, Span};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    /// Lower-case identifier: variables, functions, fields.
    Ident(String),
    /// Upper-case identifier: types and constructors.
    UIdent(String),
    Int(u64),
    Float(f64),
    Str(String),

    Fn,
    Type,
    Law,
    Let,
    If,
    Else,
    Match,
    For,
    In,
    With,
    True,
    False,
    Uses,
    Calls,
    Intent,
    Requires,
    Ensures,
    Example,

    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semi,
    Dot,
    Arrow,
    FatArrow,
    Assign,
    Pipe,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    Bang,
    Eof,
}

impl Tok {
    /// How the token reads in an error message.
    pub fn describe(&self) -> String {
        let fixed = match self {
            Tok::Ident(s) | Tok::UIdent(s) => return format!("`{}`", s),
            Tok::Int(n) => return format!("`{}`", n),
            Tok::Float(x) => return format!("`{:?}`", x),
            Tok::Str(_) => return "a text literal".to_string(),
            Tok::Eof => return "end of input".to_string(),
            Tok::Fn => "fn",
            Tok::Type => "type",
            Tok::Law => "law",
            Tok::Let => "let",
            Tok::If => "if",
            Tok::Else => "else",
            Tok::Match => "match",
            Tok::For => "for",
            Tok::In => "in",
            Tok::With => "with",
            Tok::True => "true",
            Tok::False => "false",
            Tok::Uses => "uses",
            Tok::Calls => "calls",
            Tok::Intent => "intent",
            Tok::Requires => "requires",
            Tok::Ensures => "ensures",
            Tok::Example => "example",
            Tok::LParen => "(",
            Tok::RParen => ")",
            Tok::LBrace => "{",
            Tok::RBrace => "}",
            Tok::LBracket => "[",
            Tok::RBracket => "]",
            Tok::Comma => ",",
            Tok::Colon => ":",
            Tok::Semi => ";",
            Tok::Dot => ".",
            Tok::Arrow => "->",
            Tok::FatArrow => "=>",
            Tok::Assign => "=",
            Tok::Pipe => "|",
            Tok::Plus => "+",
            Tok::Minus => "-",
            Tok::Star => "*",
            Tok::Slash => "/",
            Tok::Percent => "%",
            Tok::EqEq => "==",
            Tok::NotEq => "!=",
            Tok::Lt => "<",
            Tok::Le => "<=",
            Tok::Gt => ">",
            Tok::Ge => ">=",
            Tok::AndAnd => "&&",
            Tok::OrOr => "||",
            Tok::Bang => "!",
        };
        format!("`{}`", fixed)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// True when at least one line break separates this token from the previous one.
    pub nl_before: bool,
}

fn keyword(word: &str) -> Option<Tok> {
    Some(match word {
        "fn" => Tok::Fn,
        "type" => Tok::Type,
        "law" => Tok::Law,
        "let" => Tok::Let,
        "if" => Tok::If,
        "else" => Tok::Else,
        "match" => Tok::Match,
        "for" => Tok::For,
        "in" => Tok::In,
        "with" => Tok::With,
        "true" => Tok::True,
        "false" => Tok::False,
        "uses" => Tok::Uses,
        "calls" => Tok::Calls,
        "intent" => Tok::Intent,
        "requires" => Tok::Requires,
        "ensures" => Tok::Ensures,
        "example" => Tok::Example,
        _ => return None,
    })
}

/// Words from other languages that have no meaning in Writ. Rejecting them
/// early yields far better messages than a generic parse error would.
fn foreign_word(word: &str) -> Option<&'static str> {
    Some(match word {
        "return" => "Writ has no `return`: a block evaluates to its last expression",
        "mut" => "Writ has no mutable variables: bind a new name with `let`, or use `fold`",
        "while" | "loop" => "Writ has no loops in expressions: use `map`, `filter`, `fold`, or recursion",
        "break" | "continue" => "Writ has no loops to break out of: use `map`, `filter`, `fold`, or recursion",
        "var" | "const" => "bind names with `let`",
        _ => return None,
    })
}

pub fn lex(src: &str) -> Result<Vec<Token>, Diag> {
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    let mut nl = true;
    while i < bytes.len() {
        let c = bytes[i];
        let start = i;
        let tok = match c {
            b'\n' => {
                nl = true;
                i += 1;
                continue;
            }
            b' ' | b'\t' | b'\r' => {
                i += 1;
                continue;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'0'..=b'9' => lex_number(src, &mut i)?,
            b'"' => lex_string(src, &mut i)?,
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let word = &src[start..i];
                if let Some(help) = foreign_word(word) {
                    return Err(Diag::new(Span::new(start, i), format!("`{}` is not part of Writ", word)).note(help));
                }
                match keyword(word) {
                    Some(k) => k,
                    None if c.is_ascii_uppercase() => Tok::UIdent(word.to_string()),
                    None => Tok::Ident(word.to_string()),
                }
            }
            _ => {
                let two = bytes.get(i + 1).copied();
                let (tok, len) = match (c, two) {
                    (b'-', Some(b'>')) => (Tok::Arrow, 2),
                    (b'=', Some(b'>')) => (Tok::FatArrow, 2),
                    (b'=', Some(b'=')) => (Tok::EqEq, 2),
                    (b'!', Some(b'=')) => (Tok::NotEq, 2),
                    (b'<', Some(b'=')) => (Tok::Le, 2),
                    (b'>', Some(b'=')) => (Tok::Ge, 2),
                    (b'&', Some(b'&')) => (Tok::AndAnd, 2),
                    (b'|', Some(b'|')) => (Tok::OrOr, 2),
                    (b'(', _) => (Tok::LParen, 1),
                    (b')', _) => (Tok::RParen, 1),
                    (b'{', _) => (Tok::LBrace, 1),
                    (b'}', _) => (Tok::RBrace, 1),
                    (b'[', _) => (Tok::LBracket, 1),
                    (b']', _) => (Tok::RBracket, 1),
                    (b',', _) => (Tok::Comma, 1),
                    (b':', _) => (Tok::Colon, 1),
                    (b';', _) => (Tok::Semi, 1),
                    (b'.', _) => (Tok::Dot, 1),
                    (b'=', _) => (Tok::Assign, 1),
                    (b'|', _) => (Tok::Pipe, 1),
                    (b'+', _) => (Tok::Plus, 1),
                    (b'-', _) => (Tok::Minus, 1),
                    (b'*', _) => (Tok::Star, 1),
                    (b'/', _) => (Tok::Slash, 1),
                    (b'%', _) => (Tok::Percent, 1),
                    (b'<', _) => (Tok::Lt, 1),
                    (b'>', _) => (Tok::Gt, 1),
                    (b'!', _) => (Tok::Bang, 1),
                    _ => {
                        let ch = src[i..].chars().next().unwrap();
                        let d = Diag::new(Span::new(i, i + ch.len_utf8()), format!("unexpected character `{}`", ch));
                        return Err(match ch {
                            '\'' => d.note("text literals use double quotes: \"like this\""),
                            '&' => d.note("logical and is written `&&`"),
                            '?' => d.note("Writ has no `?` operator: use `if … { … } else { … }` or `match`"),
                            _ => d,
                        });
                    }
                };
                i += len;
                tok
            }
        };
        toks.push(Token { tok, span: Span::new(start, i), nl_before: nl });
        nl = false;
    }
    toks.push(Token { tok: Tok::Eof, span: Span::new(src.len(), src.len()), nl_before: true });
    Ok(toks)
}

fn lex_number(src: &str, i: &mut usize) -> Result<Tok, Diag> {
    let bytes = src.as_bytes();
    let start = *i;
    let digits = |i: &mut usize| {
        while *i < bytes.len() && (bytes[*i].is_ascii_digit() || bytes[*i] == b'_') {
            *i += 1;
        }
    };
    digits(i);
    let mut is_float = false;
    if bytes.get(*i) == Some(&b'.') && bytes.get(*i + 1).is_some_and(|b| b.is_ascii_digit()) {
        is_float = true;
        *i += 1;
        digits(i);
    }
    if matches!(bytes.get(*i), Some(b'e') | Some(b'E')) {
        let mut j = *i + 1;
        if matches!(bytes.get(j), Some(b'+') | Some(b'-')) {
            j += 1;
        }
        if bytes.get(j).is_some_and(|b| b.is_ascii_digit()) {
            is_float = true;
            *i = j;
            digits(i);
        }
    }
    let text: String = src[start..*i].chars().filter(|c| *c != '_').collect();
    let span = Span::new(start, *i);
    if is_float {
        match text.parse::<f64>() {
            Ok(x) if x.is_finite() => Ok(Tok::Float(x)),
            _ => Err(Diag::new(span, "float literal is out of range")),
        }
    } else {
        // One more than the largest Int is allowed here: after a minus sign it is the smallest.
        match text.parse::<u64>() {
            Ok(n) if n <= 1 << 63 => Ok(Tok::Int(n)),
            _ => Err(Diag::new(span, "integer literal is too large for Int (64-bit)")),
        }
    }
}

fn lex_string(src: &str, i: &mut usize) -> Result<Tok, Diag> {
    let start = *i;
    let mut out = String::new();
    let mut chars = src[start + 1..].char_indices();
    while let Some((off, ch)) = chars.next() {
        let at = start + 1 + off;
        match ch {
            '"' => {
                *i = at + 1;
                return Ok(Tok::Str(out));
            }
            '\n' => break,
            '\\' => {
                let Some((_, esc)) = chars.next() else { break };
                match esc {
                    'n' => out.push('\n'),
                    't' => out.push('\t'),
                    'r' => out.push('\r'),
                    '0' => out.push('\0'),
                    '\\' => out.push('\\'),
                    '"' => out.push('"'),
                    'u' => {
                        let bad = || Diag::new(Span::new(at, at + 2), "invalid unicode escape").note("write `\\u{1F600}`");
                        if chars.next().map(|(_, c)| c) != Some('{') {
                            return Err(bad());
                        }
                        let mut hex = String::new();
                        loop {
                            match chars.next() {
                                Some((_, '}')) => break,
                                Some((_, h)) if h.is_ascii_hexdigit() && hex.len() < 6 => hex.push(h),
                                _ => return Err(bad()),
                            }
                        }
                        let ch = u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32).ok_or_else(bad)?;
                        out.push(ch);
                    }
                    other => {
                        return Err(Diag::new(Span::new(at, at + 1 + other.len_utf8()), format!("unknown escape `\\{}`", other)).note("supported escapes: \\n \\t \\r \\0 \\\\ \\\" \\u{…}"));
                    }
                }
            }
            _ => out.push(ch),
        }
    }
    Err(Diag::new(Span::new(start, start + 1), "unterminated text literal").note("text literals must close on the same line; use \\n for a line break"))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<Tok> {
        lex(src).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn lexes_operators_and_literals() {
        assert_eq!(
            kinds("x => x >= 1_000 && y != 2.5e3"),
            vec![Tok::Ident("x".into()), Tok::FatArrow, Tok::Ident("x".into()), Tok::Ge, Tok::Int(1000), Tok::AndAnd, Tok::Ident("y".into()), Tok::NotEq, Tok::Float(2500.0), Tok::Eof]
        );
    }

    #[test]
    fn distinguishes_case_and_keywords() {
        assert_eq!(kinds("fn Item item"), vec![Tok::Fn, Tok::UIdent("Item".into()), Tok::Ident("item".into()), Tok::Eof]);
    }

    #[test]
    fn int_followed_by_method_is_not_a_float() {
        assert_eq!(kinds("1.max(2)")[..3], [Tok::Int(1), Tok::Dot, Tok::Ident("max".into())]);
    }

    #[test]
    fn tracks_line_breaks() {
        let toks = lex("a // note\n  b c").unwrap();
        assert_eq!(toks.iter().map(|t| t.nl_before).collect::<Vec<_>>(), vec![true, true, false, true]);
    }

    #[test]
    fn decodes_escapes() {
        assert_eq!(kinds(r#""a\n\"b\" \u{e9}""#)[0], Tok::Str("a\n\"b\" é".into()));
    }

    #[test]
    fn rejects_foreign_words_with_help() {
        let err = lex("return x").unwrap_err();
        assert!(err.msg.contains("`return` is not part of Writ"));
        assert!(err.notes[0].contains("last expression"));
        assert!(lex("'a'").unwrap_err().notes[0].contains("double quotes"));
        assert!(lex("\"abc").unwrap_err().msg.contains("unterminated"));
        assert!(lex("99999999999999999999").unwrap_err().msg.contains("too large"));
    }
}
