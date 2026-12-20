//! Source spans and diagnostics.

use std::fmt::Write as _;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub const NONE: Span = Span { start: 0, end: 0 };

    pub fn new(start: usize, end: usize) -> Span {
        Span { start: start as u32, end: end as u32 }
    }

    /// The smallest span covering both.
    pub fn to(self, other: Span) -> Span {
        Span { start: self.start.min(other.start), end: self.end.max(other.end) }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Diag {
    pub span: Span,
    pub msg: String,
    pub notes: Vec<String>,
}

impl Diag {
    pub fn new(span: Span, msg: impl Into<String>) -> Diag {
        Diag { span, msg: msg.into(), notes: Vec::new() }
    }

    pub fn note(mut self, note: impl Into<String>) -> Diag {
        self.notes.push(note.into());
        self
    }

    /// Renders the diagnostic with the offending source line.
    pub fn render(&self, src: &str, path: &str) -> String {
        let start = floor_boundary(src, self.span.start as usize);
        let (line, col) = line_col(src, start);
        let mut out = String::new();
        let _ = writeln!(out, "error: {}", self.msg);
        let _ = writeln!(out, "  --> {}:{}:{}", path, line, col);
        let line_start = src[..start].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let line_end = src[line_start..].find('\n').map(|i| line_start + i).unwrap_or(src.len());
        let text = src[line_start..line_end].trim_end_matches('\r');
        if !text.trim().is_empty() {
            let gutter = line.to_string();
            let pad = " ".repeat(gutter.len());
            let end = floor_boundary(src, (self.span.end as usize).clamp(start, line_end));
            let width = src[start..end].chars().count().max(1);
            let _ = writeln!(out, "{} |", pad);
            let _ = writeln!(out, "{} | {}", gutter, text);
            let _ = writeln!(out, "{} | {}{}", pad, " ".repeat(col - 1), "^".repeat(width));
        }
        for note in &self.notes {
            let _ = writeln!(out, "  = {}", note);
        }
        out
    }
}

fn floor_boundary(src: &str, mut offset: usize) -> usize {
    offset = offset.min(src.len());
    while !src.is_char_boundary(offset) {
        offset -= 1;
    }
    offset
}

/// 1-based line and column (in characters) of a byte offset.
pub fn line_col(src: &str, offset: usize) -> (usize, usize) {
    let before = &src[..floor_boundary(src, offset)];
    let line = before.matches('\n').count() + 1;
    let col = before.rsplit('\n').next().map(|s| s.chars().count()).unwrap_or(0) + 1;
    (line, col)
}

/// Renders several diagnostics against the same source.
pub fn render_all(diags: &[Diag], src: &str, path: &str) -> String {
    diags.iter().map(|d| d.render(src, path)).collect::<Vec<_>>().join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_line_and_caret() {
        let src = "fn f() {\n  let n = len(xs)\n}\n";
        let at = src.find("len").unwrap();
        let d = Diag::new(Span::new(at, at + 3), "unknown function `len`").note("did you mean `length`?");
        let text = d.render(src, "a.writ");
        assert!(text.contains("a.writ:2:11"), "{text}");
        assert!(text.contains("2 |   let n = len(xs)"), "{text}");
        assert!(text.contains("  |           ^^^"), "{text}");
        assert!(text.contains("= did you mean `length`?"), "{text}");
    }

    #[test]
    fn span_at_end_of_input_does_not_panic() {
        let src = "fn f(";
        let d = Diag::new(Span::new(src.len(), src.len()), "unexpected end of input");
        assert!(d.render(src, "a.writ").contains("a.writ:1:6"));
        let multibyte = "let s = \"é";
        let d = Diag::new(Span::new(multibyte.len() - 1, multibyte.len() + 5), "x");
        d.render(multibyte, "a.writ");
    }
}
