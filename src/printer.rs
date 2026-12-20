//! Canonical printing of syntax.
//!
//! `expr_flat` is the single-line form used for hashing specs and for
//! messages; `body_pretty` lays code out over several lines for lock files and
//! `writ show`. Both forms parse back to the same tree.

use crate::ast::*;
use std::fmt::Write as _;

const WIDTH: usize = 96;
const P_OPERAND: u8 = 1;
const P_UNARY: u8 = 6;
const P_POSTFIX: u8 = 7;

pub fn text_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '\0' => out.push_str("\\0"),
            c if c.is_control() => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn type_expr(t: &TypeExpr) -> String {
    match t {
        TypeExpr::Name { name, args, .. } if args.is_empty() => name.clone(),
        TypeExpr::Name { name, args, .. } => format!("{}<{}>", name, args.iter().map(type_expr).collect::<Vec<_>>().join(", ")),
        TypeExpr::Fn { params, ret, .. } => format!("({}) -> {}", params.iter().map(type_expr).collect::<Vec<_>>().join(", "), type_expr(ret)),
    }
}

pub fn pattern(p: &Pattern) -> String {
    match &p.kind {
        PatKind::Wild => "_".to_string(),
        PatKind::Bind(name) => name.to_string(),
        PatKind::Int(n) => n.to_string(),
        PatKind::Text(s) => text_literal(s),
        PatKind::Bool(b) => b.to_string(),
        PatKind::Ctor { name, args } if args.is_empty() => name.clone(),
        PatKind::Ctor { name, args } => format!("{}({})", name, args.iter().map(pattern).collect::<Vec<_>>().join(", ")),
    }
}

fn prec(e: &Expr) -> u8 {
    match &e.kind {
        ExprKind::Lambda(_) | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block(_) => 0,
        ExprKind::Binary { op, .. } => op.prec(),
        ExprKind::Unary { .. } => P_UNARY,
        ExprKind::Int(n) if *n < 0 => P_UNARY,
        ExprKind::Float(x) if x.is_sign_negative() => P_UNARY,
        _ => 8,
    }
}

fn lambda_params(def: &LambdaDef) -> String {
    match def.params.as_slice() {
        [p] if p.ty.is_none() => p.name.to_string(),
        params => {
            let parts: Vec<String> = params
                .iter()
                .map(|p| match &p.ty {
                    Some(t) => format!("{}: {}", p.name, type_expr(t)),
                    None => p.name.to_string(),
                })
                .collect();
            format!("({})", parts.join(", "))
        }
    }
}

fn let_head(name: &str, ty: &Option<TypeExpr>) -> String {
    match ty {
        Some(t) => format!("let {}: {} = ", name, type_expr(t)),
        None => format!("let {} = ", name),
    }
}

/// The canonical single-line form.
pub fn expr_flat(e: &Expr) -> String {
    let mut out = String::new();
    flat(e, 0, &mut out);
    out
}

fn flat_list(items: impl Iterator<Item = String>) -> String {
    items.collect::<Vec<_>>().join(", ")
}

fn flat_str(e: &Expr, min: u8) -> String {
    let mut out = String::new();
    flat(e, min, &mut out);
    out
}

fn flat(e: &Expr, min: u8, out: &mut String) {
    let paren = prec(e) < min;
    if paren {
        out.push('(');
    }
    match &e.kind {
        ExprKind::Int(n) => {
            let _ = write!(out, "{}", n);
        }
        ExprKind::Float(x) => {
            let _ = write!(out, "{:?}", x);
        }
        ExprKind::Text(s) => out.push_str(&text_literal(s)),
        ExprKind::Bool(b) => {
            let _ = write!(out, "{}", b);
        }
        ExprKind::Unit => out.push_str("()"),
        ExprKind::Var(name) => out.push_str(name),
        ExprKind::Ctor { name, args } => {
            out.push_str(name);
            if !args.is_empty() {
                let parts = args.iter().map(|a| match &a.name {
                    Some(n) => format!("{}: {}", n, flat_str(&a.value, 0)),
                    None => flat_str(&a.value, 0),
                });
                let _ = write!(out, "({})", flat_list(parts));
            }
        }
        ExprKind::Call { callee, args } => {
            flat(callee, P_POSTFIX, out);
            let _ = write!(out, "({})", flat_list(args.iter().map(|a| flat_str(a, 0))));
        }
        ExprKind::Method { recv, name, args } => {
            flat(recv, P_POSTFIX, out);
            let _ = write!(out, ".{}({})", name, flat_list(args.iter().map(|a| flat_str(a, 0))));
        }
        ExprKind::Field { recv, name } => {
            flat(recv, P_POSTFIX, out);
            let _ = write!(out, ".{}", name);
        }
        ExprKind::Index { recv, index } => {
            flat(recv, P_POSTFIX, out);
            let _ = write!(out, "[{}]", flat_str(index, 0));
        }
        ExprKind::With { recv, updates } => {
            flat(recv, P_POSTFIX, out);
            let parts = updates.iter().map(|(n, v)| format!("{}: {}", n, flat_str(v, 0)));
            let _ = write!(out, " with ({})", flat_list(parts));
        }
        ExprKind::Unary { op, expr } => {
            let operand = flat_str(expr, P_UNARY);
            match op {
                UnOp::Not => out.push('!'),
                UnOp::Neg => out.push('-'),
            }
            if *op == UnOp::Neg && operand.starts_with('-') {
                let _ = write!(out, "({})", operand);
            } else {
                out.push_str(&operand);
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let p = op.prec();
            flat(lhs, if op.is_comparison() { p + 1 } else { p }, out);
            let _ = write!(out, " {} ", op.symbol());
            flat(rhs, p + 1, out);
        }
        ExprKind::If { cond, then, els } => {
            let _ = write!(out, "if {} {}", flat_str(cond, P_OPERAND), flat_str(then, 0));
            if let Some(els) = els {
                let _ = write!(out, " else {}", flat_str(els, 0));
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            let parts = arms.iter().map(|a| format!("{} => {}", pattern(&a.pat), flat_str(&a.body, 0)));
            let _ = write!(out, "match {} {{ {} }}", flat_str(scrutinee, P_OPERAND), flat_list(parts));
        }
        ExprKind::Lambda(def) => {
            let _ = write!(out, "{} => {}", lambda_params(def), flat_str(&def.body, 0));
        }
        ExprKind::List(items) => {
            let _ = write!(out, "[{}]", flat_list(items.iter().map(|a| flat_str(a, 0))));
        }
        ExprKind::Block(stmts) if stmts.is_empty() => out.push_str("{}"),
        ExprKind::Block(stmts) => {
            let parts: Vec<String> = stmts
                .iter()
                .map(|s| match s {
                    Stmt::Let { name, ty, value, .. } => format!("{}{}", let_head(name, ty), flat_str(value, 0)),
                    Stmt::For { var, iter, body, .. } => format!("for {} in {} {}", var, flat_str(iter, P_OPERAND), flat_str(body, 0)),
                    Stmt::Expr(e) => flat_str(e, 0),
                })
                .collect();
            let _ = write!(out, "{{ {} }}", parts.join("; "));
        }
    }
    if paren {
        out.push(')');
    }
}

/// True when the expression reads badly on one line whatever its length.
fn wants_lines(e: &Expr) -> bool {
    let mut found = false;
    walk_expr(e, &mut |e| match &e.kind {
        ExprKind::Match { .. } => found = true,
        ExprKind::Block(stmts) if stmts.len() > 1 || stmts.iter().any(|s| !matches!(s, Stmt::Expr(_))) => found = true,
        _ => {}
    });
    found
}

fn pad(n: usize) -> String {
    " ".repeat(n)
}

struct Layout {
    width: usize,
}

impl Layout {
    /// Prints `e` starting at the current position. Continuation lines are
    /// indented relative to `indent`, the indentation of the line `e` starts on.
    fn expr(&self, e: &Expr, indent: usize, min: u8, out: &mut String) {
        let one_line = flat_str(e, min);
        if indent + one_line.len() <= self.width && !wants_lines(e) {
            out.push_str(&one_line);
            return;
        }
        let paren = prec(e) < min;
        if paren {
            out.push('(');
        }
        let inner = indent + 2;
        match &e.kind {
            ExprKind::Block(_) => self.block(e, indent, out),
            ExprKind::If { cond, then, els } => {
                out.push_str("if ");
                self.expr(cond, indent, P_OPERAND, out);
                out.push(' ');
                self.block(then, indent, out);
                if let Some(els) = els {
                    out.push_str(" else ");
                    match &els.kind {
                        ExprKind::If { .. } => self.expr(els, indent, 0, out),
                        _ => self.block(els, indent, out),
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                out.push_str("match ");
                self.expr(scrutinee, indent, P_OPERAND, out);
                out.push_str(" {\n");
                for arm in arms {
                    let _ = write!(out, "{}{} => ", pad(inner), pattern(&arm.pat));
                    self.expr(&arm.body, inner, 0, out);
                    out.push('\n');
                }
                let _ = write!(out, "{}}}", pad(indent));
            }
            ExprKind::Lambda(def) => {
                let _ = write!(out, "{} => ", lambda_params(def));
                self.expr(&def.body, indent, 0, out);
            }
            ExprKind::Call { callee, args } => {
                flat(callee, P_POSTFIX, out);
                self.items(args.iter().map(|a| (None, a)), ('(', ')'), indent, out);
            }
            ExprKind::Method { recv, name, args } => {
                self.expr(recv, indent, P_POSTFIX, out);
                let _ = write!(out, "\n{}.{}", pad(inner), name);
                let one_line = flat_list(args.iter().map(|a| flat_str(a, 0)));
                if inner + name.len() + one_line.len() + 3 <= self.width && !args.iter().any(wants_lines) {
                    let _ = write!(out, "({})", one_line);
                } else {
                    self.items(args.iter().map(|a| (None, a)), ('(', ')'), inner, out);
                }
            }
            ExprKind::Ctor { name, args } => {
                out.push_str(name);
                self.items(args.iter().map(|a| (a.name.as_deref(), &a.value)), ('(', ')'), indent, out);
            }
            ExprKind::List(items) => self.items(items.iter().map(|a| (None, a)), ('[', ']'), indent, out),
            ExprKind::Binary { op, lhs, rhs } => {
                let p = op.prec();
                self.expr(lhs, indent, if op.is_comparison() { p + 1 } else { p }, out);
                // The operator ends the line: a line that starts with `-` would begin a new statement.
                let _ = write!(out, " {}\n{}", op.symbol(), pad(inner));
                self.expr(rhs, inner, p + 1, out);
            }
            ExprKind::Field { recv, name } => {
                self.expr(recv, indent, P_POSTFIX, out);
                let _ = write!(out, ".{}", name);
            }
            ExprKind::Index { recv, index } => {
                self.expr(recv, indent, P_POSTFIX, out);
                out.push('[');
                self.expr(index, indent, 0, out);
                out.push(']');
            }
            ExprKind::With { recv, updates } => {
                self.expr(recv, indent, P_POSTFIX, out);
                out.push_str(" with ");
                self.items(updates.iter().map(|(n, v)| (Some(n.as_str()), v)), ('(', ')'), indent, out);
            }
            ExprKind::Unary { op, expr } => {
                out.push(if *op == UnOp::Not { '!' } else { '-' });
                out.push('(');
                self.expr(expr, indent, 0, out);
                out.push(')');
            }
            _ => out.push_str(&flat_str(e, 0)),
        }
        if paren {
            out.push(')');
        }
    }

    /// A block with one statement per line.
    fn block(&self, e: &Expr, indent: usize, out: &mut String) {
        match &e.kind {
            ExprKind::Block(stmts) if stmts.is_empty() => out.push_str("{}"),
            ExprKind::Block(stmts) => {
                out.push_str("{\n");
                for s in stmts {
                    out.push_str(&pad(indent + 2));
                    self.stmt(s, indent + 2, out);
                    out.push('\n');
                }
                let _ = write!(out, "{}}}", pad(indent));
            }
            _ => self.expr(e, indent, 0, out),
        }
    }

    /// One item per line between brackets.
    fn items<'a>(&self, items: impl Iterator<Item = (Option<&'a str>, &'a Expr)>, brackets: (char, char), indent: usize, out: &mut String) {
        let inner = indent + 2;
        out.push(brackets.0);
        out.push('\n');
        for (label, item) in items {
            out.push_str(&pad(inner));
            if let Some(label) = label {
                let _ = write!(out, "{}: ", label);
            }
            self.expr(item, inner, 0, out);
            out.push_str(",\n");
        }
        let _ = write!(out, "{}{}", pad(indent), brackets.1);
    }

    fn stmt(&self, s: &Stmt, indent: usize, out: &mut String) {
        match s {
            Stmt::Let { name, ty, value, .. } => {
                out.push_str(&let_head(name, ty));
                self.expr(value, indent, 0, out);
            }
            Stmt::For { var, iter, body, .. } => {
                let _ = write!(out, "for {} in ", var);
                self.expr(iter, indent, P_OPERAND, out);
                out.push(' ');
                self.expr(body, indent, 0, out);
            }
            Stmt::Expr(e) => self.expr(e, indent, 0, out),
        }
    }

    fn body(&self, body: &Expr, indent: usize) -> String {
        let single;
        let stmts = match &body.kind {
            ExprKind::Block(stmts) => stmts.as_slice(),
            _ => {
                single = [Stmt::Expr(body.clone())];
                &single[..]
            }
        };
        let mut out = String::new();
        for (i, s) in stmts.iter().enumerate() {
            if i > 0 {
                out.push('\n');
            }
            out.push_str(&pad(indent));
            self.stmt(s, indent, &mut out);
        }
        out
    }
}

/// The statements of a function body, one per line, indented by `indent`.
pub fn body_pretty(body: &Expr, indent: usize) -> String {
    Layout { width: WIDTH }.body(body, indent)
}

pub fn import_decl(i: &ImportDecl) -> String {
    format!("import {} from {}", i.names.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(", "), text_literal(&i.path))
}

pub fn type_decl(t: &TypeDecl) -> String {
    let field = |f: &FieldDecl| format!("{}: {}", f.name, type_expr(&f.ty));
    let body = match &t.body {
        TypeBody::Record(fields) => format!("{{ {} }}", fields.iter().map(field).collect::<Vec<_>>().join(", ")),
        TypeBody::Enum(variants) => {
            let parts: Vec<String> =
                variants.iter().map(|v| if v.fields.is_empty() { v.name.clone() } else { format!("{}({})", v.name, v.fields.iter().map(field).collect::<Vec<_>>().join(", ")) }).collect();
            let lead = if variants.len() == 1 && variants[0].fields.is_empty() { "| " } else { "" };
            format!("{}{}", lead, parts.join(" | "))
        }
        TypeBody::Alias(ty) => type_expr(ty),
    };
    format!("type {}{} = {}", t.name, type_params(&t.params), body)
}

/// `<T, U>`, or nothing where there are no type parameters.
fn type_params(params: &[(String, crate::diag::Span)]) -> String {
    match params {
        [] => String::new(),
        _ => format!("<{}>", params.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(", ")),
    }
}

fn params(params: &[Param]) -> String {
    params.iter().map(|p| format!("{}: {}", p.name, type_expr(&p.ty))).collect::<Vec<_>>().join(", ")
}

pub fn fn_signature(f: &FnDecl) -> String {
    let head = format!("fn {}{}({})", f.name, type_params(&f.generics), params(&f.params));
    match &f.ret {
        Some(ret) => format!("{} -> {}", head, type_expr(ret)),
        None => head,
    }
}

/// The clauses of a function in canonical order, one per entry.
pub fn fn_clauses(f: &FnDecl) -> Vec<String> {
    let names = |list: &[(String, crate::diag::Span)]| list.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(", ");
    let mut out = Vec::new();
    if !f.uses.is_empty() {
        out.push(format!("uses {}", names(&f.uses)));
    }
    if !f.calls.is_empty() {
        out.push(format!("calls {}", names(&f.calls)));
    }
    if let Some(intent) = &f.intent {
        out.push(format!("intent {}", text_literal(intent)));
    }
    out.extend(f.requires.iter().map(|e| format!("requires {}", expr_flat(e))));
    out.extend(f.ensures.iter().map(|e| format!("ensures {}", expr_flat(e))));
    out.extend(f.examples.iter().map(|e| format!("example {}", expr_flat(e))));
    out
}

pub fn law_signature(l: &LawDecl) -> String {
    format!("law {}({})", l.name, params(&l.params))
}

/// The `requires` clauses of a law, one per line of a listing.
pub fn law_clauses(l: &LawDecl) -> Vec<String> {
    l.requires.iter().map(|e| format!("requires {}", expr_flat(e))).collect()
}

/// A law on one line.
pub fn law_flat(l: &LawDecl) -> String {
    let parts = [law_signature(l)].into_iter().chain(law_clauses(l)).collect::<Vec<_>>().join(" ");
    format!("{} {{ {} }}", parts, expr_flat(l.body.peel()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::{parse_body, parse_expr, parse_module};

    const CORPUS: &[&str] = &[
        "1 + 2 * 3 - 4 / 5 % 6",
        "(a + b) * (c - d) - (e - (f - g))",
        "-x * -3 - -(-y) + -(a + b)",
        "!(a && b) || !c == (d != e)",
        "(a < b) == (c >= d)",
        "f(x)(y).z[0].g(1, 2)",
        "(x => x + 1)(2)",
        "(-5).abs() + -5.abs()",
        "(if a { 1 } else { 2 }) + 3",
        "if a { 1 } else if b { 2 } else { 3 }",
        "if (match o { Some(x) => x, None => false }) { 1 } else { 2 }",
        "match o { Some(Pair(a, _)) => a, None => -1 }",
        "match n { 0 => \"zero\", -1 => \"neg\", _ => to_text(n) }",
        "xs.filter(x => x.qty > 0).map(x => x.price * x.qty).sum()",
        "fold(xs, 0, (acc, x) => acc + x)",
        "Item(name: \"a \\\"quoted\\\" \\n name\", price: 3, qty: 2) with (qty: 5, price: 1)",
        "[[1, 2], [], [3]]",
        "{ let a = 1; let b: List<Int> = [a]; for x in b { print(to_text(x)) }; a + length(b) }",
        "x => y => (a, b) => { let z = x + y; z * a * b }",
        "(x: Int, f: (Int) -> Bool) => f(x)",
        "1.5 + -2.0 * 1e21 - 0.000001",
        "()",
        "a || b || c && d && e",
        "sum(map(order.items, item => item.price * item.qty)) - discount(order.coupon, subtotal)",
    ];

    #[test]
    fn flat_form_round_trips() {
        for src in CORPUS {
            let once = expr_flat(&parse_expr(src).unwrap_or_else(|d| panic!("{}", d.render(src, "corpus"))));
            let twice = expr_flat(&parse_expr(&once).unwrap_or_else(|d| panic!("{}", d.render(&once, "printed"))));
            assert_eq!(once, twice, "source: {src}");
        }
    }

    #[test]
    fn pretty_form_round_trips_at_any_width() {
        for src in CORPUS {
            let e = parse_expr(src).unwrap();
            let want = expr_flat(&parse_body(&expr_flat(&e)).unwrap());
            for width in [1, 20, 40, 96] {
                let text = Layout { width }.body(&e, 0);
                let back = parse_body(&text).unwrap_or_else(|d| panic!("{}\n---\n{}", d.render(&text, "pretty"), text));
                assert_eq!(expr_flat(&back), want, "width {width}, printed:\n{text}");
            }
        }
    }

    #[test]
    fn pretty_layout_is_readable() {
        let e = parse_body("let lines = map(order.items, i => i.name + \" x\" + to_text(i.qty))\nmatch order.coupon { Some(c) => join(lines, \"\\n\") + c, None => join(lines, \"\\n\") }").unwrap();
        assert_eq!(
            body_pretty(&e, 2),
            "  let lines = map(order.items, i => i.name + \" x\" + to_text(i.qty))\n  match order.coupon {\n    Some(c) => join(lines, \"\\n\") + c\n    None => join(lines, \"\\n\")\n  }"
        );
    }

    #[test]
    fn prints_declarations() {
        let src = "type Item = { name: Text, price: Int }\ntype Shape = Circle(radius: Float) | Square\ntype One = | Only\ntype Money = Int\nfn f(a: Int, g: (Int) -> List<Text>) -> Bool uses io calls h intent \"x\" requires a > 0 ensures result example f(1, g) {\n true }\nfn main() {}";
        let m = parse_module(src).unwrap();
        let types: Vec<String> = m.types().map(type_decl).collect();
        assert_eq!(types, ["type Item = { name: Text, price: Int }", "type Shape = Circle(radius: Float) | Square", "type One = | Only", "type Money = Int"]);
        let f = m.find_fn("f").unwrap();
        assert_eq!(fn_signature(f), "fn f(a: Int, g: (Int) -> List<Text>) -> Bool");
        assert_eq!(fn_clauses(f), ["uses io", "calls h", "intent \"x\"", "requires a > 0", "ensures result", "example f(1, g)"]);
        assert_eq!(fn_signature(m.find_fn("main").unwrap()), "fn main()");
        for t in &types {
            assert_eq!(&type_decl(parse_module(t).unwrap().types().next().unwrap()), t);
        }
    }
}
