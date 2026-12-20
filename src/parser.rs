//! Recursive-descent parser.
//!
//! Statements end at a line break. Inside `(…)` and `[…]` line breaks are
//! insignificant; inside `{…}` an expression continues onto the next line only
//! when that line starts with `.` or a binary operator other than `-`.

use crate::ast::*;
use crate::diag::{Diag, Span};
use crate::lexer::{lex, Tok, Token};
use std::rc::Rc;

pub type PResult<T> = Result<T, Diag>;

const MAX_NESTING: u32 = 200;

pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
    /// Whether line breaks currently terminate expressions.
    nl: Vec<bool>,
    depth: u32,
}

pub fn parse_module(src: &str) -> PResult<Module> {
    parse_file(src, String::new(), 0)
}

/// Parses one file of a program. Its spans start at `base`, which keeps them
/// apart from the spans of the program's other files.
pub fn parse_file(src: &str, path: String, base: u32) -> PResult<Module> {
    let mut p = Parser::based(src, base)?;
    let mut decls = Vec::new();
    loop {
        match p.peek() {
            Tok::Eof => break,
            Tok::Type => decls.push(Decl::Type(p.type_decl()?)),
            Tok::Fn => decls.push(Decl::Fn(p.fn_decl()?)),
            Tok::Law => decls.push(Decl::Law(p.law_decl()?)),
            // `import` is a word like any other everywhere but here.
            Tok::Ident(word) if word == "import" => decls.push(Decl::Import(p.import_decl()?)),
            _ => return Err(p.unexpected("expected a declaration (`fn`, `type`, `law` or `import`)")),
        }
    }
    Ok(Module { decls, files: vec![File { path, base }] })
}

/// Parses the inside of a function body: statements up to the end of input.
pub fn parse_body(src: &str) -> PResult<Expr> {
    let mut p = Parser::new(src)?;
    let stmts = p.stmts_until(&Tok::Eof)?;
    Ok(normalize_body(Expr::new(ExprKind::Block(stmts), Span::new(0, src.len()))))
}

/// Puts a function body in canonical shape: one block, with no redundant
/// braces around it (`{ { e } }` is `{ e }`).
pub fn normalize_body(body: Expr) -> Expr {
    Expr::block_of(body.peel().clone())
}

/// Parses a single expression followed by the end of input.
pub fn parse_expr(src: &str) -> PResult<Expr> {
    let mut p = Parser::new(src)?;
    let e = p.expr()?;
    if !p.at(&Tok::Eof) {
        return Err(p.unexpected("expected the end of the expression"));
    }
    Ok(e)
}

/// Parses a type such as `(List<A>, (A) -> B) -> List<B>`.
pub fn parse_type(src: &str) -> PResult<TypeExpr> {
    let mut p = Parser::new(src)?;
    let t = p.type_expr()?;
    if !p.at(&Tok::Eof) {
        return Err(p.unexpected("expected the end of the type"));
    }
    Ok(t)
}

impl Parser {
    pub fn new(src: &str) -> PResult<Parser> {
        Parser::based(src, 0)
    }

    /// A parser whose spans are `base` further on than the offsets in `src`.
    fn based(src: &str, base: u32) -> PResult<Parser> {
        let moved = |span: Span| Span { start: span.start + base, end: span.end + base };
        let mut toks = lex(src).map_err(|d| Diag { span: moved(d.span), ..d })?;
        toks.iter_mut().for_each(|t| t.span = moved(t.span));
        Ok(Parser { toks, pos: 0, nl: vec![true], depth: 0 })
    }

    pub fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }

    pub fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    pub fn at(&self, t: &Tok) -> bool {
        self.peek() == t
    }

    fn eat(&mut self, t: &Tok) -> bool {
        let hit = self.at(t);
        if hit {
            self.bump();
        }
        hit
    }

    pub fn expect(&mut self, t: &Tok, context: &str) -> PResult<Token> {
        if self.at(t) {
            Ok(self.bump())
        } else {
            Err(self.unexpected(&format!("expected {} {}", t.describe(), context)))
        }
    }

    pub fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_span(&self) -> Span {
        self.toks[self.pos.saturating_sub(1)].span
    }

    /// True when the next token starts a new line in a context where that matters.
    fn breaks_line(&self) -> bool {
        *self.nl.last().unwrap() && self.toks[self.pos].nl_before
    }

    pub fn unexpected(&self, what: &str) -> Diag {
        Diag::new(self.span(), format!("{}, found {}", what, self.peek().describe()))
    }

    pub fn ident(&mut self, what: &str) -> PResult<(String, Span)> {
        match self.peek().clone() {
            Tok::Ident(name) => Ok((name, self.bump().span)),
            Tok::UIdent(name) => Err(Diag::new(self.span(), format!("expected {}, found `{}`", what, name)).note("names of functions, variables and fields start with a lower-case letter")),
            _ => Err(self.unexpected(&format!("expected {}", what))),
        }
    }

    fn uident(&mut self, what: &str) -> PResult<(String, Span)> {
        match self.peek().clone() {
            Tok::UIdent(name) => Ok((name, self.bump().span)),
            Tok::Ident(name) => Err(Diag::new(self.span(), format!("expected {}, found `{}`", what, name)).note("names of types and constructors start with an upper-case letter")),
            _ => Err(self.unexpected(&format!("expected {}", what))),
        }
    }

    // ---- declarations ---------------------------------------------------

    fn import_decl(&mut self) -> PResult<ImportDecl> {
        let start = self.bump().span;
        let shape = "an import is `import name, Type from \"file.writ\"`";
        let mut names = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::Ident(name) | Tok::UIdent(name) => names.push((name, self.bump().span)),
                _ => return Err(self.unexpected("expected the name of a function or a type to import").note(shape)),
            }
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        if !matches!(self.peek(), Tok::Ident(word) if word == "from") {
            return Err(self.unexpected("expected `from` and the file to import from").note(shape));
        }
        self.bump();
        let Tok::Str(path) = self.peek().clone() else {
            return Err(self.unexpected("expected the path of the file to import from, in quotes").note(shape));
        };
        let path_span = self.bump().span;
        Ok(ImportDecl { names, path, path_span, span: start.to(path_span), target: 0 })
    }

    /// `<T, U>` after the name of a type or a function, if it is there.
    fn type_params(&mut self) -> PResult<Vec<(String, Span)>> {
        let mut params = Vec::new();
        if self.eat(&Tok::Lt) {
            loop {
                params.push(self.uident("a type parameter, such as `T`")?);
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            self.expect(&Tok::Gt, "to close the type parameters")?;
        }
        Ok(params)
    }

    fn type_decl(&mut self) -> PResult<TypeDecl> {
        let start = self.bump().span;
        let (name, name_span) = self.uident("a type name")?;
        let params = self.type_params()?;
        self.expect(&Tok::Assign, "after the type name")?;
        let body = match self.peek() {
            Tok::LBrace => {
                self.bump();
                let fields = self.field_list(&Tok::RBrace)?;
                self.expect(&Tok::RBrace, "to close the record type")?;
                TypeBody::Record(fields)
            }
            Tok::Pipe => TypeBody::Enum(self.variants()?),
            Tok::UIdent(_) if matches!(self.peek_at(1), Tok::LParen | Tok::Pipe) => TypeBody::Enum(self.variants()?),
            _ => TypeBody::Alias(self.type_expr()?),
        };
        Ok(TypeDecl { name, params, body, span: start.to(self.prev_span()), name_span })
    }

    fn field_list(&mut self, end: &Tok) -> PResult<Vec<FieldDecl>> {
        let mut fields = Vec::new();
        while !self.at(end) {
            let (name, span) = self.ident("a field name")?;
            self.expect(&Tok::Colon, "after the field name")?;
            let ty = self.type_expr()?;
            fields.push(FieldDecl { name, ty, span });
            let next_line_field = matches!(self.peek(), Tok::Ident(_)) && self.toks[self.pos].nl_before;
            if !self.eat(&Tok::Comma) && !next_line_field {
                break;
            }
        }
        Ok(fields)
    }

    fn variants(&mut self) -> PResult<Vec<VariantDecl>> {
        self.eat(&Tok::Pipe);
        let mut variants = Vec::new();
        loop {
            let (name, span) = self.uident("a variant name")?;
            let mut fields = Vec::new();
            if self.eat(&Tok::LParen) {
                if !matches!(self.peek(), Tok::Ident(_)) {
                    return Err(self.unexpected("expected a field name").note("variant fields are named: `Circle(radius: Float)`"));
                }
                fields = self.field_list(&Tok::RParen)?;
                self.expect(&Tok::RParen, "to close the variant's fields")?;
            }
            variants.push(VariantDecl { name, fields, span });
            if !self.eat(&Tok::Pipe) {
                break;
            }
        }
        Ok(variants)
    }

    fn params(&mut self) -> PResult<Vec<Param>> {
        self.expect(&Tok::LParen, "to open the parameter list")?;
        let mut params = Vec::new();
        while !self.at(&Tok::RParen) {
            let (name, span) = self.ident("a parameter name")?;
            self.expect(&Tok::Colon, "after the parameter name (parameters need a type)")?;
            let ty = self.type_expr()?;
            params.push(Param { name, ty, span });
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.expect(&Tok::RParen, "to close the parameter list")?;
        Ok(params)
    }

    fn name_list(&mut self, what: &str) -> PResult<Vec<(String, Span)>> {
        let mut names = vec![self.ident(what)?];
        while self.eat(&Tok::Comma) {
            names.push(self.ident(what)?);
        }
        Ok(names)
    }

    fn fn_decl(&mut self) -> PResult<FnDecl> {
        let start = self.bump().span;
        let (name, name_span) = self.ident("a function name")?;
        let generics = self.type_params()?;
        let params = self.params()?;
        let ret = if self.eat(&Tok::Arrow) { Some(self.type_expr()?) } else { None };
        let (uses, calls, requires, ensures, examples) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut f = FnDecl { name, generics, params, ret, uses, calls, intent: None, requires, ensures, examples, body: None, span: start, name_span };
        loop {
            match self.peek() {
                Tok::Uses => {
                    self.bump();
                    f.uses.extend(self.name_list("an effect name")?);
                }
                Tok::Calls => {
                    self.bump();
                    f.calls.extend(self.name_list("a function name")?);
                }
                Tok::Intent => {
                    self.bump();
                    let Tok::Str(text) = self.peek().clone() else {
                        return Err(self.unexpected("expected a text literal after `intent`"));
                    };
                    self.bump();
                    // Several `intent` lines read as one sentence.
                    f.intent = Some(match f.intent.take() {
                        Some(prev) => format!("{} {}", prev, text),
                        None => text,
                    });
                }
                Tok::Requires => {
                    self.bump();
                    f.requires.push(self.expr()?);
                }
                Tok::Ensures => {
                    self.bump();
                    f.ensures.push(self.expr()?);
                }
                Tok::Example => {
                    self.bump();
                    f.examples.push(self.expr()?);
                }
                _ => break,
            }
        }
        if self.at(&Tok::LBrace) {
            f.body = Some(self.block()?);
        } else if self.at(&Tok::Assign) {
            return Err(self.unexpected("expected `{` to start the function body").note("write the body in braces: `fn f(x: Int) -> Int { x + 1 }`"));
        }
        f.span = start.to(self.prev_span());
        Ok(f)
    }

    fn law_decl(&mut self) -> PResult<LawDecl> {
        let start = self.bump().span;
        let (name, name_span) = self.ident("a law name")?;
        if self.at(&Tok::Lt) {
            return Err(self.unexpected("a law takes no type parameters").note("state it for one type, as in `law name(xs: List<Int>) { … }`"));
        }
        let params = self.params()?;
        let mut requires = Vec::new();
        while self.eat(&Tok::Requires) {
            requires.push(self.expr()?);
        }
        if !self.at(&Tok::LBrace) {
            return Err(self.unexpected("expected `{` to start the law").note("a law is `law name(params) { property }`, with `requires` clauses before the brace if it holds only for some inputs"));
        }
        let body = self.block()?;
        Ok(LawDecl { name, params, requires, body, span: start.to(self.prev_span()), name_span })
    }

    // ---- types ----------------------------------------------------------

    pub fn type_expr(&mut self) -> PResult<TypeExpr> {
        let start = self.span();
        if self.eat(&Tok::LParen) {
            let mut params = Vec::new();
            while !self.at(&Tok::RParen) {
                params.push(self.type_expr()?);
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            self.expect(&Tok::RParen, "to close the function type's parameters")?;
            self.expect(&Tok::Arrow, "in a function type, e.g. `(Int) -> Bool`")?;
            let ret = Box::new(self.type_expr()?);
            return Ok(TypeExpr::Fn { params, ret, span: start.to(self.prev_span()) });
        }
        let (name, _) = self.uident("a type")?;
        let mut args = Vec::new();
        if self.eat(&Tok::Lt) {
            loop {
                args.push(self.type_expr()?);
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            self.expect(&Tok::Gt, "to close the type arguments")?;
        }
        Ok(TypeExpr::Name { name, args, span: start.to(self.prev_span()) })
    }

    // ---- statements -----------------------------------------------------

    pub fn block(&mut self) -> PResult<Expr> {
        let start = self.expect(&Tok::LBrace, "to open a block")?.span;
        self.nl.push(true);
        let stmts = self.stmts_until(&Tok::RBrace)?;
        self.nl.pop();
        let end = self.expect(&Tok::RBrace, "to close the block")?.span;
        Ok(Expr::new(ExprKind::Block(stmts), start.to(end)))
    }

    fn stmts_until(&mut self, end: &Tok) -> PResult<Vec<Stmt>> {
        let mut stmts = Vec::new();
        loop {
            while self.eat(&Tok::Semi) {}
            if self.at(end) || self.at(&Tok::Eof) {
                break;
            }
            if self.at(&Tok::RBrace) {
                return Err(self.unexpected("expected a statement"));
            }
            stmts.push(self.stmt()?);
            if self.at(end) || self.at(&Tok::Semi) || self.toks[self.pos].nl_before {
                continue;
            }
            if self.at(&Tok::Assign) {
                return Err(self.unexpected("expected a new line or `;` after the statement").note("Writ has no assignment: bind a new name with `let`"));
            }
            return Err(self.unexpected("expected a new line or `;` after the statement"));
        }
        Ok(stmts)
    }

    fn stmt(&mut self) -> PResult<Stmt> {
        match self.peek() {
            Tok::Let => {
                let start = self.bump().span;
                let (name, _) = self.ident("a variable name")?;
                let ty = if self.eat(&Tok::Colon) { Some(self.type_expr()?) } else { None };
                self.expect(&Tok::Assign, "in `let`")?;
                let value = self.expr()?;
                Ok(Stmt::Let { name: name.into(), ty, span: start.to(value.span), value })
            }
            Tok::For => {
                let start = self.bump().span;
                let (var, _) = self.ident("a loop variable")?;
                self.expect(&Tok::In, "after the loop variable")?;
                let iter = self.expr()?;
                if !self.at(&Tok::LBrace) {
                    return Err(self.unexpected("expected `{` to start the loop body"));
                }
                let body = self.block()?;
                Ok(Stmt::For { var: var.into(), iter, span: start.to(body.span), body })
            }
            Tok::Fn => Err(self.unexpected("expected a statement").note("functions cannot be declared inside a body; bind a lambda instead: `let f = (x: Int) => x + 1`")),
            _ => Ok(Stmt::Expr(self.expr()?)),
        }
    }

    // ---- expressions ----------------------------------------------------

    pub fn expr(&mut self) -> PResult<Expr> {
        self.depth += 1;
        if self.depth > MAX_NESTING {
            return Err(Diag::new(self.span(), "expression is nested too deeply"));
        }
        let result = if self.lambda_ahead() { self.lambda() } else { self.binary(1) };
        self.depth -= 1;
        result
    }

    fn lambda_ahead(&self) -> bool {
        match self.peek() {
            Tok::Ident(_) => matches!(self.peek_at(1), Tok::FatArrow),
            Tok::LParen => {
                let mut depth = 0usize;
                for (i, t) in self.toks[self.pos..].iter().enumerate() {
                    match t.tok {
                        Tok::LParen => depth += 1,
                        Tok::RParen => {
                            depth -= 1;
                            if depth == 0 {
                                return matches!(self.peek_at(i + 1), Tok::FatArrow);
                            }
                        }
                        Tok::Eof => return false,
                        _ => {}
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn lambda(&mut self) -> PResult<Expr> {
        let start = self.span();
        let mut params = Vec::new();
        if self.eat(&Tok::LParen) {
            while !self.at(&Tok::RParen) {
                let (name, span) = self.ident("a lambda parameter")?;
                let ty = if self.eat(&Tok::Colon) { Some(self.type_expr()?) } else { None };
                params.push(LambdaParam { name: name.into(), ty, span });
                if !self.eat(&Tok::Comma) {
                    break;
                }
            }
            self.expect(&Tok::RParen, "to close the lambda parameters")?;
        } else {
            let (name, span) = self.ident("a lambda parameter")?;
            params.push(LambdaParam { name: name.into(), ty: None, span });
        }
        self.expect(&Tok::FatArrow, "in a lambda")?;
        let body = self.expr()?;
        let span = start.to(body.span);
        Ok(Expr::new(ExprKind::Lambda(Rc::new(LambdaDef { params, body })), span))
    }

    fn binop(&self) -> Option<BinOp> {
        Some(match self.peek() {
            Tok::OrOr => BinOp::Or,
            Tok::AndAnd => BinOp::And,
            Tok::EqEq => BinOp::Eq,
            Tok::NotEq => BinOp::Ne,
            Tok::Lt => BinOp::Lt,
            Tok::Le => BinOp::Le,
            Tok::Gt => BinOp::Gt,
            Tok::Ge => BinOp::Ge,
            Tok::Plus => BinOp::Add,
            Tok::Minus => BinOp::Sub,
            Tok::Star => BinOp::Mul,
            Tok::Slash => BinOp::Div,
            Tok::Percent => BinOp::Rem,
            _ => return None,
        })
    }

    fn binary(&mut self, min_prec: u8) -> PResult<Expr> {
        let mut lhs = self.unary()?;
        let mut compared = false;
        while let Some(op) = self.binop() {
            let prec = op.prec();
            if prec < min_prec {
                break;
            }
            // A line that starts with `-` is a new statement, not a subtraction.
            if op == BinOp::Sub && self.breaks_line() {
                break;
            }
            if op.is_comparison() && compared {
                return Err(self.unexpected("comparisons cannot be chained").note("combine them with `&&`, e.g. `a < b && b < c`"));
            }
            compared = op.is_comparison();
            self.bump();
            let rhs = self.binary(prec + 1)?;
            let span = lhs.span.to(rhs.span);
            lhs = Expr::new(ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }, span);
        }
        Ok(lhs)
    }

    fn unary(&mut self) -> PResult<Expr> {
        let start = self.span();
        let op = match self.peek() {
            Tok::Minus => UnOp::Neg,
            Tok::Bang => UnOp::Not,
            _ => return self.postfix(),
        };
        self.bump();
        // The smallest Int has no positive counterpart to negate.
        if let (UnOp::Neg, Tok::Int(n)) = (op, self.peek().clone()) {
            if n == 1 << 63 {
                self.bump();
                return Ok(Expr::new(ExprKind::Int(i64::MIN), start.to(self.prev_span())));
            }
        }
        self.depth += 1;
        if self.depth > MAX_NESTING {
            return Err(Diag::new(self.span(), "expression is nested too deeply"));
        }
        let operand = self.unary()?;
        self.depth -= 1;
        let span = start.to(operand.span);
        // `-5` is a literal, not a negation.
        let kind = match (op, &operand.kind) {
            (UnOp::Neg, ExprKind::Int(n)) if *n >= 0 => ExprKind::Int(-n),
            (UnOp::Neg, ExprKind::Float(x)) if *x > 0.0 => ExprKind::Float(-x),
            _ => ExprKind::Unary { op, expr: Box::new(operand) },
        };
        Ok(Expr::new(kind, span))
    }

    fn postfix(&mut self) -> PResult<Expr> {
        let mut e = self.primary()?;
        loop {
            match self.peek() {
                Tok::LParen if !self.breaks_line() => {
                    let args = self.args()?;
                    let span = e.span.to(self.prev_span());
                    e = Expr::new(ExprKind::Call { callee: Box::new(e), args }, span);
                }
                Tok::LBracket if !self.breaks_line() => {
                    self.bump();
                    self.nl.push(false);
                    let index = self.expr()?;
                    self.nl.pop();
                    self.expect(&Tok::RBracket, "to close the index")?;
                    let span = e.span.to(self.prev_span());
                    e = Expr::new(ExprKind::Index { recv: Box::new(e), index: Box::new(index) }, span);
                }
                Tok::Dot => {
                    self.bump();
                    let (name, _) = self.ident("a field or function name after `.`")?;
                    if self.at(&Tok::LParen) && !self.breaks_line() {
                        let args = self.args()?;
                        let span = e.span.to(self.prev_span());
                        e = Expr::new(ExprKind::Method { recv: Box::new(e), name, args }, span);
                    } else {
                        let span = e.span.to(self.prev_span());
                        e = Expr::new(ExprKind::Field { recv: Box::new(e), name }, span);
                    }
                }
                Tok::With => {
                    self.bump();
                    self.expect(&Tok::LParen, "after `with`, e.g. `item with (qty: 2)`")?;
                    self.nl.push(false);
                    let updates = self.updates()?;
                    self.nl.pop();
                    self.expect(&Tok::RParen, "to close the updates")?;
                    let span = e.span.to(self.prev_span());
                    e = Expr::new(ExprKind::With { recv: Box::new(e), updates }, span);
                }
                _ => break,
            }
        }
        Ok(e)
    }

    fn updates(&mut self) -> PResult<Vec<(String, Expr)>> {
        let mut updates = Vec::new();
        while !self.at(&Tok::RParen) {
            let (name, _) = self.ident("a field name")?;
            self.expect(&Tok::Colon, "after the field name")?;
            updates.push((name, self.expr()?));
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        if updates.is_empty() {
            return Err(self.unexpected("expected a field to update, e.g. `qty: 2`"));
        }
        Ok(updates)
    }

    /// Parses `( expr, … )`; line breaks inside are insignificant.
    fn args(&mut self) -> PResult<Vec<Expr>> {
        self.expect(&Tok::LParen, "to open the arguments")?;
        self.nl.push(false);
        let mut args = Vec::new();
        while !self.at(&Tok::RParen) {
            args.push(self.expr()?);
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.nl.pop();
        self.expect(&Tok::RParen, "to close the arguments")?;
        Ok(args)
    }

    fn ctor_args(&mut self) -> PResult<Vec<CtorArg>> {
        self.expect(&Tok::LParen, "to open the arguments")?;
        self.nl.push(false);
        let mut args = Vec::new();
        while !self.at(&Tok::RParen) {
            let name = if matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::Colon) {
                let (name, _) = self.ident("a field name")?;
                self.bump();
                Some(name)
            } else {
                None
            };
            args.push(CtorArg { name, value: self.expr()? });
            if !self.eat(&Tok::Comma) {
                break;
            }
        }
        self.nl.pop();
        self.expect(&Tok::RParen, "to close the arguments")?;
        Ok(args)
    }

    /// The value of an integer literal, which may be one larger in size when negative.
    fn int(&self, n: u64, negative: bool) -> PResult<i64> {
        match i64::try_from(n) {
            Ok(n) if negative => Ok(-n),
            Ok(n) => Ok(n),
            Err(_) if negative => Ok(i64::MIN),
            Err(_) => Err(Diag::new(self.span(), "integer literal is too large for Int (64-bit)")),
        }
    }

    fn primary(&mut self) -> PResult<Expr> {
        let start = self.span();
        let kind = match self.peek().clone() {
            Tok::Int(n) => {
                let n = self.int(n, false)?;
                self.bump();
                ExprKind::Int(n)
            }
            Tok::Float(x) => {
                self.bump();
                ExprKind::Float(x)
            }
            Tok::Str(s) => {
                self.bump();
                ExprKind::Text(s)
            }
            Tok::True => {
                self.bump();
                ExprKind::Bool(true)
            }
            Tok::False => {
                self.bump();
                ExprKind::Bool(false)
            }
            Tok::Ident(name) => {
                self.bump();
                ExprKind::Var(name)
            }
            Tok::UIdent(name) => {
                self.bump();
                let args = if self.at(&Tok::LParen) && !self.breaks_line() { self.ctor_args()? } else { Vec::new() };
                ExprKind::Ctor { name, args }
            }
            Tok::LParen => {
                self.bump();
                if self.eat(&Tok::RParen) {
                    ExprKind::Unit
                } else {
                    self.nl.push(false);
                    let inner = self.expr()?;
                    self.nl.pop();
                    if self.at(&Tok::Comma) {
                        return Err(self.unexpected("expected `)`").note("Writ has no tuples: use `Pair(a, b)` or a record type"));
                    }
                    self.expect(&Tok::RParen, "to close the parenthesis")?;
                    return Ok(Expr::new(inner.kind, start.to(self.prev_span())));
                }
            }
            Tok::LBracket => {
                self.bump();
                self.nl.push(false);
                let mut items = Vec::new();
                while !self.at(&Tok::RBracket) {
                    items.push(self.expr()?);
                    if !self.eat(&Tok::Comma) {
                        break;
                    }
                }
                self.nl.pop();
                self.expect(&Tok::RBracket, "to close the list")?;
                ExprKind::List(items)
            }
            Tok::LBrace => return self.block(),
            Tok::If => return self.if_expr(),
            Tok::Match => return self.match_expr(),
            Tok::Pipe | Tok::OrOr => {
                return Err(self.unexpected("expected an expression").note("lambdas are written `x => x + 1` or `(a, b) => a + b`"));
            }
            Tok::Let | Tok::For => {
                return Err(self.unexpected("expected an expression").note("a statement needs a block around it: write `x => { let y = f(x); y + 1 }`, with braces"));
            }
            _ => return Err(self.unexpected("expected an expression")),
        };
        Ok(Expr::new(kind, start.to(self.prev_span())))
    }

    fn if_expr(&mut self) -> PResult<Expr> {
        let start = self.bump().span;
        let cond = self.expr()?;
        if !self.at(&Tok::LBrace) {
            return Err(self.unexpected("expected `{` after the `if` condition").note("write `if cond { a } else { b }`"));
        }
        let then = self.block()?;
        let els = if self.eat(&Tok::Else) {
            if self.at(&Tok::If) {
                Some(Box::new(self.if_expr()?))
            } else if self.at(&Tok::LBrace) {
                Some(Box::new(self.block()?))
            } else {
                return Err(self.unexpected("expected `{` or `if` after `else`"));
            }
        } else {
            None
        };
        let span = start.to(self.prev_span());
        Ok(Expr::new(ExprKind::If { cond: Box::new(cond), then: Box::new(then), els }, span))
    }

    fn match_expr(&mut self) -> PResult<Expr> {
        let start = self.bump().span;
        let scrutinee = self.expr()?;
        self.expect(&Tok::LBrace, "after the value being matched")?;
        self.nl.push(true);
        let arms = self.arms()?;
        self.nl.pop();
        let end = self.expect(&Tok::RBrace, "to close `match`")?.span;
        if arms.is_empty() {
            return Err(Diag::new(start.to(end), "`match` needs at least one arm"));
        }
        Ok(Expr::new(ExprKind::Match { scrutinee: Box::new(scrutinee), arms }, start.to(end)))
    }

    fn arms(&mut self) -> PResult<Vec<Arm>> {
        let mut arms = Vec::new();
        while !self.at(&Tok::RBrace) {
            let pat = self.pattern()?;
            self.expect(&Tok::FatArrow, "after the pattern")?;
            let body = self.expr()?;
            arms.push(Arm { pat, body });
            if self.eat(&Tok::Comma) || self.at(&Tok::RBrace) || self.toks[self.pos].nl_before {
                continue;
            }
            return Err(self.unexpected("expected `,` or a new line between match arms"));
        }
        Ok(arms)
    }

    fn pattern(&mut self) -> PResult<Pattern> {
        let start = self.span();
        let kind = match self.peek().clone() {
            Tok::Ident(name) => {
                self.bump();
                if name == "_" {
                    PatKind::Wild
                } else {
                    PatKind::Bind(name.into())
                }
            }
            Tok::Int(n) => {
                let n = self.int(n, false)?;
                self.bump();
                PatKind::Int(n)
            }
            Tok::Minus => {
                self.bump();
                let Tok::Int(n) = self.peek().clone() else {
                    return Err(self.unexpected("expected a number after `-` in a pattern"));
                };
                self.bump();
                PatKind::Int(self.int(n, true)?)
            }
            Tok::Str(s) => {
                self.bump();
                PatKind::Text(s)
            }
            Tok::True => {
                self.bump();
                PatKind::Bool(true)
            }
            Tok::False => {
                self.bump();
                PatKind::Bool(false)
            }
            Tok::UIdent(name) => {
                self.bump();
                let mut args = Vec::new();
                if self.eat(&Tok::LParen) {
                    while !self.at(&Tok::RParen) {
                        args.push(self.pattern()?);
                        if !self.eat(&Tok::Comma) {
                            break;
                        }
                    }
                    self.expect(&Tok::RParen, "to close the pattern")?;
                }
                PatKind::Ctor { name, args }
            }
            Tok::LBracket => {
                return Err(self.unexpected("expected a pattern").note("lists cannot be matched by shape: use `first(xs)`, `is_empty(xs)` or `drop(xs, 1)`"));
            }
            _ => return Err(self.unexpected("expected a pattern")),
        };
        Ok(Pattern { kind, span: start.to(self.prev_span()) })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::printer::expr_flat;

    fn flat(src: &str) -> String {
        expr_flat(&parse_expr(src).unwrap_or_else(|d| panic!("{}", d.render(src, "test"))))
    }

    fn body(src: &str) -> String {
        expr_flat(&parse_body(src).unwrap_or_else(|d| panic!("{}", d.render(src, "test"))))
    }

    #[test]
    fn precedence_and_associativity() {
        assert_eq!(flat("1 + 2 * 3 - 4"), "1 + 2 * 3 - 4");
        assert_eq!(flat("(1 + 2) * 3"), "(1 + 2) * 3");
        assert_eq!(flat("a - (b - c)"), "a - (b - c)");
        assert_eq!(flat("a || b && !c == d"), "a || b && !c == d");
        assert_eq!(flat("-x + -3"), "-x + -3");
    }

    #[test]
    fn calls_methods_fields_indexing() {
        assert_eq!(flat("f(x, g(y)).name[0].trim()"), "f(x, g(y)).name[0].trim()");
        assert_eq!(flat("xs.map(x => x * 2).sum()"), "xs.map(x => x * 2).sum()");
        assert_eq!(flat("item with (qty: item.qty + 1)"), "item with (qty: item.qty + 1)");
    }

    #[test]
    fn lambdas() {
        assert_eq!(flat("(a, b) => a + b"), "(a, b) => a + b");
        assert_eq!(flat("(x: Int) => x"), "(x: Int) => x");
        assert_eq!(flat("() => 1"), "() => 1");
        assert_eq!(flat("fold(xs, 0, (acc, x) => acc + x)"), "fold(xs, 0, (acc, x) => acc + x)");
    }

    #[test]
    fn constructors() {
        assert_eq!(flat("Item(name: \"pen\", price: 3)"), "Item(name: \"pen\", price: 3)");
        assert_eq!(flat("Some(Circle(2.0))"), "Some(Circle(2.0))");
        assert_eq!(flat("None"), "None");
    }

    #[test]
    fn if_and_match() {
        assert_eq!(flat("if a { 1 } else if b { 2 } else { 3 }"), "if a { 1 } else if b { 2 } else { 3 }");
        assert_eq!(flat("match o { Some(x) => x, None => 0 }"), "match o { Some(x) => x, None => 0 }");
        assert_eq!(flat("match n {\n 0 => \"zero\"\n -1 => \"neg\"\n _ => \"many\"\n}"), "match n { 0 => \"zero\", -1 => \"neg\", _ => \"many\" }");
    }

    #[test]
    fn statements_end_at_line_breaks() {
        assert_eq!(body("let a = f\n(b)"), "{ let a = f; b }");
        assert_eq!(body("let a = 1\n-a"), "{ let a = 1; -a }");
        assert_eq!(body("let a = [1]\n[2]"), "{ let a = [1]; [2] }");
        assert_eq!(body("let a = x\n  + y\n  .z\na"), "{ let a = x + y.z; a }");
        assert_eq!(body("f(a,\n  b)"), "{ f(a, b) }");
        assert_eq!(body("let a = 1; a"), "{ let a = 1; a }");
    }

    #[test]
    fn body_wrapped_in_braces_is_the_body() {
        assert_eq!(body("{ let a = 1\n a }"), "{ let a = 1; a }");
    }

    #[test]
    fn helpful_errors() {
        let e = parse_body("x = 1").unwrap_err();
        assert!(e.notes[0].contains("no assignment"), "{e:?}");
        let e = parse_expr("a < b < c").unwrap_err();
        assert!(e.msg.contains("cannot be chained"));
        let e = parse_expr("if a then 1 else 2").unwrap_err();
        assert!(e.msg.contains("expected `{`"));
        let e = parse_expr("|x| x + 1").unwrap_err();
        assert!(e.notes[0].contains("lambdas are written"));
        let e = parse_expr("(1, 2)").unwrap_err();
        assert!(e.notes[0].contains("no tuples"));
        let e = parse_expr("map(xs, x =>\n  let y = x\n  y)").unwrap_err();
        assert!(e.notes[0].contains("needs a block around it"), "{e:?}");
        assert!(parse_expr(&"(".repeat(500)).is_err());
    }

    #[test]
    fn parses_declarations() {
        let src = r#"
type Money = Int
type Item = { name: Text, price: Money, qty: Int }
type Shape =
  | Circle(radius: Float)
  | Rect(w: Float, h: Float)
type Color = Red | Green

fn total(items: List<Item>) -> Money
  calls line_total
  intent "Sum of all line totals."
  intent "Never negative."
  requires length(items) < 100
  ensures result >= 0
  example total([]) == 0

fn main() uses io {
  print("hi")
}

law total_is_additive(a: List<Item>, b: List<Item>) {
  total(a + b) == total(a) + total(b)
}
"#;
        let m = parse_module(src).unwrap_or_else(|d| panic!("{}", d.render(src, "test")));
        assert_eq!(m.types().count(), 4);
        let total = m.find_fn("total").unwrap();
        assert!(total.is_derived());
        assert_eq!(total.calls[0].0, "line_total");
        assert_eq!(total.intent.as_deref(), Some("Sum of all line totals. Never negative."));
        assert_eq!((total.requires.len(), total.ensures.len(), total.examples.len()), (1, 1, 1));
        let main = m.find_fn("main").unwrap();
        assert!(!main.is_derived());
        assert_eq!(main.uses[0].0, "io");
        assert_eq!(m.laws().count(), 1);
        assert!(matches!(m.types().nth(3).unwrap().body, TypeBody::Enum(ref v) if v.len() == 2));
    }

    #[test]
    fn parses_type_parameters() {
        let src = "type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)\ntype Both<A, B> = { a: A, b: B }\n\
                   fn first_or<T>(xs: List<T>, default: T) -> T { unwrap_or(first(xs), default) }\nfn swap<A, B>(p: Pair<A, B>) -> Pair<B, A>\n  example swap(Pair(1, \"a\")) == Pair(\"a\", 1)\n";
        let m = parse_module(src).unwrap_or_else(|d| panic!("{}", d.render(src, "test")));
        let types: Vec<String> = m.types().map(crate::printer::type_decl).collect();
        assert_eq!(types, ["type Tree<T> = Leaf | Node(left: Tree<T>, value: T, right: Tree<T>)", "type Both<A, B> = { a: A, b: B }"]);
        let fns: Vec<String> = m.fns().map(crate::printer::fn_signature).collect();
        assert_eq!(fns, ["fn first_or<T>(xs: List<T>, default: T) -> T", "fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A>"]);
        assert!(parse_module("fn f<t>(x: Int) -> Int { x }").unwrap_err().msg.contains("expected a type parameter, such as `T`"));
        assert!(parse_module("fn f<>(x: Int) -> Int { x }").is_err());
        let e = parse_module("law l<T>(x: T) { x == x }").unwrap_err();
        assert!(e.msg.contains("a law takes no type parameters") && e.notes[0].contains("state it for one type"), "{e:?}");
    }

    #[test]
    fn parses_imports() {
        let src = "import total, Order from \"lib/shop.writ\"\nimport from from \"../from.writ\"\nfn import(import: Int) -> Int { import }\n";
        let m = parse_file(src, "app.writ".to_string(), 1000).unwrap();
        let imports: Vec<String> = m.imports().map(crate::printer::import_decl).collect();
        assert_eq!(imports, ["import total, Order from \"lib/shop.writ\"", "import from from \"../from.writ\""]);
        // Spans start where the file does, which is how a span tells its file.
        assert_eq!(m.imports().next().unwrap().span, Span::new(1000, 1000 + src.find('\n').unwrap()));
        assert_eq!(m.find_fn("import").unwrap().params[0].name, "import");
        for (bad, expected) in [("import", "expected the name"), ("import a", "expected `from`"), ("import a, from \"x\"", "expected `from`"), ("import a from x", "expected the path")] {
            let e = parse_module(bad).unwrap_err();
            assert!(e.msg.contains(expected) && e.notes[0].contains("an import is"), "{bad}: {e:?}");
        }
        let e = parse_file("fn f() { ' }", String::new(), 500).unwrap_err();
        assert_eq!(e.span, Span::new(509, 510));
        assert!(parse_module("let x = 1").unwrap_err().msg.contains("expected a declaration (`fn`, `type`, `law` or `import`)"));
    }
}
