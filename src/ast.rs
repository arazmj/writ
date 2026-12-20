//! Abstract syntax.
//!
//! Names that get bound at run time (`let`, lambda parameters, pattern
//! variables) are `Rc<str>` so the interpreter can bind them without copying.

use crate::diag::Span;
use std::rc::Rc;

/// A type as written in source.
#[derive(Clone, Debug, PartialEq)]
pub enum TypeExpr {
    Name { name: String, args: Vec<TypeExpr>, span: Span },
    Fn { params: Vec<TypeExpr>, ret: Box<TypeExpr>, span: Span },
}

impl TypeExpr {
    pub fn span(&self) -> Span {
        match self {
            TypeExpr::Name { span, .. } | TypeExpr::Fn { span, .. } => *span,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        }
    }

    /// Binding strength; higher binds tighter.
    pub fn prec(self) -> u8 {
        match self {
            BinOp::Or => 1,
            BinOp::And => 2,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 3,
            BinOp::Add | BinOp::Sub => 4,
            BinOp::Mul | BinOp::Div | BinOp::Rem => 5,
        }
    }

    pub fn is_comparison(self) -> bool {
        self.prec() == 3
    }

    /// The operator that says the same with its operands exchanged: `a < b` is `b > a`.
    pub fn mirrored(self) -> BinOp {
        match self {
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            other => other,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Expr {
        Expr { kind, span }
    }

    /// An expression built by the compiler rather than parsed.
    pub fn synth(kind: ExprKind) -> Expr {
        Expr { kind, span: Span::NONE }
    }

    pub fn var(name: &str) -> Expr {
        Expr::synth(ExprKind::Var(name.to_string()))
    }

    pub fn call(name: &str, args: Vec<Expr>) -> Expr {
        Expr::synth(ExprKind::Call { callee: Box::new(Expr::var(name)), args })
    }

    pub fn binary(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
        Expr::synth(ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
    }

    pub fn block_of(e: Expr) -> Expr {
        match e.kind {
            ExprKind::Block(_) => e,
            _ => {
                let span = e.span;
                Expr::new(ExprKind::Block(vec![Stmt::Expr(e)]), span)
            }
        }
    }

    /// Strips blocks that wrap a single expression: `{ e }` is `e`.
    pub fn peel(&self) -> &Expr {
        match &self.kind {
            ExprKind::Block(stmts) if stmts.len() == 1 => match &stmts[0] {
                Stmt::Expr(e) => e.peel(),
                _ => self,
            },
            _ => self,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Text(String),
    Bool(bool),
    Unit,
    /// A local variable, or a function used as a value.
    Var(String),
    /// `Name` or `Name(args)`: builds a record or an enum variant.
    Ctor {
        name: String,
        args: Vec<CtorArg>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    /// `recv.name(args)`, which is `name(recv, args)` unless `name` is a field.
    Method {
        recv: Box<Expr>,
        name: String,
        args: Vec<Expr>,
    },
    Field {
        recv: Box<Expr>,
        name: String,
    },
    Index {
        recv: Box<Expr>,
        index: Box<Expr>,
    },
    /// `recv with (field: value, …)`
    With {
        recv: Box<Expr>,
        updates: Vec<(String, Expr)>,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    /// `then` is always a block; `els` is a block or another `if`.
    If {
        cond: Box<Expr>,
        then: Box<Expr>,
        els: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
    },
    Lambda(Rc<LambdaDef>),
    List(Vec<Expr>),
    /// The value of a block is its last statement when that is an expression, else `()`.
    Block(Vec<Stmt>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct CtorArg {
    pub name: Option<String>,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct LambdaDef {
    pub params: Vec<LambdaParam>,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct LambdaParam {
    pub name: Rc<str>,
    pub ty: Option<TypeExpr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub pat: Pattern,
    pub body: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Pattern {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PatKind {
    Wild,
    Bind(Rc<str>),
    Int(i64),
    Text(String),
    Bool(bool),
    Ctor { name: String, args: Vec<Pattern> },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Let { name: Rc<str>, ty: Option<TypeExpr>, value: Expr, span: Span },
    For { var: Rc<str>, iter: Expr, body: Expr, span: Span },
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldDecl {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct VariantDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeBody {
    Record(Vec<FieldDecl>),
    Enum(Vec<VariantDecl>),
    Alias(TypeExpr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeDecl {
    pub name: String,
    /// Its type parameters: `T` in `type Tree<T> = …`.
    pub params: Vec<(String, Span)>,
    pub body: TypeBody,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnDecl {
    pub name: String,
    /// Its type parameters: `T` in `fn first<T>(xs: List<T>) -> Option<T>`.
    pub generics: Vec<(String, Span)>,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    /// Effects the function may perform.
    pub uses: Vec<(String, Span)>,
    /// Functions a derived body may call.
    pub calls: Vec<(String, Span)>,
    pub intent: Option<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub examples: Vec<Expr>,
    /// `None` means the compiler derives the body.
    pub body: Option<Expr>,
    pub span: Span,
    pub name_span: Span,
}

impl FnDecl {
    pub fn is_derived(&self) -> bool {
        self.body.is_none()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct LawDecl {
    pub name: String,
    pub params: Vec<Param>,
    /// What the inputs must satisfy for the law to say anything about them.
    pub requires: Vec<Expr>,
    pub body: Expr,
    pub span: Span,
    pub name_span: Span,
}

/// `import total, Order from "shop.writ"`: names that another file declares
/// and this one may use.
#[derive(Clone, Debug, PartialEq)]
pub struct ImportDecl {
    pub names: Vec<(String, Span)>,
    /// As written: relative to the importing file, with `/` between its parts.
    pub path: String,
    pub path_span: Span,
    pub span: Span,
    /// The imported file, as an index into the files of the program.
    pub target: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Decl {
    Import(ImportDecl),
    Type(TypeDecl),
    Fn(FnDecl),
    Law(LawDecl),
}

impl Decl {
    pub fn span(&self) -> Span {
        match self {
            Decl::Import(i) => i.span,
            Decl::Type(t) => t.span,
            Decl::Fn(f) => f.span,
            Decl::Law(l) => l.span,
        }
    }
}

/// One file of a program.
#[derive(Clone, Debug, PartialEq)]
pub struct File {
    pub path: String,
    /// Where the file starts among the spans of the program. Each file has a
    /// range of its own, so a span says which file it lies in.
    pub base: u32,
}

/// The declarations of a program: those of its root file, followed by those
/// of every file it imports from, directly or not.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Module {
    pub decls: Vec<Decl>,
    /// The root file first.
    pub files: Vec<File>,
}

impl Module {
    /// The file a span lies in, as an index into `files`.
    pub fn file_of(&self, span: Span) -> usize {
        self.files.iter().rposition(|file| file.base <= span.start).unwrap_or(0)
    }

    pub fn imports(&self) -> impl Iterator<Item = &ImportDecl> {
        self.decls.iter().filter_map(|d| match d {
            Decl::Import(i) => Some(i),
            _ => None,
        })
    }

    pub fn types(&self) -> impl Iterator<Item = &TypeDecl> {
        self.decls.iter().filter_map(|d| match d {
            Decl::Type(t) => Some(t),
            _ => None,
        })
    }

    pub fn fns(&self) -> impl Iterator<Item = &FnDecl> {
        self.decls.iter().filter_map(|d| match d {
            Decl::Fn(f) => Some(f),
            _ => None,
        })
    }

    pub fn laws(&self) -> impl Iterator<Item = &LawDecl> {
        self.decls.iter().filter_map(|d| match d {
            Decl::Law(l) => Some(l),
            _ => None,
        })
    }

    pub fn find_fn(&self, name: &str) -> Option<&FnDecl> {
        self.fns().find(|f| f.name == name)
    }
}

/// Calls `visit` on the expressions directly inside `e`.
pub fn each_child(e: &Expr, visit: &mut dyn FnMut(&Expr)) {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Text(_) | ExprKind::Bool(_) | ExprKind::Unit | ExprKind::Var(_) => {}
        ExprKind::Ctor { args, .. } => args.iter().for_each(|a| visit(&a.value)),
        ExprKind::Call { callee, args } => {
            visit(callee);
            args.iter().for_each(&mut *visit);
        }
        ExprKind::Method { recv, args, .. } => {
            visit(recv);
            args.iter().for_each(&mut *visit);
        }
        ExprKind::Field { recv, .. } => visit(recv),
        ExprKind::Index { recv, index } => {
            visit(recv);
            visit(index);
        }
        ExprKind::With { recv, updates } => {
            visit(recv);
            updates.iter().for_each(|(_, v)| visit(v));
        }
        ExprKind::Unary { expr, .. } => visit(expr),
        ExprKind::Binary { lhs, rhs, .. } => {
            visit(lhs);
            visit(rhs);
        }
        ExprKind::If { cond, then, els } => {
            visit(cond);
            visit(then);
            els.iter().for_each(|e| visit(e));
        }
        ExprKind::Match { scrutinee, arms } => {
            visit(scrutinee);
            arms.iter().for_each(|a| visit(&a.body));
        }
        ExprKind::Lambda(def) => visit(&def.body),
        ExprKind::List(items) => items.iter().for_each(&mut *visit),
        ExprKind::Block(stmts) => {
            for s in stmts {
                match s {
                    Stmt::Let { value, .. } => visit(value),
                    Stmt::For { iter, body, .. } => {
                        visit(iter);
                        visit(body);
                    }
                    Stmt::Expr(e) => visit(e),
                }
            }
        }
    }
}

/// Calls `visit` on `e` and every expression nested inside it.
pub fn walk_expr(e: &Expr, visit: &mut dyn FnMut(&Expr)) {
    visit(e);
    each_child(e, &mut |child| walk_expr(child, visit));
}

/// Every name used in call or variable position, locals included.
pub fn referenced_names(e: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    walk_expr(e, &mut |e| {
        if let ExprKind::Var(n) | ExprKind::Method { name: n, .. } = &e.kind {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
    });
    out
}

/// The names an expression takes from around it: those in call or variable
/// position that are not in `bound` and not bound by a `let`, a lambda, a
/// `for` or a pattern where they are used. With the parameters as `bound`,
/// these are the functions the expression refers to.
pub fn free_names(e: &Expr, bound: &[&str]) -> Vec<String> {
    fn bind(pat: &Pattern, scope: &mut Vec<Rc<str>>) {
        match &pat.kind {
            PatKind::Bind(name) => scope.push(name.clone()),
            PatKind::Ctor { args, .. } => args.iter().for_each(|p| bind(p, scope)),
            PatKind::Wild | PatKind::Int(_) | PatKind::Text(_) | PatKind::Bool(_) => {}
        }
    }
    fn go(e: &Expr, scope: &mut Vec<Rc<str>>, out: &mut Vec<String>) {
        let depth = scope.len();
        match &e.kind {
            ExprKind::Var(n) | ExprKind::Method { name: n, .. } if !scope.iter().any(|s| **s == **n) && !out.contains(n) => out.push(n.clone()),
            _ => {}
        }
        match &e.kind {
            ExprKind::Lambda(def) => {
                scope.extend(def.params.iter().map(|p| p.name.clone()));
                go(&def.body, scope, out);
            }
            ExprKind::Match { scrutinee, arms } => {
                go(scrutinee, scope, out);
                for arm in arms {
                    bind(&arm.pat, scope);
                    go(&arm.body, scope, out);
                    scope.truncate(depth);
                }
            }
            ExprKind::Block(stmts) => {
                for stmt in stmts {
                    match stmt {
                        Stmt::Let { name, value, .. } => {
                            go(value, scope, out);
                            scope.push(name.clone());
                        }
                        Stmt::For { var, iter, body, .. } => {
                            go(iter, scope, out);
                            scope.push(var.clone());
                            go(body, scope, out);
                            scope.pop();
                        }
                        Stmt::Expr(e) => go(e, scope, out),
                    }
                }
            }
            _ => each_child(e, &mut |child| go(child, scope, out)),
        }
        scope.truncate(depth);
    }
    let mut out = Vec::new();
    go(e, &mut bound.iter().map(|name| Rc::from(*name)).collect(), &mut out);
    out
}

/// The constructors an expression builds or takes apart.
pub fn constructors(e: &Expr) -> Vec<String> {
    fn in_pattern(pat: &Pattern, out: &mut Vec<String>) {
        if let PatKind::Ctor { name, args } = &pat.kind {
            out.push(name.clone());
            args.iter().for_each(|p| in_pattern(p, out));
        }
    }
    let mut out = Vec::new();
    walk_expr(e, &mut |e| match &e.kind {
        ExprKind::Ctor { name, .. } => out.push(name.clone()),
        ExprKind::Match { arms, .. } => arms.iter().for_each(|arm| in_pattern(&arm.pat, &mut out)),
        _ => {}
    });
    out
}

impl FnDecl {
    /// The functions this declaration refers to, in its clauses and its body.
    pub fn references(&self) -> Vec<String> {
        let params: Vec<&str> = self.params.iter().map(|p| p.name.as_str()).collect();
        let with_result: Vec<&str> = params.iter().copied().chain(["result"]).collect();
        let mut names: Vec<String> = self.calls.iter().map(|(n, _)| n.clone()).collect();
        names.extend(self.requires.iter().chain(self.body.as_ref()).flat_map(|e| free_names(e, &params)));
        names.extend(self.ensures.iter().flat_map(|e| free_names(e, &with_result)));
        names.extend(self.examples.iter().flat_map(|e| free_names(e, &[])));
        names
    }
}

impl LawDecl {
    /// The functions the law is about.
    pub fn references(&self) -> Vec<String> {
        let params: Vec<&str> = self.params.iter().map(|p| p.name.as_str()).collect();
        let mut names: Vec<String> = Vec::new();
        for name in self.requires.iter().chain([&self.body]).flat_map(|e| free_names(e, &params)) {
            if !names.contains(&name) {
                names.push(name);
            }
        }
        names
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_expr;

    #[test]
    fn free_names_leave_out_what_is_bound_where_it_is_used() {
        let free = |src: &str, bound: &[&str]| free_names(&parse_expr(src).unwrap(), bound);
        assert_eq!(free("f(x) + g(y)", &["x"]), ["f", "g", "y"]);
        assert_eq!(free("map(xs, f => f(g))", &[]), ["map", "xs", "g"]);
        assert_eq!(free("{ let f = g(f); f(1) }", &[]), ["g", "f"]);
        assert_eq!(free("match o { Some(f) => f(a), None => f(b) }", &["o"]), ["a", "f", "b"]);
        assert_eq!(free("x.f(y).g", &["x", "g"]), ["f", "y"]);
    }
}
