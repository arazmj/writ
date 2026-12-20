//! Types and unification.

use crate::ast::TypeExpr;
use std::fmt;

/// Built-in generic type constructors.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Con {
    List,
    Option,
    Result,
    Dict,
    Pair,
}

impl Con {
    pub fn name(self) -> &'static str {
        match self {
            Con::List => "List",
            Con::Option => "Option",
            Con::Result => "Result",
            Con::Dict => "Dict",
            Con::Pair => "Pair",
        }
    }

    pub fn arity(self) -> usize {
        match self {
            Con::List | Con::Option => 1,
            Con::Result | Con::Dict | Con::Pair => 2,
        }
    }

    pub fn from_name(name: &str) -> Option<Con> {
        Some(match name {
            "List" => Con::List,
            "Option" => Con::Option,
            "Result" => Con::Result,
            "Dict" => Con::Dict,
            "Pair" => Con::Pair,
            _ => return None,
        })
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Type {
    Int,
    Float,
    Bool,
    Text,
    Unit,
    App(Con, Vec<Type>),
    /// A record or enum declared in the program, with its type arguments.
    /// Aliases never appear here.
    Named(String, Vec<Type>),
    Fn(Vec<Type>, Box<Type>),
    /// An inference variable.
    Var(u32),
    /// A type parameter in the signature of a built-in.
    Gen(u8),
    /// A type parameter of a declaration, by name. Inside the declaration it
    /// is a type like no other; where the declaration is used, a type takes
    /// its place.
    Param(String),
}

impl Type {
    pub fn list(t: Type) -> Type {
        Type::App(Con::List, vec![t])
    }

    pub fn option(t: Type) -> Type {
        Type::App(Con::Option, vec![t])
    }

    pub fn pair(a: Type, b: Type) -> Type {
        Type::App(Con::Pair, vec![a, b])
    }

    pub fn func(params: Vec<Type>, ret: Type) -> Type {
        Type::Fn(params, Box::new(ret))
    }

    /// A declared type that takes no type arguments.
    pub fn named(name: &str) -> Type {
        Type::Named(name.to_string(), Vec::new())
    }

    pub fn primitive(name: &str) -> Option<Type> {
        Some(match name {
            "Int" => Type::Int,
            "Float" => Type::Float,
            "Bool" => Type::Bool,
            "Text" => Type::Text,
            "Unit" => Type::Unit,
            _ => return None,
        })
    }

    pub fn any(&self, pred: &dyn Fn(&Type) -> bool) -> bool {
        pred(self)
            || match self {
                Type::App(_, args) | Type::Named(_, args) => args.iter().any(|a| a.any(pred)),
                Type::Fn(params, ret) => params.iter().any(|p| p.any(pred)) || ret.any(pred),
                _ => false,
            }
    }

    pub fn contains_fn(&self) -> bool {
        self.any(&|t| matches!(t, Type::Fn(..)))
    }

    /// True when the type has no inference variables or type parameters.
    pub fn is_concrete(&self) -> bool {
        !self.any(&|t| matches!(t, Type::Var(_) | Type::Gen(_)))
    }

    /// The type with each part replaced by what `put` gives for it, where it gives something.
    fn replace(&self, put: &dyn Fn(&Type) -> Option<Type>) -> Type {
        let all = |types: &[Type]| types.iter().map(|t| t.replace(put)).collect();
        match (put(self), self) {
            (Some(other), _) => other,
            (None, Type::App(con, args)) => Type::App(*con, all(args)),
            (None, Type::Named(name, args)) => Type::Named(name.clone(), all(args)),
            (None, Type::Fn(params, ret)) => Type::func(all(params), ret.replace(put)),
            (None, _) => self.clone(),
        }
    }

    /// Replaces the type parameters of a built-in with the given types.
    pub fn subst_gen(&self, with: &[Type]) -> Type {
        self.replace(&|t| match t {
            Type::Gen(i) => with.get(*i as usize).cloned(),
            _ => None,
        })
    }

    /// Replaces the named type parameters of a declaration with the types given for them.
    pub fn instantiate(&self, with: &[(String, Type)]) -> Type {
        self.replace(&|t| match t {
            Type::Param(name) => with.iter().find(|(param, _)| param == name).map(|(_, ty)| ty.clone()),
            _ => None,
        })
    }

    /// The type that generic code is tested at: every type parameter is an Int.
    pub fn grounded(&self) -> Type {
        self.replace(&|t| matches!(t, Type::Param(_)).then_some(Type::Int))
    }

    /// How deeply type constructors nest: `List<List<Int>>` is 2.
    pub fn depth(&self) -> u32 {
        match self {
            Type::App(_, args) => 1 + args.iter().map(Type::depth).max().unwrap_or(0),
            Type::Named(_, args) if !args.is_empty() => 1 + args.iter().map(Type::depth).max().unwrap_or(0),
            Type::Fn(params, ret) => 1 + params.iter().map(Type::depth).max().unwrap_or(0).max(ret.depth()),
            _ => 0,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |f: &mut fmt::Formatter<'_>, items: &[Type]| -> fmt::Result {
            for (i, t) in items.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                write!(f, "{}", t)?;
            }
            Ok(())
        };
        match self {
            Type::Int => f.write_str("Int"),
            Type::Float => f.write_str("Float"),
            Type::Bool => f.write_str("Bool"),
            Type::Text => f.write_str("Text"),
            Type::Unit => f.write_str("Unit"),
            Type::App(con, args) => {
                write!(f, "{}<", con.name())?;
                list(f, args)?;
                f.write_str(">")
            }
            Type::Named(name, args) if args.is_empty() => f.write_str(name),
            Type::Named(name, args) => {
                write!(f, "{}<", name)?;
                list(f, args)?;
                f.write_str(">")
            }
            Type::Fn(params, ret) => {
                f.write_str("(")?;
                list(f, params)?;
                write!(f, ") -> {}", ret)
            }
            Type::Var(_) => f.write_str("_"),
            Type::Gen(i) => write!(f, "{}", (b'A' + *i) as char),
            Type::Param(name) => f.write_str(name),
        }
    }
}

/// The signature of a built-in function; `Gen` types are its type parameters.
#[derive(Clone, Debug, PartialEq)]
pub struct Scheme {
    pub params: Vec<Type>,
    pub ret: Type,
    pub generics: u8,
}

impl Scheme {
    /// Parses a signature such as `(List<A>, (A) -> B) -> List<B>`. Single
    /// upper-case letters are type parameters.
    pub fn parse(sig: &str) -> Scheme {
        let te = crate::parser::parse_type(sig).unwrap_or_else(|d| panic!("bad built-in signature `{}`: {}", sig, d.msg));
        let mut names: Vec<String> = Vec::new();
        let ty = scheme_type(&te, &mut names);
        match ty {
            Type::Fn(params, ret) => Scheme { params, ret: *ret, generics: names.len() as u8 },
            _ => panic!("built-in signature `{}` is not a function type", sig),
        }
    }
}

fn scheme_type(te: &TypeExpr, generics: &mut Vec<String>) -> Type {
    match te {
        TypeExpr::Fn { params, ret, .. } => Type::func(params.iter().map(|p| scheme_type(p, generics)).collect(), scheme_type(ret, generics)),
        TypeExpr::Name { name, args, .. } => {
            if let Some(t) = Type::primitive(name) {
                return t;
            }
            if let Some(con) = Con::from_name(name) {
                assert_eq!(args.len(), con.arity(), "wrong number of type arguments in a built-in signature");
                return Type::App(con, args.iter().map(|a| scheme_type(a, generics)).collect());
            }
            assert!(name.len() == 1, "unknown type `{}` in a built-in signature", name);
            let index = generics.iter().position(|g| g == name).unwrap_or_else(|| {
                generics.push(name.clone());
                generics.len() - 1
            });
            Type::Gen(index as u8)
        }
    }
}

/// A set of bindings for inference variables.
#[derive(Default, Debug)]
pub struct Subst {
    binds: Vec<Option<Type>>,
    trail: Vec<u32>,
}

impl Subst {
    pub fn fresh(&mut self) -> Type {
        self.binds.push(None);
        Type::Var(self.binds.len() as u32 - 1)
    }

    /// Follows variable bindings at the top of the type only.
    pub fn head(&self, t: &Type) -> Type {
        let mut t = t;
        while let Type::Var(v) = t {
            match &self.binds[*v as usize] {
                Some(bound) => t = bound,
                None => break,
            }
        }
        t.clone()
    }

    /// Replaces every bound variable in the type.
    pub fn resolve(&self, t: &Type) -> Type {
        match self.head(t) {
            Type::App(con, args) => Type::App(con, args.iter().map(|a| self.resolve(a)).collect()),
            Type::Named(name, args) => Type::Named(name, args.iter().map(|a| self.resolve(a)).collect()),
            Type::Fn(params, ret) => Type::func(params.iter().map(|p| self.resolve(p)).collect(), self.resolve(&ret)),
            other => other,
        }
    }

    fn occurs(&self, var: u32, t: &Type) -> bool {
        match self.head(t) {
            Type::Var(v) => v == var,
            Type::App(_, args) | Type::Named(_, args) => args.iter().any(|a| self.occurs(var, a)),
            Type::Fn(params, ret) => params.iter().any(|p| self.occurs(var, p)) || self.occurs(var, &ret),
            _ => false,
        }
    }

    /// Makes the two types equal if possible. On failure some variables may
    /// have been bound; callers that need atomicity use `mark` and `rollback`.
    pub fn unify(&mut self, a: &Type, b: &Type) -> bool {
        let a = self.head(a);
        let b = self.head(b);
        match (&a, &b) {
            (Type::Var(x), Type::Var(y)) if x == y => true,
            (Type::Var(x), t) | (t, Type::Var(x)) => {
                if self.occurs(*x, t) {
                    return false;
                }
                self.binds[*x as usize] = Some(t.clone());
                self.trail.push(*x);
                true
            }
            (Type::App(c1, a1), Type::App(c2, a2)) => c1 == c2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| self.unify(x, y)),
            (Type::Named(n1, a1), Type::Named(n2, a2)) => n1 == n2 && a1.len() == a2.len() && a1.iter().zip(a2).all(|(x, y)| self.unify(x, y)),
            (Type::Fn(p1, r1), Type::Fn(p2, r2)) => p1.len() == p2.len() && p1.iter().zip(p2).all(|(x, y)| self.unify(x, y)) && self.unify(r1, r2),
            _ => a == b,
        }
    }

    pub fn mark(&self) -> usize {
        self.trail.len()
    }

    /// Undoes every binding made since `mark`.
    pub fn rollback(&mut self, mark: usize) {
        for var in self.trail.drain(mark..) {
            self.binds[var as usize] = None;
        }
    }

    /// Unifies, leaving no bindings behind on failure.
    pub fn try_unify(&mut self, a: &Type, b: &Type) -> bool {
        let mark = self.mark();
        let ok = self.unify(a, b);
        if !ok {
            self.rollback(mark);
        }
        ok
    }

    /// A copy of the scheme with fresh variables for its type parameters.
    pub fn instantiate(&mut self, scheme: &Scheme) -> (Vec<Type>, Type) {
        let fresh: Vec<Type> = (0..scheme.generics).map(|_| self.fresh()).collect();
        (scheme.params.iter().map(|p| p.subst_gen(&fresh)).collect(), scheme.ret.subst_gen(&fresh))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_and_prints_schemes() {
        let s = Scheme::parse("(List<A>, (A) -> B) -> List<B>");
        assert_eq!(s.generics, 2);
        assert_eq!(s.params[0], Type::list(Type::Gen(0)));
        assert_eq!(Type::func(s.params.clone(), s.ret.clone()).to_string(), "(List<A>, (A) -> B) -> List<B>");
        assert_eq!(Scheme::parse("(Dict<K, V>, K) -> Option<V>").generics, 2);
    }

    #[test]
    fn unifies_through_variables() {
        let mut s = Subst::default();
        let (params, ret) = s.instantiate(&Scheme::parse("(List<A>, (A) -> B) -> List<B>"));
        assert!(s.unify(&params[0], &Type::list(Type::Int)));
        assert!(s.unify(&params[1], &Type::func(vec![Type::Int], Type::Text)));
        assert_eq!(s.resolve(&ret), Type::list(Type::Text));
        assert!(!s.unify(&ret, &Type::list(Type::Bool)));
    }

    #[test]
    fn declared_types_take_arguments_and_parameters_are_replaced() {
        let tree = |of: Type| Type::Named("Tree".to_string(), vec![of]);
        let t = Type::Param("T".to_string());
        assert_eq!(tree(Type::list(t.clone())).to_string(), "Tree<List<T>>");
        assert_eq!(Type::named("Item").to_string(), "Item");
        assert_eq!(tree(t.clone()).instantiate(&[("T".to_string(), Type::Text)]), tree(Type::Text));
        assert_eq!(Type::func(vec![tree(t.clone())], t.clone()).grounded(), Type::func(vec![tree(Type::Int)], Type::Int));
        assert_eq!((tree(tree(Type::Int)).depth(), Type::named("Item").depth()), (2, 0));
        // A parameter is a type like no other: it is itself, and nothing else.
        let mut s = Subst::default();
        assert!(s.unify(&t, &t) && !s.unify(&t, &Type::Int) && !s.unify(&t, &Type::Param("U".to_string())));
        // Arguments unify part by part, and a variable cannot hold itself.
        let a = s.fresh();
        assert!(!s.unify(&a, &tree(a.clone())));
        assert!(s.unify(&tree(a.clone()), &tree(t.clone())) && !s.unify(&tree(a.clone()), &tree(Type::Int)));
        assert_eq!(s.resolve(&tree(a)), tree(t));
    }

    #[test]
    fn rollback_and_occurs_check() {
        let mut s = Subst::default();
        let a = s.fresh();
        assert!(!s.try_unify(&Type::pair(a.clone(), Type::Int), &Type::pair(Type::Text, Type::Bool)));
        assert_eq!(s.resolve(&a), a);
        assert!(!s.unify(&a, &Type::list(a.clone())));
        assert!(s.try_unify(&a, &Type::Int));
        assert_eq!(s.resolve(&a), Type::Int);
    }
}
