//! Name resolution, type checking and effect checking.
//!
//! Checking is the gate every body passes through, whether a person wrote it
//! or the compiler derived it. A body that checks can only compute: it cannot
//! perform an effect its function has not declared, and a derived body can
//! call nothing but built-ins and the functions its header lists.

use crate::ast::*;
use crate::builtins::{self, Builtin};
use crate::diag::{Diag, Span};
use crate::types::{Con, Subst, Type};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct CtorSig {
    pub name: String,
    pub type_name: String,
    /// Position among the constructors of the type.
    pub tag: u32,
    pub fields: Vec<(String, Type)>,
    pub result: Type,
    pub is_record: bool,
    /// The type parameters of its type, which its fields and its result mention.
    pub params: Vec<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeDef {
    /// A record; its constructor has the name of the type.
    Record,
    Enum {
        ctors: Vec<String>,
    },
}

#[derive(Clone, Debug)]
pub struct FnSig {
    pub name: String,
    /// Its type parameters, which the types of its parameters and result mention.
    pub generics: Vec<String>,
    pub params: Vec<(String, Type)>,
    pub ret: Type,
    pub effects: Vec<String>,
    pub derived: bool,
    pub calls: Vec<String>,
}

impl FnSig {
    /// The parameters as generic code is tested: every type parameter is an Int.
    pub fn grounded(&self) -> Vec<(String, Type)> {
        self.params.iter().map(|(name, ty)| (name.clone(), ty.grounded())).collect()
    }
}

#[derive(Clone, Debug)]
pub struct LawSig {
    pub name: String,
    pub params: Vec<(String, Type)>,
}

/// The declarations of a module, resolved.
#[derive(Clone, Debug, Default)]
pub struct ModuleEnv {
    pub types: BTreeMap<String, TypeDef>,
    /// The type parameters of each record and enum, by the name of the type.
    pub type_params: BTreeMap<String, Vec<String>>,
    pub aliases: BTreeMap<String, Type>,
    pub ctors: BTreeMap<String, CtorSig>,
    pub fns: BTreeMap<String, FnSig>,
    pub laws: BTreeMap<String, LawSig>,
    /// Nesting depth of the smallest value of each declared type that takes
    /// no type arguments. With arguments, the depth depends on them.
    pub depths: BTreeMap<String, u32>,
    /// The declared types whose values hold a function whatever their type
    /// arguments are.
    pub fn_holders: BTreeSet<String>,
    /// The file that declares each function, type and alias, as an index
    /// into the files of the program.
    pub home: BTreeMap<String, usize>,
    /// For each file, the names it imports.
    pub imports: Vec<BTreeSet<String>>,
}

/// The names some code uses, and where: the functions, types and aliases
/// that a file has to declare or import.
type Seen = Vec<(String, Span)>;

fn type_names(te: &TypeExpr, out: &mut Seen) {
    match te {
        TypeExpr::Name { name, args, span } => {
            out.push((name.clone(), *span));
            args.iter().for_each(|arg| type_names(arg, out));
        }
        TypeExpr::Fn { params, ret, .. } => params.iter().chain([&**ret]).for_each(|t| type_names(t, out)),
    }
}

/// The names that the headers of the declarations use: the types of fields,
/// parameters and results, and the functions listed in `calls`.
fn header_names(module: &Module) -> Seen {
    let mut seen = Seen::new();
    for decl in &module.decls {
        let (types, params): (Vec<&TypeExpr>, &[Param]) = match decl {
            Decl::Type(t) => match &t.body {
                TypeBody::Record(fields) => (fields.iter().map(|f| &f.ty).collect(), &[]),
                TypeBody::Enum(variants) => (variants.iter().flat_map(|v| &v.fields).map(|f| &f.ty).collect(), &[]),
                TypeBody::Alias(te) => (vec![te], &[]),
            },
            Decl::Fn(f) => {
                seen.extend(f.calls.iter().cloned());
                (f.ret.iter().collect(), &f.params)
            }
            Decl::Law(l) => (Vec::new(), &l.params),
            Decl::Import(_) => continue,
        };
        types.into_iter().chain(params.iter().map(|p| &p.ty)).for_each(|te| type_names(te, &mut seen));
    }
    seen
}

/// The complaint about a name that is declared a second time, in the same
/// file or in another file of the program. `first` is the earlier declaration.
fn twice(module: &Module, what: &str, name: &str, span: Span, first: Span) -> Diag {
    let there = module.file_of(first);
    if there == module.file_of(span) {
        return Diag::new(span, format!("{} `{}` is declared twice", what, name));
    }
    let d = Diag::new(span, format!("{} `{}` is also declared in {}", what, name, module.files[there].path));
    match name {
        "main" => d.note("a file with a `main` is a program of its own; import from files that have none"),
        _ => d.note("the files of a program share their names; rename one of the two"),
    }
}

/// A file may use the names it declares and the names it imports, and it
/// imports only names it uses.
fn check_imports(module: &Module, env: &ModuleEnv, seen: &Seen, errors: &mut Vec<Diag>) {
    // Code that does not check may not have got as far as the names it uses.
    let sound = errors.is_empty();
    let mut used: BTreeSet<(usize, &str)> = BTreeSet::new();
    let mut missing: BTreeSet<(usize, &str)> = BTreeSet::new();
    for (name, span) in seen {
        let (Some(home), file) = (env.home.get(name), module.file_of(*span)) else { continue };
        if *home == file {
            continue;
        }
        if env.imports[file].contains(name) {
            used.insert((file, name));
        } else if missing.insert((file, name)) {
            let d = Diag::new(*span, format!("`{}` is not imported here", name));
            errors.push(match module.imports().find(|import| module.file_of(import.span) == file && import.target == *home) {
                Some(import) => d.note(format!("add it to the names imported from {}", crate::printer::text_literal(&import.path))),
                None => d.note(format!("it is declared in {}; import it from there", module.files[*home].path)),
            });
        }
    }
    for import in module.imports().filter(|_| sound) {
        let file = module.file_of(import.span);
        for (name, span) in import.names.iter().filter(|(name, _)| !used.contains(&(file, name.as_str()))) {
            errors.push(Diag::new(*span, format!("`{}` is imported but never used", name)));
        }
    }
}

impl ModuleEnv {
    fn with_builtins() -> ModuleEnv {
        let mut env = ModuleEnv::default();
        let (a, b) = (Type::Param("A".to_string()), Type::Param("B".to_string()));
        let mut add = |name: &str, type_name: &str, tag: u32, fields: Vec<(&str, Type)>, result: Type, params: &[&str]| {
            let fields = fields.into_iter().map(|(n, t)| (n.to_string(), t)).collect();
            let params = params.iter().map(|p| p.to_string()).collect();
            env.ctors.insert(name.to_string(), CtorSig { name: name.to_string(), type_name: type_name.to_string(), tag, fields, result, is_record: false, params });
        };
        add("None", "Option", 0, vec![], Type::option(a.clone()), &["A"]);
        add("Some", "Option", 1, vec![("value", a.clone())], Type::option(a.clone()), &["A"]);
        add("Ok", "Result", 0, vec![("value", a.clone())], Type::App(Con::Result, vec![a.clone(), b.clone()]), &["A", "B"]);
        add("Err", "Result", 1, vec![("error", b.clone())], Type::App(Con::Result, vec![a.clone(), b.clone()]), &["A", "B"]);
        add("Pair", "Pair", 0, vec![("first", a.clone()), ("second", b.clone())], Type::pair(a, b), &["A", "B"]);
        env
    }

    /// The type that `te` stands for. `params` are the type parameters of the
    /// declaration it is written in.
    pub fn resolve_type(&self, te: &TypeExpr, params: &[String]) -> Result<Type, Diag> {
        match te {
            TypeExpr::Fn { params: takes, ret, .. } => {
                let takes = takes.iter().map(|p| self.resolve_type(p, params)).collect::<Result<Vec<_>, _>>()?;
                Ok(Type::func(takes, self.resolve_type(ret, params)?))
            }
            TypeExpr::Name { name, args, span } => {
                // Built-in and declared types take as many type arguments as they have parameters.
                let takes = Con::from_name(name).map(Con::arity).or_else(|| self.type_params.get(name).map(Vec::len));
                if let Some(takes) = takes.filter(|takes| *takes != args.len()) {
                    if takes == 0 {
                        return Err(Diag::new(*span, format!("`{}` does not take type arguments", name)));
                    }
                    // As in `List<Int>`, or `Dict<Text, Int>`.
                    let example = [vec!["Text"; (takes > 1) as usize], vec!["Int"; takes - (takes > 1) as usize]].concat().join(", ");
                    return Err(Diag::new(*span, format!("`{}` takes {} type argument{}, as in `{}<{}>`", name, takes, if takes == 1 { "" } else { "s" }, name, example)));
                }
                if takes.is_some() {
                    let args = args.iter().map(|a| self.resolve_type(a, params)).collect::<Result<Vec<_>, _>>()?;
                    let ty = match Con::from_name(name) {
                        Some(con) => Type::App(con, args),
                        None => Type::Named(name.clone(), args),
                    };
                    // What looks into the arguments of a declared type goes no deeper than this.
                    if matches!(ty, Type::Named(..)) && ty.depth() > MAX_TYPE_DEPTH {
                        return Err(Diag::new(*span, format!("this type nests more than {} levels deep", MAX_TYPE_DEPTH)));
                    }
                    return Ok(ty);
                }
                let known = params.contains(name) || Type::primitive(name).is_some() || self.aliases.contains_key(name);
                if known && !args.is_empty() {
                    return Err(Diag::new(*span, format!("`{}` does not take type arguments", name)));
                }
                if params.contains(name) {
                    return Ok(Type::Param(name.clone()));
                }
                if let Some(t) = Type::primitive(name) {
                    return Ok(t);
                }
                if let Some(t) = self.aliases.get(name) {
                    return Ok(t.clone());
                }
                let d = Diag::new(*span, format!("unknown type `{}`", name));
                Err(match name.as_str() {
                    "String" | "Str" | "Char" => d.note("the text type is `Text`"),
                    "Integer" | "Number" | "Long" | "I64" | "I32" => d.note("the integer type is `Int`"),
                    "Double" | "F64" | "F32" | "Real" => d.note("the floating-point type is `Float`"),
                    "Boolean" => d.note("the boolean type is `Bool`"),
                    "Array" | "Vec" | "Seq" => d.note("the list type is `List<T>`"),
                    "Map" | "HashMap" | "Dictionary" => d.note("the dictionary type is `Dict<K, V>`"),
                    "Maybe" | "Optional" => d.note("the optional type is `Option<T>`"),
                    "Void" | "Nothing" => d.note("the empty type is `Unit`"),
                    "Tuple" => d.note("use `Pair<A, B>` or a record type"),
                    _ => d,
                })
            }
        }
    }

    /// The constructors of a type, in declaration order.
    pub fn ctors_of(&self, ty: &Type) -> Vec<&CtorSig> {
        let names: Vec<&str> = match ty {
            Type::Named(name, _) => match self.types.get(name) {
                Some(TypeDef::Record) => vec![name.as_str()],
                Some(TypeDef::Enum { ctors }) => ctors.iter().map(String::as_str).collect(),
                None => vec![],
            },
            Type::App(Con::Option, _) => vec!["None", "Some"],
            Type::App(Con::Result, _) => vec!["Ok", "Err"],
            Type::App(Con::Pair, _) => vec!["Pair"],
            _ => vec![],
        };
        names.into_iter().filter_map(|n| self.ctors.get(n)).collect()
    }

    /// The fields of a constructor when it builds a value of the type `ty`:
    /// the type arguments of `ty` take the place of the type's parameters.
    pub fn ctor_fields(&self, ctor: &CtorSig, ty: &Type) -> Vec<(String, Type)> {
        let args: &[Type] = match ty {
            Type::App(_, args) | Type::Named(_, args) => args,
            _ => &[],
        };
        let with: Vec<(String, Type)> = ctor.params.iter().cloned().zip(args.iter().cloned()).collect();
        ctor.fields.iter().map(|(n, t)| (n.clone(), t.instantiate(&with))).collect()
    }

    /// The fields that `.name` can read from a value of this type: records and pairs.
    pub fn fields_of(&self, ty: &Type) -> Vec<(String, Type)> {
        match ty {
            Type::Named(name, _) if self.types.get(name) == Some(&TypeDef::Record) => self.ctor_fields(&self.ctors[name], ty),
            Type::App(Con::Pair, _) => self.ctor_fields(&self.ctors["Pair"], ty),
            _ => Vec::new(),
        }
    }

    /// Nesting depth of the smallest value of a type; `None` if it has no values.
    pub fn min_depth(&self, ty: &Type) -> Option<u32> {
        self.depth_within(ty, &mut Vec::new())
    }

    /// Nesting depth of the smallest value the constructor can build for the type `ty`.
    pub fn ctor_depth(&self, ctor: &CtorSig, ty: &Type) -> Option<u32> {
        self.ctor_depth_within(ctor, ty, &mut Vec::new())
    }

    fn ctor_depth_within(&self, ctor: &CtorSig, ty: &Type, inside: &mut Vec<Type>) -> Option<u32> {
        let depths = self.ctor_fields(ctor, ty).iter().map(|(_, ft)| self.depth_within(ft, inside)).collect::<Option<Vec<_>>>()?;
        Some(1 + depths.into_iter().max().unwrap_or(0))
    }

    /// `inside` lists the types with type arguments that the value being measured is part of.
    fn depth_within(&self, ty: &Type, inside: &mut Vec<Type>) -> Option<u32> {
        match ty {
            // Worked out once, when the types are declared.
            Type::Named(name, args) if args.is_empty() => self.depths.get(name).copied(),
            // With type arguments the depth depends on them, and is worked out
            // each time. The smallest value of a type holds no other value of
            // that type, so a type that comes round again leads nowhere; and a
            // type that grows as it holds itself is followed only so far.
            Type::Named(..) if inside.contains(ty) || ty.depth() > MAX_TYPE_DEPTH => None,
            Type::Named(..) => {
                inside.push(ty.clone());
                let best = self.ctors_of(ty).iter().filter_map(|c| self.ctor_depth_within(c, ty, inside)).min();
                inside.pop();
                best
            }
            Type::App(Con::Pair, args) => Some(1 + args.iter().map(|a| self.depth_within(a, inside)).collect::<Option<Vec<_>>>()?.into_iter().max().unwrap_or(0)),
            Type::App(Con::Result, args) => args.iter().filter_map(|a| self.depth_within(a, inside)).min().map(|d| d + 1),
            // Lists, options and dictionaries can be empty, and a type parameter stands for a type that has values.
            _ => Some(0),
        }
    }

    /// True when values of the type can contain a function. A function among
    /// the arguments of a declared type counts, whether or not the type has
    /// a field for it.
    pub fn holds_fn(&self, ty: &Type) -> bool {
        ty.any(&|t| match t {
            Type::Fn(..) => true,
            Type::Named(name, _) => self.fn_holders.contains(name),
            _ => false,
        })
    }

    /// The names of the declared types that values of `roots` can contain,
    /// the roots included.
    pub fn reachable_types(&self, roots: &[Type]) -> BTreeSet<String> {
        let mut seen = BTreeSet::new();
        let mut todo: Vec<Type> = roots.to_vec();
        while let Some(t) = todo.pop() {
            match &t {
                Type::Named(name, args) => {
                    todo.extend(args.iter().cloned());
                    if seen.insert(name.clone()) {
                        for ctor in self.ctors_of(&t) {
                            todo.extend(ctor.fields.iter().map(|(_, ft)| ft.clone()));
                        }
                    }
                }
                Type::App(_, args) => todo.extend(args.iter().cloned()),
                Type::Fn(params, ret) => {
                    todo.extend(params.iter().cloned());
                    todo.push((**ret).clone());
                }
                _ => {}
            }
        }
        seen
    }

    /// The same types, each with the type arguments it has there. A type that
    /// holds itself with ever larger arguments has no end of these, so they
    /// are followed only so far: this is for looking around, not for deciding.
    pub fn reachable(&self, roots: &[Type]) -> BTreeSet<Type> {
        let mut seen = BTreeSet::new();
        let mut todo: Vec<Type> = roots.to_vec();
        while let Some(t) = todo.pop() {
            match &t {
                Type::Named(_, args) => {
                    todo.extend(args.iter().cloned());
                    if t.depth() <= MAX_TYPE_DEPTH && seen.insert(t.clone()) {
                        for ctor in self.ctors_of(&t) {
                            todo.extend(self.ctor_fields(ctor, &t).into_iter().map(|(_, ft)| ft));
                        }
                    }
                }
                Type::App(_, args) => todo.extend(args.iter().cloned()),
                Type::Fn(params, ret) => {
                    todo.extend(params.iter().cloned());
                    todo.push((**ret).clone());
                }
                _ => {}
            }
        }
        seen
    }
}

/// How deep a declared type and its type arguments may nest.
pub(crate) const MAX_TYPE_DEPTH: u32 = 16;

/// The type parameters of a declaration, by name. A parameter cannot have
/// the name of a type: `T` then means one thing wherever it is read.
fn type_params(env: &ModuleEnv, params: &[(String, Span)], errors: &mut Vec<Diag>) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for (name, span) in params {
        if Type::primitive(name).is_some() || Con::from_name(name).is_some() || env.type_params.contains_key(name) || env.aliases.contains_key(name) {
            errors.push(Diag::new(*span, format!("`{}` is a type, so a type parameter needs another name", name)));
        } else if names.contains(name) {
            errors.push(Diag::new(*span, format!("type parameter `{}` is declared twice", name)));
        } else {
            names.push(name.clone());
        }
    }
    names
}

/// Checks a whole module. On success the module's integer literals have been
/// given their final types and the returned environment describes it.
pub fn check_module(module: &mut Module) -> Result<ModuleEnv, Vec<Diag>> {
    let mut errors = Vec::new();
    let env = declare(module, &mut errors);
    // Bodies are only checked against declarations that are themselves sound.
    if errors.is_empty() {
        let mut seen = header_names(module);
        for decl in &mut module.decls {
            match decl {
                Decl::Fn(f) => check_fn(&env, f, &mut errors, &mut seen),
                Decl::Law(l) => check_law(&env, l, &mut errors, &mut seen),
                Decl::Type(_) | Decl::Import(_) => {}
            }
        }
        check_imports(module, &env, &seen, &mut errors);
    }
    if errors.is_empty() {
        Ok(env)
    } else {
        errors.sort_by_key(|d| d.span.start);
        Err(errors)
    }
}

fn declare(module: &Module, errors: &mut Vec<Diag>) -> ModuleEnv {
    let mut env = ModuleEnv::with_builtins();

    // Type names first, so that types can refer to each other in any order.
    let mut aliases: Vec<&TypeDecl> = Vec::new();
    for t in module.types() {
        if Type::primitive(&t.name).is_some() || Con::from_name(&t.name).is_some() {
            errors.push(Diag::new(t.name_span, format!("`{}` is a built-in type", t.name)));
        } else if let Some(first) = module.types().find(|first| first.name == t.name).filter(|first| first.name_span != t.name_span) {
            errors.push(twice(module, "type", &t.name, t.name_span, first.name_span));
        } else {
            env.home.insert(t.name.clone(), module.file_of(t.name_span));
            match (&t.body, t.params.first()) {
                (TypeBody::Record(_), _) => {
                    env.types.insert(t.name.clone(), TypeDef::Record);
                }
                (TypeBody::Enum(variants), _) => {
                    env.types.insert(t.name.clone(), TypeDef::Enum { ctors: variants.iter().map(|v| v.name.clone()).collect() });
                }
                (TypeBody::Alias(_), None) => aliases.push(t),
                (TypeBody::Alias(_), Some((_, span))) => {
                    errors.push(
                        Diag::new(*span, format!("`{}` is a name for another type, and such a name takes no type parameters", t.name))
                            .note("declare a record or an enum, or write the type out where it is used"),
                    );
                }
            }
            if !matches!(t.body, TypeBody::Alias(_)) {
                env.type_params.insert(t.name.clone(), t.params.iter().map(|(name, _)| name.clone()).collect());
            }
        }
    }

    // Aliases may refer to aliases declared later; resolve until nothing changes.
    loop {
        let before = aliases.len();
        aliases.retain(|t| {
            let TypeBody::Alias(te) = &t.body else { return false };
            match env.resolve_type(te, &[]) {
                Ok(ty) => {
                    env.aliases.insert(t.name.clone(), ty);
                    false
                }
                Err(_) => true,
            }
        });
        if aliases.len() == before {
            break;
        }
    }
    for t in &aliases {
        let TypeBody::Alias(te) = &t.body else { continue };
        let Err(d) = env.resolve_type(te, &[]) else { continue };
        let cyclic = aliases.iter().any(|a| d.msg == format!("unknown type `{}`", a.name));
        errors.push(if cyclic { Diag::new(t.name_span, format!("type alias `{}` is defined in terms of itself", t.name)) } else { d });
    }

    // Constructors.
    let resolve_fields = |env: &ModuleEnv, fields: &[FieldDecl], params: &[String], errors: &mut Vec<Diag>| -> Vec<(String, Type)> {
        let mut out: Vec<(String, Type)> = Vec::new();
        for f in fields {
            if out.iter().any(|(n, _)| *n == f.name) {
                errors.push(Diag::new(f.span, format!("field `{}` is declared twice", f.name)));
                continue;
            }
            match env.resolve_type(&f.ty, params) {
                Ok(t) => out.push((f.name.clone(), t)),
                Err(d) => errors.push(d),
            }
        }
        out
    };
    for t in module.types() {
        if !env.types.contains_key(&t.name) {
            continue;
        }
        let params = type_params(&env, &t.params, errors);
        let result = Type::Named(t.name.clone(), params.iter().cloned().map(Type::Param).collect());
        let add = |env: &mut ModuleEnv, name: &str, span: Span, tag: u32, fields: Vec<(String, Type)>, is_record: bool, errors: &mut Vec<Diag>| {
            let clash = env.ctors.contains_key(name) || (name != t.name && env.types.get(name) == Some(&TypeDef::Record));
            if clash {
                errors.push(Diag::new(span, format!("constructor `{}` is already defined", name)));
            } else {
                let sig = CtorSig { name: name.to_string(), type_name: t.name.clone(), tag, fields, result: result.clone(), is_record, params: params.clone() };
                env.ctors.insert(name.to_string(), sig);
            }
        };
        match &t.body {
            TypeBody::Record(fields) => {
                let fields = resolve_fields(&env, fields, &params, errors);
                add(&mut env, &t.name, t.name_span, 0, fields, true, errors);
            }
            TypeBody::Enum(variants) => {
                for (tag, v) in variants.iter().enumerate() {
                    let fields = resolve_fields(&env, &v.fields, &params, errors);
                    add(&mut env, &v.name, v.span, tag as u32, fields, false, errors);
                }
            }
            TypeBody::Alias(_) => {}
        }
    }
    // The types whose values hold a function: round and round until none is added.
    loop {
        let holds = |c: &&CtorSig| !env.fn_holders.contains(&c.type_name) && c.fields.iter().any(|(_, ft)| env.holds_fn(ft));
        let found: Vec<String> = env.ctors.values().filter(holds).map(|c| c.type_name.clone()).collect();
        if found.is_empty() {
            break;
        }
        env.fn_holders.extend(found);
    }
    if errors.is_empty() {
        compute_depths(&mut env);
        for t in module.types() {
            // The type as it is written in its own declaration: its parameters stand for types that have values.
            let Some(params) = env.type_params.get(&t.name) else { continue };
            let own = Type::Named(t.name.clone(), params.iter().cloned().map(Type::Param).collect());
            if env.min_depth(&own).is_none() {
                errors.push(
                    Diag::new(t.name_span, format!("type `{}` has no values: every way to build one needs another `{}`", t.name, t.name))
                        .note("give it a case that does not contain itself, or wrap the self-reference in `Option` or `List`"),
                );
            }
        }
    }

    // Function and law signatures.
    let resolve_params = |env: &ModuleEnv, params: &[Param], generics: &[String], errors: &mut Vec<Diag>| -> Vec<(String, Type)> {
        let mut out: Vec<(String, Type)> = Vec::new();
        for p in params {
            if out.iter().any(|(n, _)| *n == p.name) {
                errors.push(Diag::new(p.span, format!("parameter `{}` is declared twice", p.name)));
            }
            match env.resolve_type(&p.ty, generics) {
                Ok(t) => out.push((p.name.clone(), t)),
                Err(d) => errors.push(d),
            }
        }
        out
    };
    for f in module.fns() {
        if builtins::lookup(&f.name).is_some() {
            errors.push(Diag::new(f.name_span, format!("`{}` is a built-in function; choose another name", f.name)));
            continue;
        }
        if let Some(first) = module.find_fn(&f.name).filter(|first| first.name_span != f.name_span) {
            errors.push(twice(module, "function", &f.name, f.name_span, first.name_span));
            continue;
        }
        let generics = type_params(&env, &f.generics, errors);
        let params = resolve_params(&env, &f.params, &generics, errors);
        if let Some(p) = f.params.iter().find(|p| p.name == "result") {
            errors.push(Diag::new(p.span, "a parameter cannot be named `result`").note("`result` names the return value inside `ensures`"));
        }
        let ret = match &f.ret {
            Some(te) => env.resolve_type(te, &generics).unwrap_or_else(|d| {
                errors.push(d);
                Type::Unit
            }),
            None => Type::Unit,
        };
        let mut effects: Vec<String> = Vec::new();
        for (name, span) in &f.uses {
            if !builtins::EFFECTS.contains(&name.as_str()) {
                errors.push(Diag::new(*span, format!("unknown effect `{}`", name)).note(format!("the effects are: {}", builtins::EFFECTS.join(", "))));
            } else if !effects.contains(name) {
                effects.push(name.clone());
            }
        }
        effects.sort();
        if f.is_derived() {
            if let Some((_, span)) = f.uses.first() {
                errors.push(
                    Diag::new(*span, format!("`{}` has no body, so it must be pure", f.name)).note("the compiler derives pure functions only; write the body of a function that performs effects"),
                );
            }
            if f.examples.is_empty() && f.ensures.is_empty() {
                errors.push(Diag::new(f.name_span, format!("`{}` has no body and nothing to check one against", f.name)).note("add at least one `example` or `ensures` clause, or write the body"));
            }
            if ret == Type::Unit {
                errors.push(Diag::new(f.name_span, format!("`{}` has no body and returns nothing, so there is nothing to derive", f.name)));
            }
            if params.iter().map(|(_, t)| t).chain([&ret]).any(|t| env.holds_fn(t)) {
                errors.push(
                    Diag::new(f.name_span, format!("`{}` has no body, but it takes or returns a function", f.name))
                        .note("functions cannot be generated or compared, so a derived body could not be checked; write the body"),
                );
            }
        } else if let Some((_, span)) = f.calls.first() {
            errors.push(Diag::new(*span, format!("`calls` lists what a derived body may call, but `{}` has a written body", f.name)));
        }
        if f.name == "main" && (!f.params.is_empty() || !generics.is_empty() || ret != Type::Unit || f.is_derived()) {
            errors.push(Diag::new(f.name_span, "`main` takes no parameters, returns nothing and has a written body"));
        }
        let calls = f.calls.iter().map(|(n, _)| n.clone()).collect();
        env.home.insert(f.name.clone(), module.file_of(f.name_span));
        env.fns.insert(f.name.clone(), FnSig { name: f.name.clone(), generics, params, ret, effects, derived: f.is_derived(), calls });
    }
    for f in module.fns() {
        for (callee, span) in &f.calls {
            match env.fns.get(callee) {
                Some(sig) if !sig.effects.is_empty() => {
                    errors.push(Diag::new(*span, format!("`{}` performs effects; a derived body may call only pure functions", callee)));
                }
                Some(_) => {}
                None if builtins::lookup(callee).is_some() => {
                    errors.push(Diag::new(*span, format!("`{}` is built in and always available; remove it from `calls`", callee)));
                }
                None => errors.push(Diag::new(*span, format!("unknown function `{}`", callee))),
            }
        }
    }
    for l in module.laws() {
        if let Some(first) = module.laws().find(|first| first.name == l.name).filter(|first| first.name_span != l.name_span) {
            errors.push(twice(module, "law", &l.name, l.name_span, first.name_span));
            continue;
        }
        let params = resolve_params(&env, &l.params, &[], errors);
        env.laws.insert(l.name.clone(), LawSig { name: l.name.clone(), params });
    }

    // A name is imported from the file that declares it.
    env.imports = vec![BTreeSet::new(); module.files.len().max(1)];
    for import in module.imports() {
        for (name, span) in &import.names {
            if env.home.get(name) == Some(&import.target) {
                if !env.imports[module.file_of(import.span)].insert(name.clone()) {
                    errors.push(Diag::new(*span, format!("`{}` is imported twice", name)));
                }
                continue;
            }
            let d = Diag::new(*span, format!("`{}` is not declared in {}", name, module.files[import.target].path));
            let case_of = env.ctors.get(name).map(|ctor| &ctor.type_name).filter(|ty| env.home.get(*ty) == Some(&import.target));
            errors.push(match (case_of, env.home.get(name)) {
                (Some(ty), _) => d.note(format!("it is a case of `{}`; import `{}`, and its cases come with it", ty, ty)),
                (None, Some(home)) => d.note(format!("it is declared in {}", module.files[*home].path)),
                (None, None) if module.laws().any(|law| law.name == *name) => d.note("laws are not imported; a law is checked wherever it is declared"),
                (None, None) => d,
            });
        }
    }
    env
}

/// Computes, for every declared type that takes no type arguments and has
/// finite values, the nesting depth of its smallest value. Such a type that
/// is left out has no values at all.
fn compute_depths(env: &mut ModuleEnv) {
    loop {
        let mut changed = false;
        for name in env.type_params.iter().filter(|(_, params)| params.is_empty()).map(|(name, _)| name) {
            let ty = Type::named(name);
            let best = env.ctors_of(&ty).iter().filter_map(|c| env.ctor_depth(c, &ty)).min();
            if let Some(d) = best {
                if env.depths.get(name).is_none_or(|old| d < *old) {
                    env.depths.insert(name.clone(), d);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn check_fn(env: &ModuleEnv, f: &mut FnDecl, errors: &mut Vec<Diag>, seen: &mut Seen) {
    let sig = &env.fns[&f.name];
    let params: Vec<(Rc<str>, Type)> = sig.params.iter().map(|(n, t)| (Rc::from(n.as_str()), t.clone())).collect();
    for e in &mut f.requires {
        check_clause(env, &sig.generics, &params, e, "a `requires` clause", errors, seen);
    }
    let mut with_result = params.clone();
    with_result.push((Rc::from("result"), sig.ret.clone()));
    for e in &mut f.ensures {
        check_clause(env, &sig.generics, &with_result, e, "an `ensures` clause", errors, seen);
    }
    for e in &mut f.examples {
        // An example stands outside the function: it calls it at types of its own.
        check_clause(env, &[], &[], e, "an `example`", errors, seen);
        if !free_names(e, &[]).contains(&f.name) {
            errors.push(Diag::new(e.span, format!("this example never calls `{}`", f.name)));
        }
    }
    if let Some(body) = &mut f.body {
        let mut checked = check_body(env, sig, body, None);
        seen.append(&mut checked.seen);
        errors.extend(checked.errors);
        for (effect, span) in &checked.effects {
            if !sig.effects.contains(effect) {
                errors.push(Diag::new(*span, format!("`{}` performs the `{}` effect but does not declare it", f.name, effect)).note(format!("add `uses {}` after the signature", effect)));
            }
        }
        for (effect, span) in &f.uses {
            if builtins::EFFECTS.contains(&effect.as_str()) && !checked.effects.contains_key(effect) {
                errors.push(Diag::new(*span, format!("`{}` declares `uses {}` but never performs it", f.name, effect)));
            }
        }
    }
}

fn check_law(env: &ModuleEnv, law: &mut LawDecl, errors: &mut Vec<Diag>, seen: &mut Seen) {
    let params: Vec<(Rc<str>, Type)> = env.laws[&law.name].params.iter().map(|(n, t)| (Rc::from(n.as_str()), t.clone())).collect();
    for e in &mut law.requires {
        check_clause(env, &[], &params, e, "a `requires` clause", errors, seen);
    }
    check_clause(env, &[], &params, &mut law.body, "a law", errors, seen);
}

/// Checks a clause, which must be a Bool. `generics` are the type parameters
/// in scope and `scope` the names.
fn check_clause(env: &ModuleEnv, generics: &[String], scope: &[(Rc<str>, Type)], e: &mut Expr, what: &'static str, errors: &mut Vec<Diag>, seen: &mut Seen) {
    let mut cx = Cx::new(env);
    cx.generics = generics.to_vec();
    cx.pure_context = Some(what);
    cx.scope = scope.to_vec();
    let t = cx.infer(e, Some(&Type::Bool));
    if !cx.subst.try_unify(&t, &Type::Bool) {
        let found = cx.show(&t);
        cx.errors.push(Diag::new(tail_span(e), format!("{} must be a Bool, but this is `{}`", what, found)));
    }
    cx.finish();
    errors.extend(cx.errors);
    seen.append(&mut cx.seen);
}

pub struct BodyCheck {
    pub errors: Vec<Diag>,
    /// Effects the body performs, with where each is first performed.
    pub effects: BTreeMap<String, Span>,
    /// The declared names the body uses. A written body must find them in
    /// its file or among its imports; a derived body names what it needs.
    seen: Seen,
}

/// Checks a function body against its signature. With `allowed`, the body is
/// held to the rules for derived bodies: it must be pure and may call only
/// built-ins and the listed functions.
pub fn check_body(env: &ModuleEnv, sig: &FnSig, body: &mut Expr, allowed: Option<&BTreeSet<String>>) -> BodyCheck {
    let mut cx = Cx::new(env);
    cx.generics = sig.generics.clone();
    cx.allowed = allowed;
    if allowed.is_some() {
        cx.pure_context = Some("a derived body");
    }
    cx.scope = sig.params.iter().map(|(n, t)| (Rc::from(n.as_str()), t.clone())).collect();
    let t = cx.infer(body, Some(&sig.ret));
    if !cx.subst.try_unify(&t, &sig.ret) {
        let found = cx.subst.resolve(&t);
        let d = Diag::new(tail_span(body), format!("`{}` returns `{}`, but its body produces `{}`", sig.name, sig.ret, found));
        cx.errors.push(with_hint(d, &sig.ret, &found));
    }
    cx.finish();
    BodyCheck { errors: cx.errors, effects: cx.effects, seen: cx.seen }
}

/// Checks a standalone pure expression, as `writ eval` does.
pub fn check_expr(env: &ModuleEnv, e: &mut Expr) -> Result<Type, Vec<Diag>> {
    let mut cx = Cx::new(env);
    cx.pure_context = Some("an evaluated expression");
    let t = cx.infer(e, None);
    cx.finish();
    if cx.errors.is_empty() {
        Ok(cx.subst.resolve(&t))
    } else {
        Err(cx.errors)
    }
}

/// Adds advice for the type mismatches that have an obvious fix.
fn with_hint(d: Diag, want: &Type, found: &Type) -> Diag {
    match (want, found) {
        (Type::Float, Type::Int) => d.note("convert with `to_float(…)`"),
        (Type::Int, Type::Float) => d.note("convert with `round(…)`, `floor(…)`, `ceil(…)` or `trunc(…)`"),
        (Type::Text, Type::Int | Type::Float | Type::Bool) => d.note("convert with `to_text(…)`"),
        (_, Type::App(Con::Option, inner)) if inner[0] == *want => d.note("this is an Option: use `unwrap_or(…, default)` or `match`"),
        (Type::App(Con::Option, inner), _) if inner[0] == *found => d.note("wrap the value: `Some(…)`"),
        _ => d,
    }
}

/// Where the value of an expression comes from: the last expression of a block.
fn tail_span(e: &Expr) -> Span {
    match &e.kind {
        ExprKind::Block(stmts) => match stmts.last() {
            Some(Stmt::Expr(last)) => tail_span(last),
            _ => e.span,
        },
        _ => e.span,
    }
}

#[derive(Clone, Copy)]
enum Class {
    /// Int or Float.
    Num,
    /// Int, Float, Text or a list.
    Add,
    /// Int, Float or Text.
    Ord,
    /// Anything without functions inside.
    Eq,
}

struct Cx<'a> {
    env: &'a ModuleEnv,
    subst: Subst,
    scope: Vec<(Rc<str>, Type)>,
    errors: Vec<Diag>,
    allowed: Option<&'a BTreeSet<String>>,
    /// Names the context when effects are forbidden outright.
    pure_context: Option<&'static str>,
    lambda_depth: u32,
    effects: BTreeMap<String, Span>,
    pending: Vec<(Type, Class, Span)>,
    seen: Seen,
    /// The type parameters of the function whose code this is.
    generics: Vec<String>,
}

impl<'a> Cx<'a> {
    fn new(env: &'a ModuleEnv) -> Cx<'a> {
        Cx {
            env,
            subst: Subst::default(),
            scope: Vec::new(),
            errors: Vec::new(),
            allowed: None,
            pure_context: None,
            lambda_depth: 0,
            effects: BTreeMap::new(),
            pending: Vec::new(),
            seen: Seen::new(),
            generics: Vec::new(),
        }
    }

    fn err(&mut self, d: Diag) -> Type {
        self.errors.push(d);
        self.subst.fresh()
    }

    fn show(&self, t: &Type) -> String {
        self.subst.resolve(t).to_string()
    }

    fn local(&self, name: &str) -> Option<Type> {
        self.scope.iter().rev().find(|(n, _)| &**n == name).map(|(_, t)| t.clone())
    }

    fn expect(&mut self, found: &Type, want: &Type, span: Span) {
        if self.subst.try_unify(found, want) {
            return;
        }
        let (f, w) = (self.subst.resolve(found), self.subst.resolve(want));
        self.errors.push(with_hint(Diag::new(span, format!("expected `{}`, found `{}`", w, f)), &w, &f));
    }

    fn check(&mut self, e: &mut Expr, want: &Type) {
        let t = self.infer(e, Some(want));
        self.expect(&t, want, e.span);
    }

    fn resolve_type(&mut self, te: &TypeExpr) -> Type {
        type_names(te, &mut self.seen);
        match self.env.resolve_type(te, &self.generics) {
            Ok(t) => t,
            Err(d) => self.err(d),
        }
    }

    /// Infers the type of `e`. `want` is a hint: literals, lambdas and
    /// constructors use it, and the caller still checks the result against it.
    fn infer(&mut self, e: &mut Expr, want: Option<&Type>) -> Type {
        let span = e.span;
        if let ExprKind::Int(n) = e.kind {
            // An integer literal is a Float where a Float is wanted.
            if want.is_some_and(|w| self.subst.head(w) == Type::Float) {
                e.kind = ExprKind::Float(n as f64);
                return Type::Float;
            }
            return Type::Int;
        }
        if let ExprKind::Method { recv, name, args } = &mut e.kind {
            // Only a name that some type gives to a field can be a field here.
            let env = self.env;
            if env.ctors.values().any(|c| (c.is_record || c.name == "Pair") && c.fields.iter().any(|(f, _)| f == name)) {
                // Whether `x` has that field shows in its type, so `x` is typed to
                // see: on a copy, on its own, with nothing to go by but itself.
                let (bound, errors, seen, pending, effects) = (self.subst.mark(), self.errors.len(), self.seen.len(), self.pending.len(), self.effects.clone());
                let mut tried = (**recv).clone();
                let rt = self.infer(&mut tried, None);
                let resolved = self.subst.resolve(&rt);
                if let Some((_, ft)) = env.fields_of(&resolved).into_iter().find(|(n, _)| n == name) {
                    // `x.f(a)` calls the value of the field `f`. Saying so in the tree
                    // leaves the evaluator nothing to decide: whatever is still a
                    // method call after checking is the call of a function.
                    **recv = tried;
                    let ty = self.call_value(&ft, None, args, span);
                    if let ExprKind::Method { recv, name, args } = std::mem::replace(&mut e.kind, ExprKind::Unit) {
                        e.kind = ExprKind::Call { callee: Box::new(Expr::new(ExprKind::Field { recv, name }, span)), args };
                    }
                    return ty;
                }
                // It has no such field. Nothing of that look at `x` is kept: what
                // follows must not turn on which field names the program declares.
                self.subst.rollback(bound);
                self.errors.truncate(errors);
                self.seen.truncate(seen);
                self.pending.truncate(pending);
                self.effects = effects;
            }
            // `x.f(a)` is `f(x, a)`, and is checked as exactly that.
            args.insert(0, std::mem::replace(&mut **recv, Expr::synth(ExprKind::Unit)));
            let ty = match self.local(name) {
                Some(ft) => self.call_value(&ft, None, args, span),
                None => {
                    let name = name.clone();
                    self.call_named(&name, None, args, span)
                }
            };
            **recv = args.remove(0);
            return ty;
        }
        match &mut e.kind {
            ExprKind::Int(_) => Type::Int,
            ExprKind::Float(_) => Type::Float,
            ExprKind::Text(_) => Type::Text,
            ExprKind::Bool(_) => Type::Bool,
            ExprKind::Unit => Type::Unit,
            ExprKind::Var(name) => self.var(name, span, want),
            ExprKind::Ctor { name, args } => self.ctor(name, args, span, want),
            ExprKind::Call { callee, args } => {
                if let ExprKind::Var(name) = &callee.kind {
                    if self.local(name).is_none() {
                        let name = name.clone();
                        return self.call_named(&name, None, args, span);
                    }
                }
                let ft = self.infer(callee, None);
                self.call_value(&ft, None, args, span)
            }
            ExprKind::Method { .. } => unreachable!("method calls are handled above"),
            ExprKind::Field { recv, name } => {
                let rt = self.infer(recv, None);
                let rt = self.subst.resolve(&rt);
                if let Some((_, ft)) = self.env.fields_of(&rt).into_iter().find(|(n, _)| n == name) {
                    return ft;
                }
                let d = Diag::new(span, format!("a value of type `{}` has no field `{}`", rt, name));
                let d = match &rt {
                    Type::Var(_) => Diag::new(span, format!("cannot tell what `.{}` refers to: the type of the value is not known here", name)).note("annotate the lambda parameter or the `let`"),
                    Type::Named(..) if self.env.fields_of(&rt).is_empty() => d.note("this is an enum; read its fields with `match`"),
                    _ if builtins::lookup(name).is_some() || self.env.fns.contains_key(name.as_str()) => d.note(format!("to call the function, write `{}(…)`", name)),
                    _ => d,
                };
                self.err(d)
            }
            ExprKind::Index { recv, index } => {
                let elem = self.subst.fresh();
                self.check(recv, &Type::list(elem.clone()));
                self.check(index, &Type::Int);
                elem
            }
            ExprKind::With { recv, updates } => {
                let rt = self.infer(recv, want);
                let resolved = self.subst.resolve(&rt);
                let fields = match &resolved {
                    Type::Named(..) => self.env.fields_of(&resolved),
                    _ => Vec::new(),
                };
                if fields.is_empty() {
                    self.errors.push(Diag::new(recv.span, format!("`with` updates the fields of a record, but this is `{}`", resolved)));
                }
                let mut seen: Vec<&str> = Vec::new();
                for (name, value) in updates.iter_mut() {
                    match fields.iter().find(|(n, _)| n == name) {
                        Some((_, ft)) => self.check(value, ft),
                        None => {
                            self.infer(value, None);
                            if !fields.is_empty() {
                                self.errors.push(Diag::new(value.span, format!("`{}` has no field `{}`", resolved, name)));
                            }
                        }
                    }
                    if seen.contains(&name.as_str()) {
                        self.errors.push(Diag::new(value.span, format!("field `{}` is updated twice", name)));
                    }
                    seen.push(name);
                }
                rt
            }
            ExprKind::Unary { op: UnOp::Neg, expr } => {
                let t = self.infer(expr, want);
                self.operand(t, Class::Num, expr.span)
            }
            ExprKind::Unary { op: UnOp::Not, expr } => {
                self.check(expr, &Type::Bool);
                Type::Bool
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::And | BinOp::Or => {
                    self.check(lhs, &Type::Bool);
                    self.check(rhs, &Type::Bool);
                    Type::Bool
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    self.operands(lhs, rhs, None, if matches!(op, BinOp::Eq | BinOp::Ne) { Class::Eq } else { Class::Ord });
                    Type::Bool
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => self.operands(lhs, rhs, want, if *op == BinOp::Add { Class::Add } else { Class::Num }),
            },
            ExprKind::If { cond, then, els } => {
                self.check(cond, &Type::Bool);
                match els {
                    Some(els) => {
                        let t = self.infer(then, want);
                        self.check(els, &t);
                        t
                    }
                    None => {
                        let t = self.infer(then, None);
                        if !self.subst.try_unify(&t, &Type::Unit) {
                            let found = self.show(&t);
                            self.errors.push(Diag::new(span, format!("this `if` produces `{}` when the condition holds and nothing otherwise", found)).note("add an `else` branch"));
                        }
                        Type::Unit
                    }
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                let st = self.infer(scrutinee, None);
                let mut result: Option<Type> = None;
                for arm in arms.iter_mut() {
                    let mark = self.scope.len();
                    self.pattern(&arm.pat, &st);
                    match &result {
                        None => result = Some(self.infer(&mut arm.body, want)),
                        Some(t) => {
                            let t = t.clone();
                            self.check(&mut arm.body, &t);
                        }
                    }
                    self.scope.truncate(mark);
                }
                self.exhaustive(&st, arms, span);
                result.unwrap_or(Type::Unit)
            }
            ExprKind::Lambda(def) => self.lambda(Rc::make_mut(def), want),
            ExprKind::List(items) => {
                let elem = match want.map(|w| self.subst.head(w)) {
                    Some(Type::App(Con::List, args)) => args[0].clone(),
                    _ => self.subst.fresh(),
                };
                for item in items.iter_mut() {
                    self.check(item, &elem);
                }
                Type::list(elem)
            }
            ExprKind::Block(stmts) => self.block(stmts, want),
        }
    }

    /// Types both sides of an operator that needs operands of one type.
    fn operands(&mut self, lhs: &mut Expr, rhs: &mut Expr, want: Option<&Type>, class: Class) -> Type {
        // The side that is not an integer literal goes first, so that the
        // literal can take its type: `2 * x` works for a Float `x`.
        let (first, second) = if matches!(lhs.kind, ExprKind::Int(_)) && !matches!(rhs.kind, ExprKind::Int(_)) { (rhs, lhs) } else { (lhs, rhs) };
        let t = self.infer(first, want);
        let errors = self.errors.len();
        let t = self.operand(t, class, first.span);
        if self.errors.len() > errors {
            // The first operand is already wrong; do not pile on.
            self.infer(second, None);
        } else {
            self.check(second, &t);
        }
        t
    }

    /// Checks that a type suits an operator. A type that is not known yet is
    /// checked once inference has finished.
    fn operand(&mut self, t: Type, class: Class, span: Span) -> Type {
        let resolved = self.subst.resolve(&t);
        if matches!(class, Class::Eq) || !resolved.is_concrete() {
            self.pending.push((t.clone(), class, span));
            return t;
        }
        match class_error(self.env, class, &resolved, span) {
            Some(d) => self.err(d),
            None => t,
        }
    }

    fn var(&mut self, name: &str, span: Span, want: Option<&Type>) -> Type {
        if let Some(t) = self.local(name) {
            return t;
        }
        let env = self.env;
        if let Some(sig) = env.fns.get(name) {
            self.use_fn(name, span);
            if !sig.effects.is_empty() {
                self.errors.push(Diag::new(span, format!("`{}` performs effects, so it can be called but not passed around as a value", name)));
            }
            let (params, ret) = self.signature(sig);
            return Type::func(params, ret);
        }
        if let Some(b) = builtins::lookup(name) {
            if b.effect.is_some() {
                self.errors.push(Diag::new(span, format!("`{}` performs effects, so it can be called but not passed around as a value", name)));
            }
            // An overloaded built-in used as a value takes whichever signature fits.
            let schemes = builtins::schemes(name);
            for scheme in schemes {
                let mark = self.subst.mark();
                let (params, ret) = self.subst.instantiate(scheme);
                let ft = Type::func(params, ret);
                if want.is_none_or(|w| self.subst.unify(&ft, w)) {
                    return ft;
                }
                self.subst.rollback(mark);
            }
            let (params, ret) = self.subst.instantiate(&schemes[0]);
            return Type::func(params, ret);
        }
        let d = self.unknown(name, span);
        self.err(d)
    }

    fn unknown(&self, name: &str, span: Span) -> Diag {
        let d = Diag::new(span, format!("unknown name `{}`", name));
        if let Some((_, hint)) = SYNONYMS.iter().find(|(wrong, _)| *wrong == name) {
            return d.note(format!("Writ has `{}`", hint));
        }
        let mut candidates: Vec<&str> = self.scope.iter().map(|(n, _)| &**n).collect();
        candidates.extend(self.env.fns.keys().filter(|f| self.allowed.is_none_or(|a| a.contains(*f))).map(String::as_str));
        candidates.extend(builtins::BUILTINS.iter().map(|b| b.name));
        let limit = if name.len() <= 4 { 1 } else { 2 };
        match candidates.into_iter().map(|c| (edit_distance(name, c), c)).filter(|(d, _)| *d <= limit).min() {
            Some((_, best)) => d.note(format!("did you mean `{}`?", best)),
            None => d,
        }
    }

    /// The types of a function's parameters and result as one use of it sees
    /// them: each type parameter is a type that this use has yet to settle.
    fn signature(&mut self, sig: &FnSig) -> (Vec<Type>, Type) {
        let with: Vec<(String, Type)> = sig.generics.iter().map(|g| (g.clone(), self.subst.fresh())).collect();
        (sig.params.iter().map(|(_, t)| t.instantiate(&with)).collect(), sig.ret.instantiate(&with))
    }

    /// Records that the code here refers to a user function.
    fn use_fn(&mut self, name: &str, span: Span) {
        self.seen.push((name.to_string(), span));
        if let Some(allowed) = self.allowed {
            if !allowed.contains(name) {
                let list = if allowed.is_empty() { "only built-in functions".to_string() } else { format!("built-ins and: {}", allowed.iter().cloned().collect::<Vec<_>>().join(", ")) };
                self.errors.push(Diag::new(span, format!("`{}` may not be called here", name)).note(format!("this body may call {}", list)));
            }
        }
    }

    fn perform(&mut self, effects: &[String], who: &str, span: Span) {
        for effect in effects {
            if self.lambda_depth > 0 {
                self.errors.push(Diag::new(span, format!("`{}` performs the `{}` effect, which a lambda may not do", who, effect)).note("use a `for` loop in the body of the function instead"));
            } else if let Some(context) = self.pure_context {
                self.errors.push(Diag::new(span, format!("`{}` performs the `{}` effect, which is not allowed in {}", who, effect, context)));
            } else {
                self.effects.entry(effect.clone()).or_insert(span);
            }
        }
    }

    fn call_named(&mut self, name: &str, first: Option<(Type, Span)>, args: &mut [Expr], span: Span) -> Type {
        let env = self.env;
        if let Some(sig) = env.fns.get(name) {
            self.use_fn(name, span);
            self.perform(&sig.effects, name, span);
            let (params, ret) = self.signature(sig);
            self.args(&format!("`{}`", name), &params, first, args, span);
            return ret;
        }
        if let Some(b) = builtins::lookup(name) {
            return self.call_builtin(b, first, args, span);
        }
        for a in args.iter_mut() {
            self.infer(a, None);
        }
        let d = self.unknown(name, span);
        self.err(d)
    }

    fn call_builtin(&mut self, b: &'static Builtin, first: Option<(Type, Span)>, args: &mut [Expr], span: Span) -> Type {
        if let Some(effect) = b.effect {
            self.perform(&[effect.to_string()], b.name, span);
        }
        let schemes = builtins::schemes(b.name);
        let signatures = || format!("`{}` is {}", b.name, b.sigs.join("  or  "));
        let given = args.len() + first.is_some() as usize;
        if given != schemes[0].params.len() {
            for a in args.iter_mut() {
                self.infer(a, None);
            }
            let n = schemes[0].params.len();
            return self.err(
                Diag::new(span, format!("`{}` takes {} argument{} but {} {} given", b.name, n, if n == 1 { "" } else { "s" }, given, if given == 1 { "was" } else { "were" })).note(signatures()),
            );
        }
        let mut first = first;
        let mut args = args;
        let (params, ret) = if schemes.len() == 1 {
            self.subst.instantiate(&schemes[0])
        } else {
            // The type of the first argument selects the overload.
            let (t0, span0) = match first.take() {
                Some(f) => f,
                None => {
                    let (head, rest) = std::mem::take(&mut args).split_first_mut().unwrap();
                    args = rest;
                    (self.infer(head, None), head.span)
                }
            };
            let mut chosen = None;
            for scheme in schemes {
                let mark = self.subst.mark();
                let (params, ret) = self.subst.instantiate(scheme);
                if self.subst.unify(&params[0], &t0) {
                    chosen = Some((params, ret));
                    break;
                }
                self.subst.rollback(mark);
            }
            match chosen {
                Some(found) => {
                    first = Some((t0, span0));
                    found
                }
                None => {
                    for a in args.iter_mut() {
                        self.infer(a, None);
                    }
                    let found = self.show(&t0);
                    return self.err(Diag::new(span0, format!("`{}` cannot take a `{}` as its first argument", b.name, found)).note(signatures()));
                }
            }
        };
        let before = self.errors.len();
        self.args(&format!("`{}`", b.name), &params, first, args, span);
        if b.name == "sum" && self.errors.len() > before && self.errors[before].msg.contains("Float") {
            self.errors[before].notes.push("use `fsum` to add up Floats".to_string());
        }
        ret
    }

    fn call_value(&mut self, ft: &Type, first: Option<(Type, Span)>, args: &mut [Expr], span: Span) -> Type {
        match self.subst.head(ft) {
            Type::Fn(params, ret) => {
                self.args("this function", &params, first, args, span);
                *ret
            }
            Type::Var(_) => {
                let mut arg_types: Vec<Type> = first.into_iter().map(|(t, _)| t).collect();
                for a in args.iter_mut() {
                    arg_types.push(self.infer(a, None));
                }
                let ret = self.subst.fresh();
                if !self.subst.try_unify(ft, &Type::func(arg_types, ret.clone())) {
                    return self.err(Diag::new(span, "this call has no type: the function would have to take itself as an argument"));
                }
                ret
            }
            other => {
                for a in args.iter_mut() {
                    self.infer(a, None);
                }
                let found = self.show(&other);
                self.err(Diag::new(span, format!("a value of type `{}` cannot be called", found)))
            }
        }
    }

    fn args(&mut self, who: &str, params: &[Type], first: Option<(Type, Span)>, args: &mut [Expr], span: Span) {
        let given = args.len() + first.is_some() as usize;
        if given != params.len() {
            for a in args.iter_mut() {
                self.infer(a, None);
            }
            let n = params.len();
            self.errors.push(Diag::new(span, format!("{} takes {} argument{} but {} {} given", who, n, if n == 1 { "" } else { "s" }, given, if given == 1 { "was" } else { "were" })));
            return;
        }
        let mut params = params.iter();
        if let Some((t, span)) = first {
            self.expect(&t, params.next().unwrap(), span);
        }
        for (arg, param) in args.iter_mut().zip(params) {
            self.check(arg, param);
        }
    }

    fn ctor(&mut self, name: &str, args: &mut [CtorArg], span: Span, want: Option<&Type>) -> Type {
        let env = self.env;
        let Some(ctor) = env.ctors.get(name) else {
            for a in args.iter_mut() {
                self.infer(&mut a.value, None);
            }
            let d = Diag::new(span, format!("unknown constructor `{}`", name));
            let d = match env.types.get(name) {
                Some(TypeDef::Enum { ctors }) => d.note(format!("`{}` is an enum; build one of its cases: {}", name, ctors.join(", "))),
                _ => d,
            };
            return self.err(d);
        };
        self.seen.push((ctor.type_name.clone(), span));
        let fresh: Vec<(String, Type)> = ctor.params.iter().map(|p| (p.clone(), self.subst.fresh())).collect();
        let result = ctor.result.instantiate(&fresh);
        if let Some(w) = want {
            // Only a hint; the caller reports a mismatch.
            self.subst.try_unify(&result, w);
        }
        let fields: Vec<(String, Type)> = ctor.fields.iter().map(|(n, t)| (n.clone(), t.instantiate(&fresh))).collect();
        let named = args.iter().filter(|a| a.name.is_some()).count();
        if named != 0 && named != args.len() {
            for a in args.iter_mut() {
                self.infer(&mut a.value, None);
            }
            self.errors.push(Diag::new(span, format!("give `{}` either all named or all positional arguments", name)));
        } else if named == 0 {
            if args.len() != fields.len() {
                for a in args.iter_mut() {
                    self.infer(&mut a.value, None);
                }
                let list = fields.iter().map(|(n, t)| format!("{}: {}", n, t)).collect::<Vec<_>>().join(", ");
                let needs = if fields.is_empty() { "takes no arguments".to_string() } else { format!("needs {}", list) };
                self.errors.push(Diag::new(span, format!("`{}` {}", name, needs)));
            } else {
                for (a, (_, ft)) in args.iter_mut().zip(&fields) {
                    self.check(&mut a.value, ft);
                }
            }
        } else {
            let mut given: Vec<&str> = Vec::new();
            for a in args.iter_mut() {
                let field = a.name.as_deref().unwrap();
                match fields.iter().find(|(n, _)| n == field) {
                    Some((_, ft)) => self.check(&mut a.value, ft),
                    None => {
                        self.infer(&mut a.value, None);
                        self.errors.push(Diag::new(a.value.span, format!("`{}` has no field `{}`", name, field)));
                    }
                }
                if given.contains(&field) {
                    self.errors.push(Diag::new(a.value.span, format!("field `{}` is given twice", field)));
                }
                given.push(field);
            }
            let missing: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).filter(|n| !given.contains(n)).collect();
            if !missing.is_empty() {
                self.errors.push(Diag::new(span, format!("`{}` is missing {}", name, missing.iter().map(|m| format!("`{}`", m)).collect::<Vec<_>>().join(", "))));
            }
        }
        result
    }

    fn pattern(&mut self, pat: &Pattern, ty: &Type) {
        match &pat.kind {
            PatKind::Wild => {}
            PatKind::Bind(name) => self.scope.push((name.clone(), ty.clone())),
            PatKind::Int(_) => self.pattern_type(&Type::Int, ty, pat.span),
            PatKind::Text(_) => self.pattern_type(&Type::Text, ty, pat.span),
            PatKind::Bool(_) => self.pattern_type(&Type::Bool, ty, pat.span),
            PatKind::Ctor { name, args } => {
                let env = self.env;
                let Some(ctor) = env.ctors.get(name) else {
                    self.errors.push(Diag::new(pat.span, format!("unknown constructor `{}`", name)));
                    for sub in args {
                        let t = self.subst.fresh();
                        self.pattern(sub, &t);
                    }
                    return;
                };
                self.seen.push((ctor.type_name.clone(), pat.span));
                let fresh: Vec<(String, Type)> = ctor.params.iter().map(|p| (p.clone(), self.subst.fresh())).collect();
                self.pattern_type(&ctor.result.instantiate(&fresh), ty, pat.span);
                if args.len() != ctor.fields.len() {
                    let n = ctor.fields.len();
                    self.errors.push(Diag::new(pat.span, format!("`{}` has {} field{}, but this pattern has {}", name, n, if n == 1 { "" } else { "s" }, args.len())));
                }
                for (i, sub) in args.iter().enumerate() {
                    let ft = match ctor.fields.get(i) {
                        Some((_, ft)) => ft.instantiate(&fresh),
                        None => self.subst.fresh(),
                    };
                    self.pattern(sub, &ft);
                }
            }
        }
    }

    fn pattern_type(&mut self, pattern: &Type, value: &Type, span: Span) {
        if !self.subst.try_unify(pattern, value) {
            let (p, v) = (self.show(pattern), self.show(value));
            self.errors.push(Diag::new(span, format!("this pattern matches `{}`, but the value is `{}`", p, v)));
        }
    }

    /// True when the pattern matches every value of its type.
    fn irrefutable(&self, pat: &Pattern) -> bool {
        match &pat.kind {
            PatKind::Wild | PatKind::Bind(_) => true,
            PatKind::Ctor { name, args } => match self.env.ctors.get(name) {
                Some(ctor) => self.env.ctors.values().filter(|c| c.type_name == ctor.type_name).count() == 1 && args.iter().all(|a| self.irrefutable(a)),
                None => true,
            },
            _ => false,
        }
    }

    fn exhaustive(&mut self, scrutinee: &Type, arms: &[Arm], span: Span) {
        if arms.iter().any(|a| self.irrefutable(&a.pat)) {
            return;
        }
        let ty = self.subst.resolve(scrutinee);
        let catch_all = "end the `match` with a catch-all arm: `_ => …`";
        if matches!(ty, Type::Var(_)) {
            self.errors.push(Diag::new(span, "cannot tell the type of the value being matched").note(catch_all));
            return;
        }
        let wild = Pattern { kind: PatKind::Wild, span: Span::NONE };
        let rows: Vec<Vec<&Pattern>> = arms.iter().map(|a| vec![&a.pat]).collect();
        match self.uncovered(&rows, std::slice::from_ref(&ty), &wild).as_deref() {
            None => {}
            Some([missing]) if missing == "_" => self.errors.push(Diag::new(span, format!("a `match` on `{}` cannot list every value", ty)).note(catch_all)),
            Some(missing) => self.errors.push(Diag::new(span, format!("this `match` does not cover `{}`", missing.join(", "))).note("add the missing arms, or a catch-all arm: `_ => …`")),
        }
    }

    /// A value that none of the rows matches, written as patterns, if there is
    /// one. Each row holds one pattern for each of `types`.
    fn uncovered<'p>(&self, rows: &[Vec<&'p Pattern>], types: &[Type], wild: &'p Pattern) -> Option<Vec<String>> {
        let Some((ty, rest)) = types.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        let ty = self.subst.resolve(ty);
        let open = |p: &Pattern| matches!(p.kind, PatKind::Wild | PatKind::Bind(_));
        // The ways to build a value of the type, where they can be listed.
        let cases: Vec<(String, Vec<Type>)> = match &ty {
            Type::Bool => vec![("true".to_string(), Vec::new()), ("false".to_string(), Vec::new())],
            _ => self.env.ctors_of(&ty).iter().map(|c| (c.name.clone(), self.env.ctor_fields(c, &ty).into_iter().map(|(_, t)| t).collect())).collect(),
        };
        // Where no row looks inside the value, or its values cannot be listed,
        // only the rows that take anything can cover it.
        if cases.is_empty() || rows.iter().all(|row| open(row[0])) {
            let anything: Vec<Vec<&Pattern>> = rows.iter().filter(|row| open(row[0])).map(|row| row[1..].to_vec()).collect();
            return self.uncovered(&anything, rest, wild).map(|missing| [vec!["_".to_string()], missing].concat());
        }
        for (name, fields) in cases {
            let inside = |row: &Vec<&'p Pattern>| -> Option<Vec<&'p Pattern>> {
                let parts: Vec<&'p Pattern> = match &row[0].kind {
                    PatKind::Ctor { name: n, args } if *n == name && args.len() == fields.len() => args.iter().collect(),
                    PatKind::Bool(b) if b.to_string() == name => Vec::new(),
                    PatKind::Wild | PatKind::Bind(_) => vec![wild; fields.len()],
                    _ => return None,
                };
                Some(parts.into_iter().chain(row[1..].iter().copied()).collect())
            };
            let matching: Vec<Vec<&Pattern>> = rows.iter().filter_map(inside).collect();
            if let Some(missing) = self.uncovered(&matching, &[fields.clone(), rest.to_vec()].concat(), wild) {
                let (parts, after) = missing.split_at(fields.len());
                let case = if parts.is_empty() { name } else { format!("{}({})", name, parts.join(", ")) };
                return Some([vec![case], after.to_vec()].concat());
            }
        }
        None
    }

    fn lambda(&mut self, def: &mut LambdaDef, want: Option<&Type>) -> Type {
        let hint = match want.map(|w| self.subst.head(w)) {
            Some(Type::Fn(params, ret)) if params.len() == def.params.len() => Some((params, *ret)),
            _ => None,
        };
        let mark = self.scope.len();
        let mut param_types = Vec::new();
        for (i, p) in def.params.iter().enumerate() {
            let t = match (&p.ty, &hint) {
                (Some(te), _) => self.resolve_type(te),
                (None, Some((params, _))) => params[i].clone(),
                (None, None) => self.subst.fresh(),
            };
            param_types.push(t.clone());
            self.scope.push((p.name.clone(), t));
        }
        self.lambda_depth += 1;
        let ret = self.infer(&mut def.body, hint.as_ref().map(|(_, ret)| ret));
        self.lambda_depth -= 1;
        self.scope.truncate(mark);
        Type::func(param_types, ret)
    }

    fn block(&mut self, stmts: &mut [Stmt], want: Option<&Type>) -> Type {
        let mark = self.scope.len();
        let count = stmts.len();
        let mut ty = Type::Unit;
        for (i, stmt) in stmts.iter_mut().enumerate() {
            let last = i + 1 == count;
            match stmt {
                Stmt::Let { name, ty: annotation, value, .. } => {
                    let t = match annotation {
                        Some(te) => {
                            let t = self.resolve_type(te);
                            self.check(value, &t);
                            t
                        }
                        None => self.infer(value, None),
                    };
                    self.scope.push((name.clone(), t));
                }
                Stmt::For { var, iter, body, .. } => {
                    let elem = self.subst.fresh();
                    self.check(iter, &Type::list(elem.clone()));
                    self.scope.push((var.clone(), elem));
                    self.infer(body, None);
                    self.scope.pop();
                }
                Stmt::Expr(e) if last => ty = self.infer(e, want),
                Stmt::Expr(e) => {
                    let t = self.infer(e, None);
                    let t = self.subst.resolve(&t);
                    if !matches!(t, Type::Unit | Type::Var(_)) {
                        self.errors.push(Diag::new(e.span, format!("this `{}` value is never used", t)).note("a block evaluates to its last expression; bind earlier values with `let`"));
                    }
                }
            }
        }
        self.scope.truncate(mark);
        ty
    }

    /// Settles the operator constraints that had to wait for inference.
    fn finish(&mut self) {
        for (t, class, span) in std::mem::take(&mut self.pending) {
            let mut t = self.subst.resolve(&t);
            // An operand whose type nothing else pins down is an Int.
            if matches!(t, Type::Var(_)) && !matches!(class, Class::Eq) && self.subst.unify(&t, &Type::Int) {
                t = Type::Int;
            }
            if let Some(d) = class_error(self.env, class, &t, span) {
                self.errors.push(d);
            }
        }
    }
}

/// The complaint, if any, about using a value of type `t` with an operator of the class.
fn class_error(env: &ModuleEnv, class: Class, t: &Type, span: Span) -> Option<Diag> {
    let ok = match (class, t) {
        (Class::Eq, _) => !env.holds_fn(t),
        (_, Type::Int | Type::Float) => true,
        (Class::Add | Class::Ord, Type::Text) => true,
        (Class::Add, Type::App(Con::List, _)) => true,
        _ => false,
    };
    if ok {
        return None;
    }
    let d = match class {
        Class::Num => Diag::new(span, format!("arithmetic needs Int or Float operands, but this is `{}`", t)),
        Class::Add => Diag::new(span, format!("`+` adds numbers and joins texts or lists, but this is `{}`", t)),
        Class::Ord => Diag::new(span, format!("`{}` values have no order", t)).note("`<`, `<=`, `>`, `>=` compare Int, Float and Text; compare a field instead"),
        Class::Eq if t.contains_fn() => Diag::new(span, "functions cannot be compared"),
        Class::Eq => Diag::new(span, format!("`{}` values hold a function, and functions cannot be compared", t)),
    };
    Some(match t {
        Type::App(Con::Option, _) if !matches!(class, Class::Eq) => d.note("this is an Option: use `unwrap_or(…, default)` or `match`"),
        _ => d,
    })
}

/// Names from other languages, and what Writ calls them.
const SYNONYMS: &[(&str, &str)] = &[
    ("len", "length(xs)"),
    ("size", "length(xs)"),
    ("push", "append(xs, x)"),
    ("add", "append(xs, x)"),
    ("str", "to_text(x)"),
    ("string", "to_text(x)"),
    ("to_string", "to_text(x)"),
    ("toString", "to_text(x)"),
    ("show", "to_text(x)"),
    ("int", "parse_int(text), or trunc(x) for a Float"),
    ("to_int", "parse_int(text), or trunc(x) for a Float"),
    ("parseInt", "parse_int(text)"),
    ("float", "to_float(n)"),
    ("parseFloat", "parse_float(text)"),
    ("substring", "slice(text, start, end)"),
    ("substr", "slice(text, start, end)"),
    ("char_at", "slice(text, i, i + 1)"),
    ("charAt", "slice(text, i, i + 1)"),
    ("uppercase", "upper(text)"),
    ("to_upper", "upper(text)"),
    ("to_uppercase", "upper(text)"),
    ("toUpperCase", "upper(text)"),
    ("lowercase", "lower(text)"),
    ("to_lower", "lower(text)"),
    ("to_lowercase", "lower(text)"),
    ("toLowerCase", "lower(text)"),
    ("strip", "trim(text)"),
    ("indexOf", "index_of(xs, x)"),
    ("find_index", "index_of(xs, x)"),
    ("position", "index_of(xs, x)"),
    ("startsWith", "starts_with(text, prefix)"),
    ("endsWith", "ends_with(text, suffix)"),
    ("includes", "contains(xs, x)"),
    ("reduce", "fold(xs, start, (acc, x) => …)"),
    ("foldl", "fold(xs, start, (acc, x) => …)"),
    ("fold_left", "fold(xs, start, (acc, x) => …)"),
    ("flatMap", "flat_map(xs, f)"),
    ("head", "first(xs)"),
    ("tail", "drop(xs, 1)"),
    ("nth", "get(xs, i)"),
    ("isEmpty", "is_empty(xs)"),
    ("empty", "is_empty(xs)"),
    ("some", "any(xs, f)"),
    ("every", "all(xs, f)"),
    ("insert", "put(d, key, value)"),
    ("set", "put(d, key, value)"),
    ("delete", "remove(d, key)"),
    ("ord", "char_code(text)"),
    ("chr", "from_char_code(n)"),
    ("println", "print(x)"),
    ("sorted", "sort(xs)"),
    ("reversed", "reverse(xs)"),
    ("distinct", "unique(xs)"),
    ("dedup", "unique(xs)"),
    ("uniq", "unique(xs)"),
    ("unwrap", "unwrap_or(x, default), or `match`"),
    ("format", "`+` and to_text(x) to build text"),
    ("each", "a `for` loop"),
    ("forEach", "a `for` loop"),
    ("for_each", "a `for` loop"),
    ("ceiling", "ceil(x)"),
    ("truncate", "trunc(x)"),
    ("is_numeric", "is_digit(text)"),
    ("is_letter", "is_alpha(text)"),
    ("is_whitespace", "is_space(text)"),
];

fn edit_distance(a: &str, b: &str) -> usize {
    let (a, b): (Vec<char>, Vec<char>) = (a.chars().collect(), b.chars().collect());
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for i in 1..=a.len() {
        let mut diagonal = row[0];
        row[0] = i;
        for j in 1..=b.len() {
            let above = row[j];
            row[j] = if a[i - 1] == b[j - 1] { diagonal } else { 1 + diagonal.min(above).min(row[j - 1]) };
            diagonal = above;
        }
    }
    row[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_module;

    const PRELUDE: &str = "
type Item = { name: Text, price: Int, qty: Int }
type Shape = Circle(radius: Float) | Rect(w: Float, h: Float) | Dot
type Tree = Leaf | Node(left: Tree, value: Int, right: Tree)
type Money = Int
";

    fn messages(checked: Result<ModuleEnv, Vec<Diag>>) -> Vec<String> {
        checked.err().unwrap_or_default().into_iter().map(|d| if d.notes.is_empty() { d.msg } else { format!("{} [{}]", d.msg, d.notes.join("; ")) }).collect()
    }

    fn errors(src: &str) -> Vec<String> {
        let full = format!("{}{}", PRELUDE, src);
        let mut module = parse_module(&full).unwrap_or_else(|d| panic!("{}", d.render(&full, "test")));
        messages(check_module(&mut module))
    }

    /// The errors of a program of several files; the first is its root.
    fn program_errors(files: &[(&str, &str)]) -> Vec<String> {
        let (mut module, _) = crate::load::load(files[0].0, &crate::load::in_memory(files)).unwrap_or_else(|e| panic!("{e}"));
        messages(check_module(&mut module))
    }

    fn ok(src: &str) {
        let found = errors(src);
        assert!(found.is_empty(), "unexpected errors for:\n{src}\n{found:#?}");
    }

    fn fails(src: &str, needle: &str) {
        let found = errors(src);
        assert!(found.iter().any(|e| e.contains(needle)), "expected an error containing {needle:?} for:\n{src}\ngot {found:#?}");
    }

    #[test]
    fn accepts_well_typed_programs() {
        ok("fn total(items: List<Item>) -> Money { sum(map(items, i => i.price * i.qty)) }");
        ok("fn names(items: List<Item>) -> Text { items.filter(i => i.qty > 0).map(i => i.name).join(\", \") }");
        ok("fn area(s: Shape) -> Float { match s { Circle(r) => 3.14159 * r * r, Rect(w, h) => w * h, Dot => 0 } }");
        ok("fn depth(t: Tree) -> Int { match t { Leaf => 0, Node(l, _, r) => 1 + max(depth(l), depth(r)) } }");
        ok("fn restock(i: Item, n: Int) -> Item { i with (qty: i.qty + n) }");
        ok("fn pen() -> Item { Item(name: \"pen\", price: 3, qty: 1) }");
        ok("fn pen() -> Item { Item(\"pen\", 3, 1) }");
        ok("fn firsts(xs: List<Pair<Text, Int>>) -> List<Text> { map(xs, p => p.first) }");
        ok("fn freq(ws: List<Text>) -> Dict<Text, Int> { fold(ws, dict(), (d, w) => put(d, w, unwrap_or(get(d, w), 0) + 1)) }");
        ok("fn pick(xs: List<Int>) -> Int { match first(xs) { Some(x) => x, None => 0 } }");
        ok("fn safe(a: Int, b: Int) -> Result<Int, Text> { if b == 0 { Err(\"zero\") } else { Ok(a / b) } }");
        ok("fn main() uses io { for x in [1, 2] { print(x) }\n print(\"done\") }");
        ok("fn apply(f: (Int) -> Int, x: Int) -> Int { f(f(x)) }\nfn six() -> Int { apply(x => x + 1, 4) }");
        ok("fn lens(ws: List<Text>) -> List<Int> { map(ws, length) }");
        ok("fn second(xs: List<Int>) -> Int requires length(xs) > 1 { xs[1] }");
        ok("fn empty() -> List<Text> { [] }\nfn none() -> Option<Int> { None }");
        ok("fn twice(x: Int) -> Int { let f = (n: Int) => n * 2\n x.f() }");
    }

    #[test]
    fn integer_literals_become_floats_where_floats_are_wanted() {
        ok("fn half(x: Float) -> Float { x / 2 }");
        ok("fn double(x: Float) -> Float { 2 * x }");
        ok("fn zero() -> Float { 0 }");
        ok("fn pos(x: Float) -> Bool { x > 0 && 0 <= x }");
        ok("fn c() -> Shape { Circle(radius: 2) }");
        ok("fn xs() -> List<Float> { [1, 2.5, -3] }");
        ok("fn mean(xs: List<Float>) -> Float { if is_empty(xs) { 0 } else { fsum(xs) / to_float(length(xs)) } }");
        // The receiver of `x.f()` is an argument like any other, whether or not
        // some type has a field of that name.
        ok("fn half(x: Float) -> Float { x / 2 }\nfn one() -> Float { 2.half() }\nfn up(x: Float) -> Float { (1 + x).half().round().to_float() }");
        ok("type Cut = { half: Int, round: Int }\nfn half(x: Float) -> Float { x / 2 }\nfn one() -> Float { 2.half() }\nfn two(c: Cut) -> Int { c.half + 4.half().round() }");
        fails("fn f(n: Int) -> Float { n }", "but its body produces `Int` [convert with `to_float(…)`]");
        fails("fn f(n: Int) -> Float { 1.5 + n }", "expected `Float`, found `Int` [convert with `to_float(…)`]");
        fails("fn f(n: Int, x: Float) -> Float { n * x }", "expected `Int`, found `Float`");
    }

    #[test]
    fn reports_type_errors_with_help() {
        fails("fn f(x: Int) -> Text { x }", "`f` returns `Text`, but its body produces `Int`");
        fails("fn f(x: Int) -> Text { \"n=\" + x }", "expected `Text`, found `Int` [convert with `to_text(…)`]");
        fails("fn f(xs: List<Int>) -> Int { first(xs) }", "but its body produces `Option<Int>`");
        fails("fn f(xs: List<Int>) -> Int { first(xs) + 1 }", "`+` adds numbers and joins texts or lists, but this is `Option<Int>` [this is an Option");
        assert_eq!(errors("fn f(xs: List<Int>) -> Int { first(xs) + 1 }").len(), 1);
        fails("fn f(xs: List<Text>) -> Int { -xs }", "arithmetic needs Int or Float operands, but this is `List<Text>`");
        fails("fn f(xs: List<Float>) -> Float { sum(xs) }", "use `fsum`");
        fails("fn f(xs: List<Int>) -> Int { len(xs) }", "unknown name `len` [Writ has `length(xs)`]");
        fails("fn f(xs: List<Int>) -> Int { lenght(xs) }", "did you mean `length`?");
        fails("fn f(xs: List<Int>) -> Int { xs.length }", "to call the function, write `length(…)`");
        fails("fn f(s: Shape) -> Float { s.radius }", "this is an enum");
        fails("fn f(a: Int) -> Int { max(a) }", "`max` takes 2 arguments but 1 was given");
        fails("fn f(a: Bool) -> Bool { min(a, a) }", "`min` cannot take a `Bool` as its first argument");
        fails("fn f(i: Item) -> Bool { i < i }", "`Item` values have no order");
        fails("fn f(a: Int) -> Int { a + \"x\" }", "expected `Int`, found `Text`");
        fails("fn f(a: Bool) -> Bool { a + a }", "`+` adds numbers");
        fails("fn f(a: Int) -> Int { if a > 0 { 1 } }", "add an `else` branch");
        fails("fn f(a: Int) -> Int { a * 2\n a }", "this `Int` value is never used");
        fails("fn f() -> Item { Item(name: \"x\", price: 1) }", "`Item` is missing `qty`");
        fails("fn f() -> Item { Item(name: \"x\", price: 1, qty: 1, sku: 2) }", "`Item` has no field `sku`");
        fails("fn f() -> Item { Item(\"x\") }", "`Item` needs name: Text, price: Int, qty: Int");
        fails("fn f() -> Shape { Shape(1.0) }", "`Shape` is an enum; build one of its cases: Circle, Rect, Dot");
        fails("fn f(x: Int) -> String { \"\" }", "unknown type `String` [the text type is `Text`]");
        fails("fn f(g: (Int) -> Int) -> Bool { g == g }", "functions cannot be compared");
        fails("type W = { g: (Int) -> Int }\nfn f(w: W) -> Bool { [w] == [w] }", "`List<W>` values hold a function, and functions cannot be compared");
        fails("type W = { g: (Int) -> Int }\nfn f(x: Int) -> W example f(1) == f(1)", "`f` has no body, but it takes or returns a function");
        fails("fn f(x: Int) -> Int { x(1) }", "a value of type `Int` cannot be called");
        fails("fn f() -> Int { let g = x => x(x)\n 1 }", "this call has no type: the function would have to take itself as an argument");
    }

    #[test]
    fn match_must_be_exhaustive() {
        fails("fn f(s: Shape) -> Int { match s { Circle(r) => 1, Rect(w, h) => 2 } }", "does not cover `Dot`");
        fails("fn f(o: Option<Int>) -> Int { match o { Some(x) => x } }", "does not cover `None`");
        fails("fn f(o: Option<Int>) -> Int { match o { Some(0) => 1, None => 2 } }", "does not cover `Some(_)`");
        fails("fn f(o: Option<Bool>) -> Int { match o { Some(true) => 1, None => 2 } }", "does not cover `Some(false)`");
        fails("fn f(p: Pair<Bool, Shape>) -> Int { match p { Pair(true, _) => 1, Pair(false, Dot) => 2, Pair(_, Circle(_)) => 3 } }", "does not cover `Pair(false, Rect(_, _))`");
        fails("fn f(t: Tree) -> Int { match t { Leaf => 0, Node(Leaf, v, _) => v } }", "does not cover `Node(Node(_, _, _), _, _)`");
        fails("fn f(n: Int) -> Int { match n { 0 => 1, 1 => 2 } }", "cannot list every value");
        fails("fn f(b: Bool) -> Int { match b { true => 1 } }", "does not cover `false`");
        fails("fn f(n: Int) -> Int { match n { Some(x) => x, _ => 0 } }", "this pattern matches `Option<_>`, but the value is `Int`");
        fails("fn f(s: Shape) -> Int { match s { Circle(a, b) => 1, _ => 0 } }", "`Circle` has 1 field, but this pattern has 2");
        ok("fn f(n: Int) -> Text { match n { 0 => \"zero\", _ => \"many\" } }");
        ok("fn f(p: Pair<Int, Int>) -> Int { match p { Pair(a, b) => a + b } }");
        ok("fn f(o: Option<Pair<Int, Int>>) -> Int { match o { Some(Pair(a, _)) => a, None => 0 } }");
        ok("fn f(i: Item) -> Int { match i { Item(_, p, q) => p * q } }");
        // Arms that look inside a case cover it together.
        ok("fn f(o: Option<Bool>) -> Int { match o { Some(true) => 1, Some(false) => 0, None => 2 } }");
        ok("fn f(p: Pair<Bool, Bool>) -> Int { match p { Pair(true, _) => 1, Pair(_, true) => 2, Pair(false, false) => 3 } }");
        ok("fn f(t: Tree) -> Int { match t { Leaf => 0, Node(Leaf, v, _) => v, Node(Node(_, v, _), _, _) => v } }");
        ok("fn f(r: Result<Option<Int>, Text>) -> Int { match r { Ok(Some(n)) => n, Ok(None) => 0, Err(_) => -1 } }");
    }

    #[test]
    fn effects_must_be_declared_and_used() {
        fails("fn f() { print(\"x\") }", "`f` performs the `io` effect but does not declare it [add `uses io` after the signature]");
        fails("fn f() uses io, fs { print(\"x\") }", "`f` declares `uses fs` but never performs it");
        fails("fn f() uses net { }", "unknown effect `net`");
        fails("fn g() uses io { print(1) }\nfn f() { g() }", "`f` performs the `io` effect but does not declare it");
        fails("fn f(xs: List<Int>) uses io { map(xs, x => print(x)) }", "which a lambda may not do");
        fails("fn f(x: Int) -> Int requires now() > 0 { x }", "which is not allowed in a `requires` clause");
        fails("fn g() uses io { print(1) }\nfn f() uses io { let h = g\n g() }", "can be called but not passed around");
        ok("fn g() uses io { print(1) }\nfn f() uses io { g() }");
        ok("fn stamp() -> Int uses clock { now() }");
    }

    #[test]
    fn derived_functions_follow_the_rules() {
        ok("fn double(x: Int) -> Int example double(2) == 4");
        ok("fn total(items: List<Item>) -> Int calls line ensures result >= 0\nfn line(i: Item) -> Int { i.price * i.qty }");
        fails("fn double(x: Int) -> Int", "`double` has no body and nothing to check one against");
        fails("fn log(x: Int) -> Int uses io example log(1) == 1", "`log` has no body, so it must be pure");
        fails("fn f(x: Int) -> Int calls g { x }\nfn g(x: Int) -> Int { x }", "`f` has a written body");
        fails("fn f(x: Int) -> Int calls nope example f(1) == 1", "unknown function `nope`");
        fails("fn f(x: Int) -> Int calls length example f(1) == 1", "`length` is built in and always available");
        fails("fn f(x: Int) -> Int calls g example f(1) == 1\nfn g() uses io { print(1) }", "`g` performs effects");
        fails("fn f(x: Int) -> Int example 1 + 1 == 2", "this example never calls `f`");
        fails("fn f(x: Int) -> Int example f(1)", "an `example` must be a Bool, but this is `Int`");
        fails("fn f(x: Int) -> Int ensures result { x }", "an `ensures` clause must be a Bool");
        fails("fn f(result: Int) -> Int { result }", "a parameter cannot be named `result`");
        fails("fn main() -> Int { 1 }", "`main` takes no parameters");
    }

    #[test]
    fn derived_bodies_are_confined() {
        let full = format!("{}fn line(i: Item) -> Int {{ i.price * i.qty }}\nfn other(x: Int) -> Int {{ x }}\nfn total(items: List<Item>) -> Int calls line example total([]) == 0", PRELUDE);
        let mut module = parse_module(&full).unwrap();
        let env = check_module(&mut module).unwrap();
        let sig = &env.fns["total"];
        let allowed: BTreeSet<String> = ["line".to_string(), "total".to_string()].into();
        let check = |src: &str| {
            let mut body = crate::parser::parse_body(src).unwrap();
            check_body(&env, sig, &mut body, Some(&allowed)).errors.into_iter().map(|d| d.msg).collect::<Vec<_>>()
        };
        assert!(check("sum(map(items, line))").is_empty());
        assert!(check("if is_empty(items) { 0 } else { total(drop(items, 1)) + line(items[0]) }").is_empty());
        assert_eq!(check("other(sum(map(items, line)))"), ["`other` may not be called here"]);
        assert_eq!(check("{ print(\"x\")\n 0 }"), ["`print` performs the `io` effect, which is not allowed in a derived body"]);
        assert_eq!(check("length(items) + now()"), ["`now` performs the `clock` effect, which is not allowed in a derived body"]);
    }

    #[test]
    fn declarations_are_validated() {
        fails("type Item = { a: Int }", "type `Item` is declared twice");
        fails("type List = { a: Int }", "`List` is a built-in type");
        fails("type T = { a: Int, a: Int }", "field `a` is declared twice");
        fails("type T = A | Dot", "constructor `Dot` is already defined");
        fails("type T = Some(x: Int) | B", "constructor `Some` is already defined");
        fails("type Loop = { next: Loop }", "type `Loop` has no values");
        fails("type A = B\ntype B = A", "type alias `A` is defined in terms of itself");
        fails("type T = { xs: List }", "`List` takes 1 type argument");
        fails("fn sum(x: Int) -> Int { x }", "`sum` is a built-in function");
        fails("fn f(a: Int, a: Int) -> Int { a }", "parameter `a` is declared twice");
        fails("fn f() -> Int { 1 }\nfn f() -> Int { 2 }", "function `f` is declared twice");
        ok("type Chain = { next: Option<Chain>, value: Int }\ntype Later = Earlier\ntype Earlier = List<Money>");
        ok("law add_commutes(a: Int, b: Int) { a + b == b + a }");
        fails("law bad(a: Int) { a + 1 }", "a law must be a Bool");
    }

    #[test]
    fn type_parameters_stand_for_any_type() {
        let types = "type Bush<T> = Tip | Fork(left: Bush<T>, value: T, right: Bush<T>)\ntype Box<T> = { value: T }\ntype Either<L, R> = Left(l: L) | Right(r: R)\n";
        let ok = |src: &str| ok(&format!("{types}{src}"));
        let fails = |src: &str, needle: &str| fails(&format!("{types}{src}"), needle);
        // A generic function is written once and used at any type.
        ok("fn single<T>(x: T) -> Bush<T> { Fork(Tip, x, Tip) }\nfn depth<T>(t: Bush<T>) -> Int { match t { Tip => 0, Fork(l, _, r) => 1 + max(depth(l), depth(r)) } }\n\
            fn three() -> Int { depth(single(1)) + depth(single(\"a\")) + depth(single(single([true]))) }\nfn each(xs: List<Text>) -> List<Bush<Text>> { map(xs, single) }");
        ok("fn first_or<T>(xs: List<T>, default: T) -> T ensures contains(xs, result) || result == default { unwrap_or(first(xs), default) }");
        ok("fn unbox<T>(b: Box<T>) -> T { b.value }\nfn rebox(b: Box<Int>) -> Box<Int> { b with (value: unbox(b) + 1) }\nfn every(xs: List<Int>) -> List<Box<Int>> { map(xs, x => Box(x)) }");
        ok("fn swap<A, B>(p: Pair<A, B>) -> Pair<B, A> { Pair(p.second, p.first) }\nfn there() -> Pair<Text, Int> { swap(Pair(1, \"a\")) }");
        ok("fn pick<L, R>(e: Either<L, R>, l: (L) -> Int, r: (R) -> Int) -> Int { match e { Left(x) => l(x), Right(y) => r(y) } }");
        ok("fn keep<T>(xs: List<T>, x: T) -> List<T> { let same: List<T> = filter(xs, (y: T) => y == x)\n same }");
        ok("type Bushes = List<Bush<Int>>\nfn count_all(ts: Bushes) -> Int { length(ts) }");
        ok("fn first_or<T>(xs: List<T>, default: T) -> T example first_or([1], 2) == 1 example first_or([], \"a\") == \"a\"");
        // Inside its function a type parameter is a type like no other: its values
        // can be handed on and compared for equality, and that is all.
        fails("fn f<T>(x: T) -> Int { x + 1 }", "`+` adds numbers and joins texts or lists, but this is `T`");
        fails("fn f<T>(x: T) -> T { 1 }", "`f` returns `T`, but its body produces `Int`");
        fails("fn f<T>(a: T, b: T) -> Bool { a < b }", "`T` values have no order");
        fails("fn f<A, B>(a: A, b: B) -> Bool { a == b }", "expected `A`, found `B`");
        fails("fn f(x: Int) -> Int { let y: T = x\n y }", "unknown type `T`");
        // Where the function is used, the parameter is one type, which the use settles.
        fails("fn first_or<T>(xs: List<T>, d: T) -> T { unwrap_or(first(xs), d) }\nfn g() -> Int { first_or([1], \"x\") }", "expected `Int`, found `Text`");
        fails("fn g() -> Box<Int> { Box(\"x\") }", "expected `Int`, found `Text`");
        fails("fn g(b: Box<Int>) -> Box<Text> { b with (value: \"x\") }", "expected `Int`, found `Text`");
        fails("fn g(e: Either<Int, Text>) -> Int { match e { Left(n) => n } }", "does not cover `Right(_)`");
        fails("fn g(a: Box<(Int) -> Int>, b: Box<(Int) -> Int>) -> Bool { a == b }", "functions cannot be compared");
        // A function is looked for however deep the type goes, and one among the
        // arguments of a type counts even where the type has no field for it.
        let deep = format!("{}Int{}", "List<".repeat(12), ">".repeat(12));
        fails(&format!("type Holder<T> = {{ f: (Int) -> Int }}\nfn g(h: Holder<{deep}>) -> Bool {{ h == h }}"), "values hold a function, and functions cannot be compared");
        fails("type Phantom<T> = | Token\nfn g(a: Phantom<(Int) -> Int>, b: Phantom<(Int) -> Int>) -> Bool { a == b }", "functions cannot be compared");
        // `x.f(a)` calls the field `f` where `x` has one. A function of that name
        // has no say then, and no say in what type `x` is taken to be.
        ok("type Slot<T> = { apply: (T) -> T }\nfn apply(s: Slot<Float>, x: Float) -> Float { s.apply(x) }\nfn one() -> Int { Slot(x => x).apply(1) }");
    }

    #[test]
    fn type_parameters_are_declared_with_care() {
        let types = "type Box<T> = { value: T }\ntype Either<L, R> = Left(l: L) | Right(r: R)\n";
        let ok = |src: &str| ok(&format!("{types}{src}"));
        let fails = |src: &str, needle: &str| fails(&format!("{types}{src}"), needle);
        fails("fn f(x: Bag<Int>) -> Int { 1 }", "unknown type `Bag`");
        fails("fn f(b: Box) -> Int { 1 }", "`Box` takes 1 type argument, as in `Box<Int>`");
        fails("fn f(e: Either<Int>) -> Int { 1 }", "`Either` takes 2 type arguments, as in `Either<Text, Int>`");
        fails("fn f(m: Money<Int>) -> Int { 1 }", "`Money` does not take type arguments");
        fails("fn f(i: Item<Int>) -> Int { 1 }", "`Item` does not take type arguments");
        fails("fn f<T>(x: T<Int>) -> Int { 1 }", "`T` does not take type arguments");
        fails("fn f<Int>(x: Int) -> Int { x }", "`Int` is a type, so a type parameter needs another name");
        fails("fn f<Item>(x: Item) -> Int { 1 }", "`Item` is a type, so a type parameter needs another name");
        fails("fn f<Money>(x: Money) -> Int { 1 }", "`Money` is a type, so a type parameter needs another name");
        fails("fn f<T, T>(x: T) -> T { x }", "type parameter `T` is declared twice");
        fails("type Pairs<T> = List<T>", "`Pairs` is a name for another type, and such a name takes no type parameters");
        fails("type Loop<T> = { next: Loop<T>, value: T }", "type `Loop` has no values");
        // Whether a type has values can turn on the arguments it gives to another.
        fails("type Root = { node: Box<Root> }", "type `Root` has no values");
        ok("type Nest<T> = Value(value: T) | Again(inner: Nest<List<T>>)\ntype Root = { node: Nest<Root> }\nfn f(x: Root) -> Bool { x == x }");
        fails(&format!("fn f(x: {}Int{}) -> Int {{ 1 }}", "Box<".repeat(17), ">".repeat(17)), "this type nests more than 16 levels deep");
        ok(&format!("fn f(x: {}Int{}) -> Bool {{ x == x }}", "Box<".repeat(16), ">".repeat(16)));
        fails("fn main<T>() {}", "`main` takes no parameters");
        // A type may hold itself with other arguments than its own.
        ok("type Nest<T> = Stop | More(inner: Nest<List<T>>)\nfn levels<T>(n: Nest<T>) -> Int { match n { Stop => 0, More(inner) => 1 + levels(inner) } }\nfn same(n: Nest<Int>) -> Bool { n == n }");
    }

    const LIB: &str = "type Shape = Dot | Square(side: Int)\ntype Money = Int\nfn dot() -> Shape { Dot }\n\
                       fn area(s: Shape) -> Int { match s { Dot => 0, Square(side) => side * side } }\nfn half(x: Money) -> Money { x / 2 }\n\
                       law halves(x: Int) { x < 0 || half(x) * 2 <= x }\n";

    #[test]
    fn a_file_uses_what_it_declares_and_what_it_imports() {
        let check = |app: &str| program_errors(&[("app.writ", app), ("lib.writ", LIB)]);
        let none = Vec::<String>::new();
        // A function, a type with its cases, and a name given to a type.
        assert_eq!(check("import area, Shape, Money, half from \"lib.writ\"\nfn big(s: Shape, m: Money) -> Bool { area(s) > half(m) }\nfn unit() -> Shape { Square(1) }"), none);
        assert_eq!(check("import half from \"lib.writ\"\nfn quarter(x: Int) -> Int calls half example quarter(8) == 2"), none);
        // A value can be passed on without its type being named.
        assert_eq!(check("import area, dot from \"lib.writ\"\nfn zero() -> Int { area(dot()) }"), none);

        // Anything else of the other file is out of reach, however it is named.
        let hint = "`Shape` is not imported here [add it to the names imported from \"lib.writ\"]";
        assert_eq!(check("import dot from \"lib.writ\"\nfn f(s: Shape) -> Shape { dot() }"), [hint]);
        assert_eq!(check("import area from \"lib.writ\"\nfn f() -> Int { area(Square(2)) }"), [hint]);
        assert_eq!(check("import dot from \"lib.writ\"\nfn f() -> Int { match dot() { Dot => 0, _ => 1 } }"), [hint]);
        assert_eq!(check("import dot from \"lib.writ\"\nfn f() -> Int { let s: Shape = dot()\n 1 }"), [hint]);
        assert_eq!(check("import dot from \"lib.writ\"\nfn f() -> Int example f() == 0 || area(dot()) == 0 { 0 }"), ["`area` is not imported here [add it to the names imported from \"lib.writ\"]"]);
        assert_eq!(check("import dot from \"lib.writ\"\nfn f(x: Int) -> Int calls half example f(2) == 1\nfn g() -> Int { area(dot()) }").len(), 2);
        // Each missing name is reported once for a file.
        assert_eq!(check("import dot from \"lib.writ\"\nfn f() -> Int { half(half(2)) }\nfn g() -> Bool { dot() == dot() && half(1) == 0 }").len(), 1);
        // And an import that nothing uses is dead weight on the reader.
        assert_eq!(check("import area, half from \"lib.writ\"\nfn f() -> Int { half(2) }"), ["`area` is imported but never used"]);
    }

    #[test]
    fn an_import_names_what_the_other_file_declares() {
        let check = |app: &str| program_errors(&[("app.writ", app), ("lib.writ", LIB)]);
        assert_eq!(check("import nope from \"lib.writ\""), ["`nope` is not declared in lib.writ"]);
        assert_eq!(check("import Square from \"lib.writ\""), ["`Square` is not declared in lib.writ [it is a case of `Shape`; import `Shape`, and its cases come with it]"]);
        assert_eq!(check("import halves from \"lib.writ\""), ["`halves` is not declared in lib.writ [laws are not imported; a law is checked wherever it is declared]"]);
        assert_eq!(check("import half, half from \"lib.writ\"\nfn f() -> Int { half(2) }"), ["`half` is imported twice"]);
        let other = "import half from \"lib.writ\"\nfn third(x: Int) -> Int { half(x) / 2 }";
        let found = program_errors(&[("app.writ", "import half, third from \"other.writ\"\nfn f() -> Int { third(half(2)) }"), ("other.writ", other), ("lib.writ", LIB)]);
        assert_eq!(found, ["`half` is not declared in other.writ [it is declared in lib.writ]"]);
        // With no import from the file at all, the hint says where the name lives.
        let found = program_errors(&[("app.writ", "import third from \"other.writ\"\nfn f() -> Int { third(half(2)) }"), ("other.writ", other), ("lib.writ", LIB)]);
        assert_eq!(found, ["`half` is not imported here [it is declared in lib.writ; import it from there]"]);
    }

    #[test]
    fn the_files_of_a_program_share_their_names() {
        let check = |app: &str| program_errors(&[("app.writ", app), ("lib.writ", LIB)]);
        let rename = "the files of a program share their names; rename one of the two";
        let import = "import dot from \"lib.writ\"\nfn d() -> Bool { dot() == dot() }\n";
        assert_eq!(check(&format!("{import}fn half(x: Int) -> Int {{ x }}")), [format!("function `half` is also declared in app.writ [{rename}]")]);
        assert_eq!(check(&format!("{import}type Shape = {{ sides: Int }}")), [format!("type `Shape` is also declared in app.writ [{rename}]")]);
        assert_eq!(check(&format!("{import}law halves(x: Int) {{ x == x }}")), [format!("law `halves` is also declared in app.writ [{rename}]")]);
        // A file with a `main` is a program, not something to import from.
        let found = program_errors(&[("app.writ", "import one from \"tool.writ\"\nfn main() uses io { print(one()) }"), ("tool.writ", "fn one() -> Int { 1 }\nfn main() {}")]);
        assert_eq!(found, ["function `main` is also declared in app.writ [a file with a `main` is a program of its own; import from files that have none]"]);
        // Files may import from each other.
        let a = "import twice from \"b.writ\"\nfn once(x: Int) -> Int { x }\nfn four(x: Int) -> Int { twice(twice(x)) }";
        let b = "import once from \"a.writ\"\nfn twice(x: Int) -> Int { once(x) + once(x) }";
        assert_eq!(program_errors(&[("a.writ", a), ("b.writ", b)]), Vec::<String>::new());
    }

    #[test]
    fn computes_reachable_types_and_depths() {
        let full = format!("{}type Order = {{ items: List<Item>, shape: Option<Shape> }}", PRELUDE);
        let mut module = parse_module(&full).unwrap();
        let env = check_module(&mut module).unwrap();
        let reach: Vec<String> = env.reachable_types(&[Type::named("Order")]).into_iter().collect();
        assert_eq!(reach, ["Item", "Order", "Shape"]);
        assert_eq!(env.depths["Tree"], 1);
        assert_eq!(env.depths["Item"], 1);
        assert_eq!(env.depths["Order"], 1);
    }
}
