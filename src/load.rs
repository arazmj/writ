//! Programs of several files.
//!
//! A program is its root file and every file that one imports from, directly
//! or not. They are read and parsed here into one module. The files of a
//! program share their names; an `import` says which of another file's names
//! a file uses, and the checker holds the file to it.

use crate::ast::{Decl, Module};
use crate::diag::{Diag, Span};
use crate::parser::parse_file;
use std::path::{Component, Path};

/// Reads a file by its path, or says why it cannot be read.
pub type Read<'a> = &'a dyn Fn(&str) -> Result<String, String>;

/// A reader over files held in memory: for tests, and for a program given as text.
pub fn in_memory<'a>(files: &'a [(&'a str, &'a str)]) -> impl Fn(&str) -> Result<String, String> + 'a {
    move |path| files.iter().find(|(name, _)| *name == path).map(|(_, text)| text.to_string()).ok_or_else(|| "there is no such file".to_string())
}

pub struct Source {
    pub path: String,
    pub text: String,
    /// The text of its lock file, where it has one.
    pub lock: Option<String>,
    /// Where the file starts among the spans of the program.
    base: u32,
}

/// The files of a program, the root first.
pub struct Sources {
    pub files: Vec<Source>,
}

impl Sources {
    /// Renders a diagnostic with the line it points at, in the file that line is in.
    pub fn render(&self, d: &Diag) -> String {
        let file = self.files.iter().rev().find(|file| file.base <= d.span.start).unwrap_or(&self.files[0]);
        let span = Span { start: d.span.start - file.base, end: d.span.end - file.base };
        Diag { span, ..d.clone() }.render(&file.text, &file.path)
    }

    pub fn render_all(&self, diags: &[Diag]) -> String {
        diags.iter().map(|d| self.render(d)).collect::<Vec<_>>().join("\n")
    }

    fn add(&mut self, path: String, text: String, read: Read) {
        // A gap of one keeps the end of a file apart from the start of the next.
        let base = self.files.last().map_or(0, |last| last.base + last.text.len() as u32 + 1);
        let lock = read(&format!("{}.lock", path)).ok();
        self.files.push(Source { path, text, lock, base });
    }
}

/// The file that `path` names when the file `from` imports from it: relative
/// to the directory of `from`, with `.` and `..` worked out, so that a file
/// reached in two ways is one file. Its parts are joined with `/` on every
/// platform.
fn resolve(from: &str, path: &str) -> String {
    let dir = Path::new(from).parent().unwrap_or(Path::new(""));
    let mut parts: Vec<Component> = Vec::new();
    for part in dir.components().chain(Path::new(path).components()) {
        match (part, parts.last()) {
            (Component::CurDir, _) => {}
            (Component::ParentDir, Some(Component::Normal(_))) => {
                parts.pop();
            }
            // Nothing is above the root of a file system.
            (Component::ParentDir, Some(Component::RootDir | Component::Prefix(_))) => {}
            _ => parts.push(part),
        }
    }
    let mut out = String::new();
    let mut after_name = false;
    for part in parts {
        match part {
            Component::RootDir => out.push('/'),
            _ => out.push_str(&format!("{}{}", if after_name { "/" } else { "" }, part.as_os_str().to_string_lossy())),
        }
        after_name = matches!(part, Component::Normal(_) | Component::ParentDir);
    }
    out
}

/// Reads the program whose root file is `root` into one module: the
/// declarations of the root, then those of the files it imports from, each
/// file once. Files may import from each other.
pub fn load(root: &str, read: Read) -> Result<(Module, Sources), String> {
    let text = read(root).map_err(|e| format!("error: cannot read {}: {}\n", root, e))?;
    let mut sources = Sources { files: Vec::new() };
    sources.add(root.to_string(), text, read);
    // What each file is called once its path is worked out; the root keeps the name it was given.
    let mut names = vec![resolve(root, &Path::new(root).file_name().map(|name| name.to_string_lossy().to_string()).unwrap_or_default())];
    let mut module = Module::default();
    for index in 0.. {
        let Some(file) = sources.files.get(index) else { break };
        let mut parsed = parse_file(&file.text, file.path.clone(), file.base).map_err(|d| sources.render(&d))?;
        for decl in &mut parsed.decls {
            let Decl::Import(import) = decl else { continue };
            let at = import.path_span;
            let fail = |sources: &Sources, msg: String| sources.render(&Diag::new(at, msg));
            if import.path.starts_with('/') || import.path.contains('\\') {
                return Err(fail(&sources, "the path of an import is relative to the file that imports, with `/` between its parts".to_string()));
            }
            let name = resolve(&names[index], &import.path);
            import.target = match names.iter().position(|known| *known == name) {
                Some(found) if found == index => return Err(fail(&sources, "a file cannot import from itself".to_string())),
                Some(found) => found,
                None => {
                    let text = read(&name).map_err(|e| fail(&sources, format!("cannot read {}: {}", name, e)))?;
                    sources.add(name.clone(), text, read);
                    names.push(name);
                    names.len() - 1
                }
            };
        }
        module.decls.append(&mut parsed.decls);
        module.files.append(&mut parsed.files);
    }
    Ok((module, sources))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_paths_are_relative_to_the_importing_file() {
        assert_eq!(resolve("app.writ", "shop.writ"), "shop.writ");
        assert_eq!(resolve("examples/app.writ", "shop.writ"), "examples/shop.writ");
        assert_eq!(resolve("examples/app.writ", "./lib/../shop.writ"), "examples/shop.writ");
        assert_eq!(resolve("./examples/app.writ", "../lib/money.writ"), "lib/money.writ");
        assert_eq!(resolve("./app.writ", "../../x.writ"), "../../x.writ");
        assert_eq!(resolve("../a/app.writ", "../../x.writ"), "../../x.writ");
        assert_eq!(resolve("/tmp/x/app.writ", "../shop.writ"), "/tmp/shop.writ");
        assert_eq!(resolve("/app.writ", "../shop.writ"), "/shop.writ");
        assert_eq!(resolve("a//b/./app.writ", "shop.writ"), "a/b/shop.writ");
        // On Windows a path has a root of its own kind, which stays as it is.
        #[cfg(windows)]
        {
            assert_eq!(resolve("examples\\app.writ", "lib/shop.writ"), "examples/lib/shop.writ");
            assert_eq!(resolve("C:\\work\\app.writ", "lib/shop.writ"), "C:/work/lib/shop.writ");
            assert_eq!(resolve("C:\\work\\app.writ", "../../shop.writ"), "C:/shop.writ");
            assert_eq!(resolve("\\\\server\\share\\work\\app.writ", "../shop.writ"), "\\\\server\\share/shop.writ");
        }
    }

    #[test]
    fn a_program_is_its_root_and_what_that_imports() {
        let files = [
            ("src/app.writ", "import double from \"lib/math.writ\"\nimport Shape from \"./shapes.writ\"\nfn main() {}\n"),
            ("src/lib/math.writ", "import Shape from \"../shapes.writ\"\nfn double(x: Int) -> Int { x + x }\n"),
            // Files may import from each other, and a file is read once.
            ("src/shapes.writ", "import double from \"lib/math.writ\"\ntype Shape = Dot | Square(side: Int)\n"),
            ("src/lib/math.writ.lock", "writ_lock 1\n"),
        ];
        let (module, sources) = load("./src/app.writ", &in_memory(&[("./src/app.writ", files[0].1), files[1], files[2], files[3]])).unwrap();
        let paths: Vec<&str> = module.files.iter().map(|file| file.path.as_str()).collect();
        assert_eq!(paths, ["./src/app.writ", "src/lib/math.writ", "src/shapes.writ"]);
        assert_eq!(sources.files.iter().map(|file| file.lock.is_some()).collect::<Vec<_>>(), [false, true, false]);
        let targets: Vec<(usize, usize)> = module.imports().map(|import| (module.file_of(import.span), import.target)).collect();
        assert_eq!(targets, [(0, 1), (0, 2), (1, 2), (2, 1)]);
        assert_eq!(module.file_of(module.find_fn("main").unwrap().name_span), 0);
        assert_eq!(module.file_of(module.find_fn("double").unwrap().name_span), 1);
        assert_eq!(module.file_of(module.types().next().unwrap().name_span), 2);
        // A diagnostic is rendered in the file its span lies in.
        let d = Diag::new(module.find_fn("double").unwrap().name_span, "here");
        assert!(sources.render(&d).contains("  --> src/lib/math.writ:2:4\n"), "{}", sources.render(&d));
    }

    #[test]
    fn what_cannot_be_loaded_is_reported_where_it_is_asked_for() {
        let failure = |files: &[(&str, &str)]| load("app.writ", &in_memory(files)).err().unwrap();
        assert_eq!(failure(&[]), "error: cannot read app.writ: there is no such file\n");
        let err = failure(&[("app.writ", "fn main() {}\nimport f from \"lib.writ\"\n")]);
        assert!(err.starts_with("error: cannot read lib.writ: there is no such file\n  --> app.writ:2:15\n"), "{err}");
        let err = failure(&[("app.writ", "import f from \"lib.writ\"\n"), ("lib.writ", "fn f() {\n  let\n}\n")]);
        assert!(err.contains("  --> lib.writ:3:1\n"), "{err}");
        let err = failure(&[("app.writ", "import f from \"./app.writ\"\n")]);
        assert!(err.starts_with("error: a file cannot import from itself\n"), "{err}");
        for path in ["/etc/lib.writ", "lib\\\\math.writ"] {
            let err = failure(&[("app.writ", &format!("import f from \"{}\"\n", path))]);
            assert!(err.starts_with("error: the path of an import is relative to the file that imports"), "{err}");
        }
    }
}
