//! Writ: the reviewable spec is the source; the compiler derives the rest.

pub mod ast;
pub mod builtins;
pub mod check;
pub mod diag;
pub mod diff;
pub mod driver;
pub mod gen;
pub mod interp;
pub mod json;
pub mod lexer;
pub mod llm;
pub mod load;
pub mod lock;
pub mod parser;
pub mod printer;
pub mod search;
pub mod sha256;
pub mod spec;
pub mod types;
pub mod value;
pub mod verify;

/// Runs `f` on a thread with a stack large enough for the recursive
/// evaluator: deep recursion in a program becomes a fault, not a crash.
pub fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let thread = std::thread::Builder::new().stack_size(1 << 30).spawn(f).expect("cannot start the compiler thread");
    thread.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}
