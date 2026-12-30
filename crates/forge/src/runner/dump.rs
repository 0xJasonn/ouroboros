//! `--dump-smt-queries DIR` and `--dump-path-conditions DIR`: the run's final queries and its
//! paths' conditions as SMT-LIB files, written as the run makes them, as halmos's
//! `--dump-smt-queries` keeps its queries.
//!
//! Each goes to `DIR/<contract>/<test>/<n>-<what>.smt2`, `n` counting the run's queries, those
//! without a file too, or its path conditions, the test being the one running, or `invariants` for
//! a contract's search.
//!
//! - A query is the script printed for the solvers, once its answer is used, with comments
//!   first saying what it asks (`reach`: whether some input takes a path; `fails`: whether
//!   some input takes a path and fails its check there) and how it was answered.
//! - Beside them, `decisions.tsv` has a row for every query the test decided, `n`, `purpose`,
//!   `answer`, `by`, `ms` and `file`: most are answered before any script is printed, by the
//!   path's witness (`witness`), by eliminating or enumerating its variables (`elimination`,
//!   `enumeration`), and have no file (`-`); the branch checker's `unsat` and the solvers'
//!   answers name theirs.
//! - A path condition is the conjunction of the constraints a path took, each asserted on
//!   its own as `c<i>`, with comments saying what the path ran and how it ended, then each
//!   constraint written out readably, infix, with its variables by name. Run in a solver it
//!   asks whether any input takes the path; an `unsat` answer comes with the constraints that
//!   clash.

use std::fmt::Write as _;
use std::path::{Path as FsPath, PathBuf};
use std::sync::{Mutex, MutexGuard, PoisonError};

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Node, Width};
use ouroboros_smt::print_named;

use crate::progress;

/// Where one kind of file goes, and how many queries or path conditions there were.
struct Dump {
    dir: PathBuf,
    written: usize,
}

static QUERIES: Mutex<Option<Dump>> = Mutex::new(None);

static PATHS: Mutex<Option<Dump>> = Mutex::new(None);

fn lock(dump: &'static Mutex<Option<Dump>>) -> MutexGuard<'static, Option<Dump>> {
    dump.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Writes the run's final queries under `dir`.
///
/// # Errors
///
/// When `dir` can't be created.
pub fn enable_queries(dir: &FsPath) -> Result<(), String> {
    enable(&QUERIES, dir, "--dump-smt-queries")
}

/// Writes the run's path conditions under `dir`.
///
/// # Errors
///
/// When `dir` can't be created.
pub fn enable_paths(dir: &FsPath) -> Result<(), String> {
    enable(&PATHS, dir, "--dump-path-conditions")
}

fn enable(dump: &'static Mutex<Option<Dump>>, dir: &FsPath, flag: &str) -> Result<(), String> {
    std::fs::create_dir_all(dir).map_err(|error| format!("{flag} {}: {error}", dir.display()))?;
    *lock(dump) = Some(Dump {
        dir: dir.to_owned(),
        written: 0,
    });
    Ok(())
}

/// Whether queries are written.
pub(crate) fn queries_enabled() -> bool {
    lock(&QUERIES).is_some()
}

/// Whether path conditions are written.
pub(crate) fn paths_enabled() -> bool {
    lock(&PATHS).is_some()
}

/// A query's answer, for `decisions.tsv`.
pub(crate) struct Decision<'a> {
    pub(crate) purpose: &'a str,
    /// `sat`, `unsat`, `unknown` or `sat-abstracted`.
    pub(crate) answer: &'a str,
    pub(crate) by: &'a str,
    pub(crate) took: std::time::Duration,
}

/// Records `decision` in its test's `decisions.tsv`, and writes `script`, the query, with
/// `header`, each line a comment, as a `<purpose>-<answer>` file, if there is one.
pub(crate) fn decision(decision: &Decision<'_>, script: Option<(&[String], &str)>) {
    let mut dump = lock(&QUERIES);
    let Some(dump) = dump.as_mut() else {
        return;
    };
    let dir = dump.test_dir();
    dump.written += 1;
    let n = dump.written;
    let file = script.map_or_else(
        || String::from("-"),
        |(header, script)| {
            let what = format!("{}-{}", decision.purpose, decision.answer);
            dump.write_file(&dir, &what, header, script)
        },
    );
    let table = dir.join("decisions.tsv");
    let mut text = String::new();
    if !table.exists() {
        text.push_str("n\tpurpose\tanswer\tby\tms\tfile\n");
    }
    let _ = writeln!(
        text,
        "{n}\t{}\t{}\t{}\t{}\t{file}",
        decision.purpose,
        decision.answer,
        decision.by,
        decision.took.as_millis()
    );
    let appended = std::fs::create_dir_all(&dir).and_then(|()| {
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&table)
            .and_then(|mut out| std::io::Write::write_all(&mut out, text.as_bytes()))
    });
    if let Err(error) = appended {
        progress::event(&format!("couldn't write {}: {error}", table.display()));
    }
}

/// Writes the condition `constraints` make, with `header`, as an `<ending>` file.
pub(crate) fn path(pool: &ExprPool, constraints: &[ExprId], ending: &str, header: &[String]) {
    if constraints.is_empty() {
        let body = "; no constraints: every input takes the path\n";
        write(&PATHS, ending, header, body);
        return;
    }
    let mut body = String::new();
    for (index, &constraint) in constraints.iter().enumerate() {
        let _ = writeln!(body, "; c{index}: {}", readable(pool, constraint));
    }
    body.push('\n');
    match print_named(pool, constraints, &[]) {
        Ok(script) => body.push_str(script.text()),
        Err(error) => {
            let _ = writeln!(body, "; could not print the constraints: {error}");
        }
    }
    write(&PATHS, ending, header, &body);
}

fn write(dump: &'static Mutex<Option<Dump>>, what: &str, header: &[String], body: &str) {
    let mut dump = lock(dump);
    let Some(dump) = dump.as_mut() else {
        return;
    };
    let dir = dump.test_dir();
    dump.written += 1;
    dump.write_file(&dir, what, header, body);
}

impl Dump {
    /// The directory of the test running.
    fn test_dir(&self) -> PathBuf {
        let (contract, test) = progress::current();
        self.dir.join(file_name(&contract)).join(file_name(&test))
    }

    /// Writes `header`, each line a comment, then `body` to the `<written>-<what>` file in
    /// `dir`, and returns the file's name.
    fn write_file(&self, dir: &FsPath, what: &str, header: &[String], body: &str) -> String {
        let name = format!("{:06}-{}.smt2", self.written, file_name(what));
        let file = dir.join(&name);
        let mut text = String::new();
        for line in header {
            let _ = writeln!(text, "; {line}");
        }
        text.push_str(body);
        if let Err(error) = std::fs::create_dir_all(dir).and_then(|()| std::fs::write(&file, text))
        {
            progress::event(&format!("couldn't write {}: {error}", file.display()));
        }
        name
    }
}

/// The most nodes [`readable`] writes of one constraint; past them it writes `…`. Shared
/// subterms are written each time they occur, so a constraint over storage can be far larger
/// written out than in the pool.
const READABLE_NODES: usize = 400;

/// `id` written out with its variables by name, infix where the operation reads that way:
/// `&&`, `||`, `!`, `==`, `<` and `<s` (signed), `+`, `-`, `*`, `/` and `/s`, `%` and `%s`,
/// `**`, `&`, `|`, `^` and `~`; `c ? a : b`; `x[hi:lo]` for bits `hi` down to `lo`; `a[i]` for
/// an array read and `a{i := v}` for a write; any other operation as `name(args)`. A
/// number below 2^64 - 1 is decimal, a larger one or an address hex.
pub(crate) fn readable(pool: &ExprPool, id: ExprId) -> String {
    let mut out = String::new();
    let mut budget = READABLE_NODES;
    write_readable(pool, id, &mut budget, &mut out);
    out
}

fn write_readable(pool: &ExprPool, id: ExprId, budget: &mut usize, out: &mut String) {
    if *budget == 0 {
        out.push('…');
        return;
    }
    *budget -= 1;
    let call = |name: &str, args: &[ExprId], budget: &mut usize, out: &mut String| {
        out.push_str(name);
        out.push('(');
        for (index, &arg) in args.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            write_readable(pool, arg, budget, out);
        }
        out.push(')');
    };
    let infix = |op: &str, a: ExprId, b: ExprId, budget: &mut usize, out: &mut String| {
        out.push('(');
        write_readable(pool, a, budget, out);
        let _ = write!(out, " {op} ");
        write_readable(pool, b, budget, out);
        out.push(')');
    };
    match pool.node(id) {
        &Node::Bool(value) => out.push_str(if value { "true" } else { "false" }),
        &Node::Const { value, width } => {
            let value = pool.constant(value);
            if value < U256::from(u64::MAX) && width != Width::ADDRESS {
                out.push_str(&value.to_string());
            } else {
                let _ = write!(out, "{value:#x}");
            }
        }
        &Node::Var(var) => out.push_str(pool.var_name(var)),
        &Node::Not(a) => {
            out.push('!');
            write_readable(pool, a, budget, out);
        }
        &Node::BvNot(a) => {
            out.push('~');
            write_readable(pool, a, budget, out);
        }
        &Node::And(a, b) => infix("&&", a, b, budget, out),
        &Node::Or(a, b) => infix("||", a, b, budget, out),
        &Node::Eq(a, b) => infix("==", a, b, budget, out),
        &Node::Ult(a, b) => infix("<", a, b, budget, out),
        &Node::Slt(a, b) => infix("<s", a, b, budget, out),
        &Node::Ite(c, a, b) => {
            out.push('(');
            write_readable(pool, c, budget, out);
            out.push_str(" ? ");
            write_readable(pool, a, budget, out);
            out.push_str(" : ");
            write_readable(pool, b, budget, out);
            out.push(')');
        }
        &Node::Bin(op, a, b) => {
            let symbol = match op {
                BinOp::Add => Some("+"),
                BinOp::Sub => Some("-"),
                BinOp::Mul => Some("*"),
                BinOp::And => Some("&"),
                BinOp::Or => Some("|"),
                BinOp::Xor => Some("^"),
                BinOp::Div => Some("/"),
                BinOp::SDiv => Some("/s"),
                BinOp::Mod => Some("%"),
                BinOp::SMod => Some("%s"),
                BinOp::Exp => Some("**"),
                BinOp::Shl | BinOp::Shr | BinOp::Sar | BinOp::Byte | BinOp::SignExtend => None,
            };
            match symbol {
                Some(symbol) => infix(symbol, a, b, budget, out),
                None => call(&format!("{op:?}").to_lowercase(), &[a, b], budget, out),
            }
        }
        &Node::Clz(a) => call("clz", &[a], budget, out),
        &Node::AddMod(a, b, m) => call("addmod", &[a, b, m], budget, out),
        &Node::MulMod(a, b, m) => call("mulmod", &[a, b, m], budget, out),
        &Node::MulHigh(a, b) => call("mulhigh", &[a, b], budget, out),
        &Node::MulDiv(a, b, d) => call("muldiv", &[a, b, d], budget, out),
        &Node::Concat(hi, lo) => call("concat", &[hi, lo], budget, out),
        &Node::Extract { hi, lo, arg } => {
            write_readable(pool, arg, budget, out);
            let _ = write!(out, "[{hi}:{lo}]");
        }
        &Node::ZeroExtend { by: _, arg } => call("zext", &[arg], budget, out),
        &Node::ConstArray { index: _, value } => call("const", &[value], budget, out),
        &Node::Select { array, index } => {
            write_readable(pool, array, budget, out);
            out.push('[');
            write_readable(pool, index, budget, out);
            out.push(']');
        }
        &Node::Store {
            array,
            index,
            value,
        } => {
            write_readable(pool, array, budget, out);
            out.push('{');
            write_readable(pool, index, budget, out);
            out.push_str(" := ");
            write_readable(pool, value, budget, out);
            out.push('}');
        }
        Node::Apply { fun, args } => {
            let name = &pool.fun(*fun).name;
            call(name, pool.args(*args), budget, out);
        }
    }
}

/// `name` with what a file name can't hold, or shouldn't, as `_`.
fn file_name(name: &str) -> String {
    let name: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '(' | ')' | ',') {
                c
            } else {
                '_'
            }
        })
        .collect();
    if name.is_empty() {
        String::from("_")
    } else {
        name
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use ouroboros_expr::Sort;

    #[test]
    fn a_constraint_reads_infix_with_its_variables_by_name() {
        let mut pool = ExprPool::new();
        let n = pool.var("n", Sort::BitVec(Width::WORD)).unwrap();
        let ten = pool.word(U256::from(10));
        let sum = pool.bin(BinOp::Add, n, ten).unwrap();
        let below = pool.ult(sum, ten).unwrap();
        assert_eq!(readable(&pool, below), "((n + 10) < 10)");
        let who = pool.var("who", Sort::BitVec(Width::ADDRESS)).unwrap();
        let dead = pool.bv_const(U256::from(0xdead), Width::ADDRESS).unwrap();
        let is = pool.eq(who, dead).unwrap();
        assert_eq!(readable(&pool, is), "(who == 0xdead)");
    }

    #[test]
    fn a_constraint_past_the_budget_is_cut() {
        let mut pool = ExprPool::new();
        let mut sum = pool.var("x0", Sort::BitVec(Width::WORD)).unwrap();
        for index in 1..=READABLE_NODES {
            let next = pool
                .var(&format!("x{index}"), Sort::BitVec(Width::WORD))
                .unwrap();
            sum = pool.bin(BinOp::Add, sum, next).unwrap();
        }
        let shown = readable(&pool, sum);
        assert!(shown.contains('…'), "{shown}");
        assert!(!shown.contains(&format!("x{READABLE_NODES}")), "{shown}");
    }

    #[test]
    fn a_file_name_keeps_a_signature_and_drops_separators() {
        assert_eq!(
            file_name("check_x(uint256,address)"),
            "check_x(uint256,address)"
        );
        assert_eq!(file_name("a/b c"), "a_b_c");
        assert_eq!(file_name(""), "_");
    }
}
