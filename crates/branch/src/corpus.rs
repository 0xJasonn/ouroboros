//! Stage 2B's queries written out as SMT-LIB, to measure a replacement checker against Z3's
//! integer encoding and against Bitwuzla on the same queries. Off unless
//! `OUROBOROS_BRANCH_CORPUS` names a directory.
//!
//! Each query goes to `<hash of its text>.smt2`, written once however often it recurs, with
//! Z3's answer on the integer encoding of [`crate::cuts`] and the in-house checker's in leading
//! comments: enumeration within [`BRANCH_WORK`] when the inputs are few enough bits, else the
//! solver. Z3 is asked only here, for the comparison; its answer is written, never used.

use std::{fs::OpenOptions, io::Write, path::PathBuf, sync::OnceLock, time::Instant};

use ouroboros_arith::Work;
use ouroboros_expr::{ExprId, ExprPool};

use crate::enumerate::{BRANCH_WORK, Enumerated, decide_within};
use crate::lift::Lifted;

static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();

/// Z3's budget for the recorded comparison, in `rlimit` units: Test77's `x ** 4` sides need
/// 40,000 to 45,000.
const Z3_RLIMIT: u32 = 100_000;

fn dir() -> Option<&'static PathBuf> {
    DIR.get_or_init(|| std::env::var_os("OUROBOROS_BRANCH_CORPUS").map(PathBuf::from))
        .as_ref()
}

/// Records `query` with Z3's answer, its search steps and the time taken, and the in-house
/// checker's.
#[expect(
    clippy::print_stderr,
    reason = "opt-in measurement tool with no caller to report to; a query lost silently would skew the corpus"
)]
pub(crate) fn record(pool: &ExprPool, query: &[ExprId]) {
    let Some(dir) = dir() else { return };
    let start = Instant::now();
    let (refuted, steps) = crate::cuts::refutes(pool, query, Z3_RLIMIT);
    let took = start.elapsed();
    let start = Instant::now();
    let enumerated = decide_within(pool, query, BRANCH_WORK);
    let (shadow, work) = match &enumerated {
        Some(Enumerated::Sat(_)) => ("sat", Work::default()),
        Some(Enumerated::Unsat) => ("unsat", Work::default()),
        None => {
            let (answer, work) = crate::lift::check(pool, query, crate::exact_limits(pool, query));
            let answer = match answer {
                Lifted::Sat(_) => "sat",
                Lifted::Unsat => "unsat",
                Lifted::Unknown => "unknown",
                Lifted::Spurious => "spurious",
            };
            (answer, work)
        }
    };
    let shadow_took = start.elapsed();
    let script = match ouroboros_smt::print_conjuncts(pool, query) {
        Ok(script) => script,
        Err(err) => return eprintln!("branch corpus: query not printed: {err}"),
    };
    let text = script.text();
    let path = dir.join(format!("{:016x}.smt2", ouroboros_smt::query_hash(text)));
    let answer = if refuted { "unsat" } else { "unknown" };
    let header = format!(
        "; z3-int: {answer}\n; z3-int-steps: {steps}\n; z3-int-micros: {}\n; nodes: {}\n\
         ; arith: {shadow}\n; arith-micros: {}\n; arith-conflicts: {}\n; arith-pivots: {}\n\
         ; arith-branches: {}\n; arith-lemmas: {}\n; enumerated: {}\n",
        took.as_micros(),
        pool.reachable_all(query).len(),
        shadow_took.as_micros(),
        work.conflicts,
        work.pivots,
        work.branches,
        work.lemmas,
        enumerated.is_some(),
    );
    // A query seen before is already on disk: keep the first answer.
    let written = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .and_then(|mut file| {
            file.write_all(header.as_bytes())
                .and_then(|()| file.write_all(text.as_bytes()))
        });
    if let Err(err) = written
        && err.kind() != std::io::ErrorKind::AlreadyExists
    {
        eprintln!("branch corpus: {}: {err}", path.display());
    }
}
