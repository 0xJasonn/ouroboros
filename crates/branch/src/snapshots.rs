//! Branch checks written out as [`ouroboros_expr::snapshot`] files, the inputs of the
//! branch crate's benchmarks. Off unless `OUROBOROS_CHECK_SNAPSHOTS` names a directory.
//!
//! Every [`STRIDE`]th check of the run goes to `<its number>.snap`, numbered in the order
//! the checks ran: exploration is deterministic, so a run records the same checks each
//! time, and a sample spread over the whole run keeps a long run's files few. Checks that
//! [`crate::check_indexed`] refutes from its index alone are neither counted nor written. A
//! first comment line gives the check's answer, so a replay can be compared with it.

use std::{
    fs,
    path::PathBuf,
    sync::OnceLock,
    sync::atomic::{AtomicU64, Ordering},
};

use ouroboros_expr::{ExprId, ExprPool, Model};

use crate::Feasibility;

/// One check in this many is written.
const STRIDE: u64 = 8;

static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
static CHECKS: AtomicU64 = AtomicU64::new(0);

/// The answer's word in a snapshot's first line.
pub(crate) fn answer_word(answer: &Feasibility) -> &'static str {
    match answer {
        Feasibility::Infeasible => "infeasible",
        Feasibility::Feasible(_) => "feasible",
        Feasibility::Inconclusive => "inconclusive",
    }
}

/// Writes the check of `cond` on `path` from `witness`, which gave `answer`, if it is one
/// of the sample.
#[expect(
    clippy::print_stderr,
    reason = "opt-in measurement tool with no caller to report to; a check lost silently would skew the sample"
)]
pub(crate) fn record(
    pool: &ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    answer: &Feasibility,
) {
    let Some(dir) = DIR
        .get_or_init(|| std::env::var_os("OUROBOROS_CHECK_SNAPSHOTS").map(PathBuf::from))
        .as_ref()
    else {
        return;
    };
    let number = CHECKS.fetch_add(1, Ordering::Relaxed);
    if !number.is_multiple_of(STRIDE) {
        return;
    }
    let file = dir.join(format!("{number:08}.snap"));
    let text = format!(
        "# answer {}\n{}",
        answer_word(answer),
        ouroboros_expr::snapshot::write(pool, path, cond, witness)
    );
    if let Err(err) = fs::create_dir_all(dir).and_then(|()| fs::write(&file, text)) {
        eprintln!("check snapshots: {}: {err}", file.display());
    }
}
