//! The branch checker and the expression work under it, timed on recorded branch checks:
//! the snapshots `OUROBOROS_CHECK_SNAPSHOTS` writes (see the crate's `snapshots` module),
//! one subdirectory per recorded run, read from the directory `OUROBOROS_SNAPSHOTS` names.
//!
//! Each run contributes up to [`PER_RUN`] snapshots spread evenly over its files, and each
//! benchmark times the whole sample, so a change is measured on the mix a real run sees.
//! Before timing, every sampled check is replayed and must give the answer it was recorded
//! with: a benchmark of a changed checker that answers differently measures nothing.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::print_stderr,
    reason = "a benchmark: bad input should stop it loudly, and it reports to the terminal"
)]

use std::path::{Path, PathBuf};

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use ouroboros_branch::{Bounds, Budget, Feasibility, Stage2, check_counting};
use ouroboros_expr::snapshot::{self, Snapshot};

/// Snapshots sampled from each recorded run.
const PER_RUN: usize = 40;

struct Run {
    name: String,
    checks: Vec<Snapshot>,
}

fn answer_word(answer: &Feasibility) -> &'static str {
    match answer {
        Feasibility::Infeasible => "infeasible",
        Feasibility::Feasible(_) => "feasible",
        Feasibility::Inconclusive => "inconclusive",
    }
}

fn sorted_entries(dir: &Path) -> Vec<PathBuf> {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|err| panic!("{}: {err}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .collect();
    entries.sort();
    entries
}

fn runs() -> Vec<Run> {
    let Some(root) = std::env::var_os("OUROBOROS_SNAPSHOTS") else {
        eprintln!("OUROBOROS_SNAPSHOTS names no directory of recorded runs: nothing to time");
        return Vec::new();
    };
    let mut runs = Vec::new();
    for dir in sorted_entries(Path::new(&root))
        .into_iter()
        .filter(|p| p.is_dir())
    {
        let files: Vec<PathBuf> = sorted_entries(&dir)
            .into_iter()
            .filter(|p| p.extension().is_some_and(|e| e == "snap"))
            .collect();
        let step = files.len().div_ceil(PER_RUN).max(1);
        let mut checks = Vec::new();
        for file in files.iter().step_by(step) {
            let text = std::fs::read_to_string(file).unwrap();
            let expected = text
                .lines()
                .next()
                .and_then(|line| line.strip_prefix("# answer "))
                .unwrap_or_else(|| panic!("{}: no answer line", file.display()))
                .to_owned();
            let check =
                snapshot::read(&text).unwrap_or_else(|err| panic!("{}: {err}", file.display()));
            let answer = check_counting(
                &check.pool,
                &check.path,
                &check.witness,
                check.cond,
                Budget::default(),
                &mut Stage2::default(),
            );
            assert_eq!(
                answer_word(&answer),
                expected,
                "{}: the replayed check answers differently",
                file.display()
            );
            checks.push(check);
        }
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        eprintln!("{name}: {} of {} snapshots", checks.len(), files.len());
        runs.push(Run { name, checks });
    }
    runs
}

fn benches(c: &mut Criterion) {
    let runs = runs();
    for run in &runs {
        let mut group = c.benchmark_group(&run.name);
        group.sample_size(10);
        group.bench_function("check", |b| {
            b.iter(|| {
                for check in &run.checks {
                    check_counting(
                        &check.pool,
                        &check.path,
                        &check.witness,
                        check.cond,
                        Budget::default(),
                        &mut Stage2::default(),
                    );
                }
            });
        });
        group.bench_function("bounds", |b| {
            b.iter(|| {
                for check in &run.checks {
                    Bounds::new(&check.pool, &check.path);
                }
            });
        });
        group.bench_function("reachable", |b| {
            b.iter(|| {
                for check in &run.checks {
                    let mut roots = check.path.clone();
                    roots.push(check.cond);
                    check.pool.reachable_all(&roots);
                }
            });
        });
        group.bench_function("intern", |b| {
            b.iter(|| {
                for check in &run.checks {
                    check.replay().unwrap();
                }
            });
        });
        group.bench_function("constants", |b| {
            b.iter_batched(
                || {
                    run.checks
                        .iter()
                        .map(|check| check.pool.clone())
                        .collect::<Vec<_>>()
                },
                |mut pools| {
                    for (check, pool) in run.checks.iter().zip(&mut pools) {
                        pool.with_constants(&check.path, &[check.cond]).unwrap();
                    }
                },
                BatchSize::LargeInput,
            );
        });
        group.finish();
    }
}

criterion_group!(snapshot_benches, benches);
criterion_main!(snapshot_benches);
