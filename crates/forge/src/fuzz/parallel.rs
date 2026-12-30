//! `fuzz --jobs N`: N campaigns at once, each on a thread of its own.
//!
//! Each worker builds its whole campaign inside its thread: interpreter, tree of states,
//! coverage and picks, from its own seed, so nothing a call touches is shared and a call
//! takes no lock. They share the call budget and the verdicts: an invariant one worker fails
//! stops being checked by the rest. The first worker is the lead: it alone runs the symbolic
//! worker and the domains helper, and reports progress and `--diagnose` events. The domains
//! the helper finds go to every worker, which draws from them as the lead does. Every
//! worker's lines go to the LCOV report, and its paths to `paths.json`. Runs with more than
//! one worker don't repeat.

use std::cmp::Reverse;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Mutex, PoisonError};
use std::thread;

use alloy_primitives::{U256, keccak256};

use super::domains::{Book, Shelf};
use super::objective::Shared;
use super::{Check, Ran, Settings, campaign};
use crate::artifacts::{Artifact, Index};
use crate::runner::{Options, Verdict};
use crate::{diagnose, progress};

/// Each worker's stack, as the main thread's would be, which runs a campaign of one.
const STACK: usize = 8 << 20;

/// What the workers share.
pub(super) struct Hub {
    calls: AtomicU64,
    /// By check, in the order every worker lists them: whether a worker failed it.
    failed: Vec<AtomicBool>,
    /// How many times the lead has shared its domains, and the last it shared.
    shared: AtomicU64,
    shelf: Mutex<Shelf>,
    /// For an objective's campaigns, the best sequence any has found.
    pub(super) best: Shared,
}

impl Hub {
    fn new(checks: usize) -> Self {
        Self {
            calls: AtomicU64::new(0),
            failed: (0..checks).map(|_| AtomicBool::new(false)).collect(),
            shared: AtomicU64::new(0),
            shelf: Mutex::new(Shelf::default()),
            best: Shared::default(),
        }
    }

    /// The calls every worker has made.
    pub(super) fn calls(&self) -> u64 {
        self.calls.load(Ordering::Relaxed)
    }

    /// Takes one of the `budget` calls for the caller to make: whether one was left. The
    /// count runs past the budget by the refusals, but the calls made, which each worker
    /// counts for itself, add up to it exactly.
    pub(super) fn reserve(&self, budget: u64) -> bool {
        self.calls.fetch_add(1, Ordering::Relaxed) < budget
    }

    /// Takes `calls` of the `budget` calls for the caller to make, if that many are left: all
    /// of them or none.
    pub(super) fn reserve_all(&self, calls: u64, budget: u64) -> bool {
        self.calls
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |made| {
                made.checked_add(calls).filter(|&made| made <= budget)
            })
            .is_ok()
    }

    /// Shares the failures in `checks` and takes the others': a check another worker failed
    /// is decided elsewhere, and this worker stops checking it.
    pub(super) fn sync(&self, checks: &mut [Check<'_>]) {
        for (check, failed) in checks.iter_mut().zip(&self.failed) {
            if matches!(check.verdict, Some(Verdict::Fail { .. })) {
                failed.store(true, Ordering::Relaxed);
            } else if check.verdict.is_none() && failed.load(Ordering::Relaxed) {
                check.elsewhere = true;
            }
        }
    }

    /// Shares `book`'s domains, the lead's, with the other workers.
    pub(super) fn share(&self, book: &Book) {
        *self.shelf.lock().unwrap_or_else(PoisonError::into_inner) = book.shelf();
        self.shared.fetch_add(1, Ordering::Release);
    }

    /// The lead's domains into `book` if it shared any since `seen`, the share count the
    /// worker last took, which moves on to the current one.
    pub(super) fn stock(&self, seen: &mut u64, book: &mut Book) {
        let shared = self.shared.load(Ordering::Acquire);
        if shared != *seen {
            *seen = shared;
            book.stock(
                self.shelf
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .clone(),
            );
        }
    }
}

/// Worker `worker`'s seed: the run's for the first, so that a run of one worker is a run
/// without `--jobs`, and a hash of the run's and the worker's number for the rest, so that
/// no worker repeats another seed's first worker, as `seed + worker` would.
fn seed(seed: u64, worker: usize) -> u64 {
    if worker == 0 {
        return seed;
    }
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&seed.to_be_bytes());
    bytes[8..].copy_from_slice(&(worker as u64).to_be_bytes());
    let [word, ..] = U256::from_be_bytes(keccak256(bytes).0).into_limbs();
    word
}

/// The campaigns behind [`super::run`]: `settings.jobs` of them, their verdicts merged into
/// `checks`. A check fails if any worker failed it, with the shortest counterexample any
/// found, and an objective's largest value is the largest any found; the calls and states are every worker's.
pub(super) fn campaigns(
    artifact: &Artifact,
    index: &Index,
    options: &Options,
    settings: Settings,
    checks: &mut [Check<'_>],
) -> Result<Ran, String> {
    let jobs = settings.jobs.max(1);
    if jobs == 1 {
        return campaign(artifact, index, options, settings, checks, None);
    }
    let hub = Hub::new(checks.len());
    let mut copies: Vec<Vec<Check<'_>>> = (0..jobs).map(|_| checks.to_vec()).collect();
    let results: Vec<Result<Ran, String>> = thread::scope(|scope| {
        let handles: Vec<_> = copies
            .iter_mut()
            .enumerate()
            .map(|(worker, copy)| {
                let settings = Settings {
                    seed: seed(settings.seed, worker),
                    max_tree_bytes: settings.max_tree_bytes / jobs,
                    symbolic_worker: settings.symbolic_worker && worker == 0,
                    ..settings
                };
                let hub = &hub;
                thread::Builder::new()
                    .name(format!("fuzz-{worker}"))
                    .stack_size(STACK)
                    .spawn_scoped(scope, move || {
                        if worker > 0 {
                            diagnose::mute_thread();
                            progress::mute_thread();
                        }
                        campaign(
                            artifact,
                            index,
                            options,
                            settings,
                            copy,
                            Some((hub, worker)),
                        )
                    })
            })
            .collect();
        handles
            .into_iter()
            .map(|handle| match handle {
                Ok(handle) => handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                Err(error) => Err(format!("a fuzz worker didn't start: {error}")),
            })
            .collect()
    });
    merge(checks, &mut copies, results)
}

/// The workers' `results` as one, and their copies' verdicts in `checks`.
fn merge(
    checks: &mut [Check<'_>],
    copies: &mut [Vec<Check<'_>>],
    results: Vec<Result<Ran, String>>,
) -> Result<Ran, String> {
    let mut merged: Option<Ran> = None;
    for result in results {
        // A harness that can't be built fails every worker alike.
        let ran = result?;
        match &mut merged {
            None => merged = Some(ran),
            Some(merged) => {
                merged.calls += ran.calls;
                merged.states += ran.states;
                merged.absorb(ran);
            }
        }
    }
    for (at, check) in checks.iter_mut().enumerate() {
        let decided = copies
            .iter_mut()
            .filter_map(|copy| copy.get_mut(at))
            .filter(|copy| copy.verdict.is_some());
        let best = decided.min_by_key(|copy| match &copy.verdict {
            Some(Verdict::Fail { counterexample }) => (0, None, counterexample.len()),
            Some(Verdict::Max { value, inputs, .. }) => (1, Some(Reverse(*value)), inputs.len()),
            Some(_) | None => (2, None, 0),
        });
        if let Some(best) = best {
            check.verdict = best.verdict.take();
            check.repro = best.repro.take();
        }
    }
    Ok(merged.unwrap_or_default())
}

#[cfg(test)]
mod tests {
    use alloy_json_abi::Function;
    use alloy_primitives::{Address, B256};
    use ouroboros_concrete::{Block, World};

    use super::*;
    use crate::fuzz::domains::Footprint;
    use crate::fuzz::paths::Paths;
    use crate::runner::domain::{Found, Label, Witness};

    /// The first worker keeps the run's seed; the others' are distinct and not the next
    /// seeds' first workers.
    #[test]
    fn workers_past_the_first_hash_their_seed() {
        assert_eq!(seed(7, 0), 7);
        let seeds: Vec<u64> = (0..8).map(|worker| seed(7, worker)).collect();
        let mut distinct = seeds.clone();
        distinct.sort_unstable();
        distinct.dedup();
        assert_eq!(distinct.len(), seeds.len());
        assert_ne!(seed(7, 1), 8);
    }

    fn fail(calls: usize) -> Verdict {
        Verdict::Fail {
            counterexample: vec![(String::from("call"), String::new()); calls],
        }
    }

    fn open(function: &Function) -> Check<'_> {
        Check::new(function)
    }

    /// A check one worker failed is decided elsewhere for the others, which stop checking
    /// it; one still open everywhere stays open.
    #[test]
    fn a_failure_one_worker_shares_closes_the_check_for_the_rest() {
        let function = Function::parse("invariant_a()").unwrap();
        let hub = Hub::new(2);
        let mut failing = vec![open(&function), open(&function)];
        failing[0].verdict = Some(fail(1));
        hub.sync(&mut failing);
        let mut other = vec![open(&function), open(&function)];
        hub.sync(&mut other);
        assert!(other[0].elsewhere && !other[0].open() && other[0].failed());
        assert!(!other[1].elsewhere && other[1].open() && !other[1].failed());
        assert!(!failing[0].elsewhere);
    }

    /// The merged run's paths are every worker's: an id either ran counts once.
    #[test]
    fn the_merge_counts_every_workers_paths() {
        let hash = B256::repeat_byte(1);
        let results = [&[0, 1][..], &[1, 2]]
            .into_iter()
            .map(|ran| {
                let mut found = crate::fuzz::found::Found::default();
                found.add("symbolic", [ran.len(), 1]);
                Ok(Ran {
                    paths: Paths::ran(hash, 4, ran),
                    found,
                    ..Ran::default()
                })
            })
            .collect();
        let merged = merge(&mut [], &mut [Vec::new(), Vec::new()], results).unwrap();
        // The coverage by source sums the workers', as each found its own.
        let symbolic = merged.found.get("symbolic");
        assert_eq!((symbolic.calls, symbolic.paths, symbolic.slots), (2, 4, 2));
        let dir = std::env::temp_dir().join(format!("ouroboros-merge-{}", std::process::id()));
        let line = merged.paths.write(&dir, None).unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        assert!(line.starts_with("paths: 3 of 4 "), "{line}");
    }

    /// The merged verdict is the shortest failure any worker found, over a longer one and
    /// over a copy decided elsewhere.
    #[test]
    fn the_merge_keeps_the_shortest_failure() {
        let function = Function::parse("invariant_a()").unwrap();
        let mut checks = vec![open(&function)];
        let mut copies: Vec<Vec<Check<'_>>> = (0..3).map(|_| checks.clone()).collect();
        copies[0][0].verdict = Some(fail(3));
        copies[1][0].elsewhere = true;
        copies[2][0].verdict = Some(fail(2));
        let results = (0..3).map(|_| Ok(Ran::default())).collect();
        merge(&mut checks, &mut copies, results).unwrap();
        assert_eq!(checks[0].verdict, Some(fail(2)));
    }

    /// The merged run's largest value is the largest any worker found, with the fewest calls.
    #[test]
    fn the_merge_keeps_the_largest_value() {
        let function = Function::parse("optimize_a() returns (int256)").unwrap();
        let max = |value: &str, calls: usize| Verdict::Max {
            value: value.parse().unwrap(),
            inputs: vec![(String::from("call"), String::new()); calls],
            open: None,
        };
        let mut checks = vec![open(&function)];
        let mut copies: Vec<Vec<Check<'_>>> = (0..4).map(|_| checks.clone()).collect();
        copies[0][0].verdict = Some(max("-3", 1));
        copies[1][0].elsewhere = true;
        copies[2][0].verdict = Some(max("8", 5));
        copies[3][0].verdict = Some(max("8", 4));
        let results = (0..4).map(|_| Ok(Ran::default())).collect();
        merge(&mut checks, &mut copies, results).unwrap();
        assert_eq!(checks[0].verdict, Some(max("8", 4)));
    }

    /// A worker other than the lead has no helper: it draws from the domains the lead shares,
    /// which reach it the next time it looks.
    #[test]
    fn a_worker_takes_the_domains_the_lead_shares() {
        let (world, block) = (World::default(), Block::default());
        let footprint = Footprint::default();
        let values = footprint.values(&world, &block);
        let found = Found {
            leaves: Vec::new(),
            sender: Vec::new(),
            value: Vec::new(),
            label: Label::Exact,
            witness: Witness {
                args: Vec::new(),
                sender: Address::ZERO,
                value: U256::ZERO,
            },
            value_arg: None,
        };
        let hub = Hub::new(0);
        let (mut lead, mut other) = (Book::new(1), Book::new(1));
        let mut seen = 0;
        hub.stock(&mut seen, &mut other);
        assert!(other.valid(0, &world, &block).0.is_empty());
        lead.add(0, footprint, (values, Vec::new()), found, vec![1]);
        hub.share(&lead);
        hub.stock(&mut seen, &mut other);
        assert_eq!(other.valid(0, &world, &block).0.len(), 1);
    }

    /// Calls are taken all together or not at all, and those left still go to a caller that
    /// asks for fewer.
    #[test]
    fn calls_reserved_together_never_pass_the_budget() {
        let hub = Hub::new(0);
        assert!(hub.reserve_all(7, 10));
        assert!(!hub.reserve_all(4, 10));
        assert!(hub.reserve_all(3, 10));
        assert!(!hub.reserve_all(1, 10));
        assert_eq!(hub.calls(), 10);
    }
}
