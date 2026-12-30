//! What building the branch checker's `Knowledge` costs, for
//! `--diagnose`: builds, nanoseconds and nodes walked, by where they were built. Off until
//! [`enable`], so a run without `--diagnose` reads no clock. Process-wide, as the flag is,
//! so the engine needn't carry it; counts don't steer exploration.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

static ON: AtomicBool = AtomicBool::new(false);

/// Where a [`Knowledge`](crate::knowledge::Knowledge) was built.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Site {
    /// [`Bounds::new`](crate::Bounds::new): mostly bounds for the engine's own questions.
    Bounds,
    /// A branch check, or [`bisection_candidate`](crate::bisection_candidate).
    Check,
}

struct Counters {
    builds: AtomicU64,
    nanos: AtomicU64,
    nodes: AtomicU64,
}

impl Counters {
    const fn new() -> Self {
        Self {
            builds: AtomicU64::new(0),
            nanos: AtomicU64::new(0),
            nodes: AtomicU64::new(0),
        }
    }

    fn take(&self) -> Spent {
        Spent {
            builds: self.builds.swap(0, Ordering::Relaxed),
            nanos: self.nanos.swap(0, Ordering::Relaxed),
            nodes: self.nodes.swap(0, Ordering::Relaxed),
        }
    }
}

static BOUNDS: Counters = Counters::new();
static CHECK: Counters = Counters::new();

/// What builds at one site cost since the last [`take`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Spent {
    pub builds: u64,
    pub nanos: u64,
    pub nodes: u64,
}

pub fn enable() {
    ON.store(true, Ordering::Relaxed);
}

/// The costs at `Site::Bounds` and then `Site::Check` since the last call, which starts
/// both again from zero.
pub fn take() -> (Spent, Spent) {
    (BOUNDS.take(), CHECK.take())
}

/// The clock for one build, if counting is on.
pub(crate) fn start() -> Option<Instant> {
    ON.load(Ordering::Relaxed).then(Instant::now)
}

/// Adds a build that started at `started` and walked `nodes` nodes.
pub(crate) fn record(site: Site, started: Option<Instant>, nodes: usize) {
    let Some(started) = started else {
        return;
    };
    let counters = match site {
        Site::Bounds => &BOUNDS,
        Site::Check => &CHECK,
    };
    let nanos = u64::try_from(started.elapsed().as_nanos()).unwrap_or(u64::MAX);
    counters.builds.fetch_add(1, Ordering::Relaxed);
    counters.nanos.fetch_add(nanos, Ordering::Relaxed);
    counters
        .nodes
        .fetch_add(u64::try_from(nodes).unwrap_or(u64::MAX), Ordering::Relaxed);
}
