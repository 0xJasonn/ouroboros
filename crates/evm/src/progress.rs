//! How far the explorations in this process have got, for a status line: paths ended in
//! all, and paths waiting in the exploration running now. A reader sees each count at some
//! recent moment, which is all a status line needs.

use std::sync::atomic::{AtomicUsize, Ordering};

static ENDED: AtomicUsize = AtomicUsize::new(0);
static PENDING: AtomicUsize = AtomicUsize::new(0);

/// Paths ended since the process started.
pub fn paths_ended() -> usize {
    ENDED.load(Ordering::Relaxed)
}

/// Paths waiting in the exploration running now.
pub fn paths_pending() -> usize {
    PENDING.load(Ordering::Relaxed)
}

pub(crate) fn update(ended: usize, pending: usize) {
    ENDED.fetch_add(ended, Ordering::Relaxed);
    PENDING.store(pending, Ordering::Relaxed);
}
