//! Checks of the tracker's walks (`ouroboros_concrete::track`), shared by the fuzz-corpus
//! replay and the tracker's own tests.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::print_stdout,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::{BTreeMap, BTreeSet};

use alloy_primitives::B256;
use ouroboros_concrete::track::{self, Analysis, Detail, FrameWalk, Lost, WalkEnd};
use ouroboros_concrete::{Event, Write};
use ouroboros_evm::{NumberedPath, Step, Succ};

/// The tracker's walks of every transaction of a replay, checked: each frame's walk must
/// finish, each piece's id must decode to the edges the run took, and each pruned piece's
/// id to a path making the same relevant decisions and ending the same way.
#[derive(Default)]
pub(crate) struct Walks {
    frames: usize,
    complete: usize,
    aborted: usize,
    unknown: usize,
    /// Frames the dispatcher never handed to a function.
    no_function: usize,
    lost: BTreeMap<String, usize>,
    pieces: usize,
    pruned_pieces: usize,
    pairs: usize,
    changing_writes: usize,
    /// Distinct pruned path ids per (code, function).
    pub(crate) covered: BTreeMap<(B256, u32), BTreeSet<u64>>,
    pub(crate) bugs: Vec<String>,
}

impl Walks {
    /// Walks one transaction's `trace` and `writes`, whose frames ran the codes `frames`
    /// (by hash, in the order they started; `codes` has their bytes), and returns the walks.
    pub(crate) fn check(
        &mut self,
        trace: &[Event],
        writes: &[Write],
        frames: &[B256],
        codes: &BTreeMap<B256, Vec<u8>>,
        analyses: &mut BTreeMap<B256, Analysis>,
        project: &str,
    ) -> Vec<FrameWalk> {
        for hash in frames {
            analyses
                .entry(*hash)
                .or_insert_with(|| Analysis::new(&codes[hash]));
        }
        let next = std::cell::Cell::new(0);
        let found = track::walk(
            trace,
            writes,
            |_| {
                let k = next.replace(next.get() + 1);
                frames.get(k).and_then(|hash| analyses.get(hash))
            },
            Detail::Full,
        );
        assert_eq!(found.len(), frames.len(), "one walk per frame, {project}");
        // A walk for the pruned ids alone, as the coverage walks: the same pieces and ends as
        // the full walk's.
        next.set(0);
        let pruned = track::walk(
            trace,
            writes,
            |_| {
                let k = next.replace(next.get() + 1);
                frames.get(k).and_then(|hash| analyses.get(hash))
            },
            Detail::Pruned,
        );
        let ids = |walk: &FrameWalk| {
            let pieces: Vec<_> = walk.pruned.iter().map(|p| (p.start, p.id, p.end)).collect();
            (walk.function, walk.end, pieces)
        };
        assert_eq!(
            pruned.iter().map(ids).collect::<Vec<_>>(),
            found.iter().map(ids).collect::<Vec<_>>(),
            "pruned walks, {project}"
        );
        for (walk, hash) in found.iter().zip(frames) {
            self.frame(walk, *hash, &analyses[hash], project);
        }
        found
    }

    pub(crate) fn frame(
        &mut self,
        walk: &FrameWalk,
        hash: B256,
        analysis: &Analysis,
        project: &str,
    ) {
        self.frames += 1;
        let label = || format!("{project} {} {:?}", &hash.to_string()[2..10], walk.function);
        match walk.end {
            WalkEnd::Complete => self.complete += 1,
            WalkEnd::Aborted => self.aborted += 1,
            WalkEnd::Unknown => self.unknown += 1,
            WalkEnd::Lost(lost) => {
                *self
                    .lost
                    .entry(format!("{lost:?}").split(' ').next().unwrap().to_owned())
                    .or_default() += 1;
                match lost {
                    Lost::Unresolved { .. } | Lost::Collapsed { .. } => {}
                    Lost::Infeasible { .. } | Lost::Mismatch { .. } => {
                        self.bugs.push(format!("{}: {lost:?}", label()));
                    }
                }
            }
        }
        let Some(f) = walk.function else {
            self.no_function += 1;
            return;
        };
        let function = &analysis.functions()[f as usize];
        for piece in &walk.full {
            self.pieces += 1;
            let path = NumberedPath {
                start: piece.start,
                edges: piece.edges.clone(),
            };
            if function.full.decode(piece.id) != Some(path) {
                self.bugs.push(format!(
                    "{}: full id {} doesn't decode to {piece:?}",
                    label(),
                    piece.id
                ));
            }
        }
        for piece in &walk.pruned {
            self.pruned_pieces += 1;
            self.covered.entry((hash, f)).or_default().insert(piece.id);
            let Some(path) = function.pruned.decode(piece.id) else {
                self.bugs.push(format!(
                    "{}: pruned id {} decodes to nothing",
                    label(),
                    piece.id
                ));
                continue;
            };
            let end = path.edges.split_last().and_then(|(&last, init)| {
                let n = walk_to(function, path.start, init)?;
                match function.pruned.step(n, last)? {
                    Step::End { end, .. } => Some(end),
                    Step::Next { .. } => None,
                }
            });
            let ours = decisions(function, piece.start, &piece.edges);
            let theirs = decisions(function, path.start, &path.edges);
            if ours != theirs || end != Some(piece.end) {
                self.bugs.push(format!(
                    "{}: pruned id {} decodes to {path:?} ending {end:?}, decisions {theirs:?}; \
                     the run's {piece:?}, decisions {ours:?}",
                    label(),
                    piece.id
                ));
            }
        }
        self.pairs += track::iteration_pairs(&walk.pruned).len();
        self.changing_writes += walk.changing_writes.len();
    }

    pub(crate) fn report(&self, project: &str) {
        let ids: usize = self.covered.values().map(BTreeSet::len).sum();
        println!(
            "{project}: walks of {} frames: {} complete, {} aborted, {} without analysis, {} never \
             in a function, lost {:?}; {} pieces, {} pruned pieces ({} distinct per function), {} \
             iteration pairs, {} bugs",
            self.frames,
            self.complete,
            self.aborted,
            self.unknown,
            self.no_function,
            self.lost,
            self.pieces,
            self.pruned_pieces,
            ids,
            self.pairs,
            self.bugs.len()
        );
    }
}

/// The node `edges` from `start` lead to.
pub(crate) fn walk_to(function: &track::Function, start: u32, edges: &[u32]) -> Option<u32> {
    let mut n = start;
    for &i in edges {
        match function.graph.successors(n).get(i as usize)? {
            Succ::Node(m) => n = *m,
            Succ::Leaf(_) => return None,
        }
    }
    Some(n)
}

/// The decisions at relevant branches along `edges` from `start`, as (node, edge).
pub(crate) fn decisions(function: &track::Function, start: u32, edges: &[u32]) -> Vec<(u32, u32)> {
    let mut n = start;
    let mut out = Vec::new();
    for &i in edges {
        if function.relevance.is_branch(n) && function.relevance.is_relevant(n) {
            out.push((n, i));
        }
        match function.graph.successors(n).get(i as usize) {
            Some(&Succ::Node(m)) => n = m,
            Some(Succ::Leaf(_)) | None => break,
        }
    }
    out
}
