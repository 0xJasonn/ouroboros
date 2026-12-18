//! The symbolic worker (`--symbolic-worker`):
//! a depth-first descent from a state the campaign kept, setUp's only when no other waits:
//! the fuzzer has built the state the descent goes deeper from. Each step asks the
//! engine, on the helper thread, for one call of one handler from the descent's current state
//! that adds what the campaign's coverage lacks (`runner::domain::Goal::Novel`), and the
//! campaign runs the answer as the first call of a chain. A call whose state the campaign keeps
//! and whose storage no descent has been in is the next level; a level whose handlers have all
//! been asked is left for its parent's. A descent ends at its time or once its first level is
//! done; [`MAX_DEPTH`] levels deep at most.
//!
//! Echidna's and Foundry's symbolic workers go one call from a state; this one goes on from
//! the state its call made, so a sequence the fuzzer's own calls don't find can be built one
//! solved call at a time.

use std::fmt;
use std::time::{Duration, Instant};

use ouroboros_concrete::input::Rng;
use ouroboros_concrete::{State, Tree};

use crate::runner::domain::Ending;

/// The most calls a descent goes from its first state.
pub(super) const MAX_DEPTH: usize = 8;

/// How long one descent asks for calls.
pub(super) const JOB_TIME: Duration = Duration::from_secs(10);

/// What the symbolic worker did in a campaign: its descents, the requests it sent for them
/// and for the gaps the directed calls gave up on, and what the campaign made of the answers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    /// Descents started.
    pub jobs: u64,
    /// Requests sent for a descent's next call.
    pub requests: u64,
    /// Requests sent for a gap's branch.
    pub gaps: u64,
    /// Answers with a call: a novel path's or a gap's, and the new-state fallback's.
    pub novel: u64,
    pub fallback: u64,
    /// Requests that failed.
    pub errors: u64,
    /// The helper's time on the requests.
    pub busy: Duration,
    /// Chains started with an answer's call.
    pub run: u64,
    /// Of a descent's, the calls whose state the campaign kept.
    pub kept: u64,
    /// Of those, the ones whose storage a descent had already been in.
    pub seen: u64,
    /// The most calls any descent went from its first state.
    pub deepest: usize,
    /// Checks a chain started with an answer's call failed.
    pub failed: u64,
    /// By handler, as the campaign lists its callees, how its requests ended; named once
    /// the campaign is over.
    pub handlers: Vec<(String, Endings)>,
}

impl Stats {
    /// Stats for a campaign of `callees` handlers.
    pub(super) fn new(callees: usize) -> Self {
        Self {
            handlers: vec![(String::new(), Endings::default()); callees],
            ..Self::default()
        }
    }

    /// Counts a request sent for handler `at`.
    pub(super) fn asked(&mut self, at: usize) {
        if let Some((_, endings)) = self.handlers.get_mut(at) {
            endings.asked += 1;
        }
    }

    /// Counts how a request for handler `at` ended: `None` for one that failed, and a gap
    /// request's answer as a gap's whatever its path.
    pub(super) fn ended(&mut self, at: usize, gap: bool, ending: Option<Ending>) {
        let Some((_, endings)) = self.handlers.get_mut(at) else {
            return;
        };
        let count = match ending {
            Some(Ending::Reached | Ending::Fallback | Ending::Failure) if gap => &mut endings.gap,
            Some(Ending::Reached) => &mut endings.novel,
            Some(Ending::Fallback) => &mut endings.fallback,
            Some(Ending::Failure) => &mut endings.failure,
            Some(Ending::Complete) => &mut endings.complete,
            Some(Ending::Time) => &mut endings.time,
            Some(Ending::Size) => &mut endings.size,
            Some(Ending::Unsolved) => &mut endings.unsolved,
            Some(Ending::Partial) => &mut endings.partial,
            None => &mut endings.errors,
        };
        *count += 1;
    }

    /// Counts the request for handler `at` still out as the campaign ends.
    pub(super) fn pending(&mut self, at: usize) {
        if let Some((_, endings)) = self.handlers.get_mut(at) {
            endings.pending += 1;
        }
    }

    /// The handlers' endings summed.
    pub fn total(&self) -> Endings {
        self.handlers
            .iter()
            .fold(Endings::default(), |sum, (_, endings)| sum.add(endings))
    }
}

/// How the symbolic worker's requests for one handler ended (worklist T, step 1): answered
/// with a novel path, the new-state fallback, a failed assertion or a gap's branch; else
/// proved to have no answer within the request's bounds, out of time, out of paths or
/// machines, a path reached without a witness, partly explored, failed, or still out when
/// the campaign ended. Every request asked lands in one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Endings {
    pub asked: u64,
    pub novel: u64,
    pub fallback: u64,
    pub failure: u64,
    pub gap: u64,
    pub complete: u64,
    pub time: u64,
    pub size: u64,
    pub unsolved: u64,
    pub partial: u64,
    pub errors: u64,
    pub pending: u64,
}

impl Endings {
    /// The requests answered with a call.
    pub const fn answered(&self) -> u64 {
        self.novel + self.fallback + self.failure + self.gap
    }

    /// The requests that came back without a call.
    pub const fn unanswered(&self) -> u64 {
        self.complete + self.time + self.size + self.unsolved + self.partial
    }

    /// Every request counted in a bucket, which is `asked`.
    pub const fn ended(&self) -> u64 {
        self.answered() + self.unanswered() + self.errors + self.pending
    }

    const fn add(self, other: &Self) -> Self {
        Self {
            asked: self.asked + other.asked,
            novel: self.novel + other.novel,
            fallback: self.fallback + other.fallback,
            failure: self.failure + other.failure,
            gap: self.gap + other.gap,
            complete: self.complete + other.complete,
            time: self.time + other.time,
            size: self.size + other.size,
            unsolved: self.unsolved + other.unsolved,
            partial: self.partial + other.partial,
            errors: self.errors + other.errors,
            pending: self.pending + other.pending,
        }
    }
}

impl fmt::Display for Endings {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} asked; {} answered ({} novel, {} new state, {} failure, {} gap); {} unanswered \
             ({} complete, {} time, {} paths, {} unsolved, {} partial); {} errors, {} pending",
            self.asked,
            self.answered(),
            self.novel,
            self.fallback,
            self.failure,
            self.gap,
            self.unanswered(),
            self.complete,
            self.time,
            self.size,
            self.unsolved,
            self.partial,
            self.errors,
            self.pending
        )
    }
}

/// One state of a descent, with its serial and the handlers not yet asked from it.
struct Level {
    state: State,
    serial: u64,
    untried: Vec<usize>,
}

/// A descent from one kept state.
pub(super) struct Descent {
    pub(super) id: u64,
    started: Instant,
    levels: Vec<Level>,
    callees: usize,
    /// The calls it went on from, and the most levels below the first.
    pub(super) kept: u64,
    pub(super) deepest: usize,
}

impl Descent {
    /// Descent `id` from `state`, with `callees` handlers to ask from each state.
    pub(super) fn new(
        id: u64,
        (state, serial): (State, u64),
        callees: usize,
        rng: &mut Rng,
    ) -> Self {
        Self {
            id,
            started: Instant::now(),
            levels: vec![Level {
                state,
                serial,
                untried: shuffled(callees, rng),
            }],
            callees,
            kept: 0,
            deepest: 0,
        }
    }

    /// The state to ask from, its serial and the handler to ask for: the deepest level's next,
    /// leaving each level that is done or whose state the tree no longer holds.
    pub(super) fn next(&mut self, tree: &Tree) -> Option<(State, u64, usize)> {
        while let Some(level) = self.levels.last_mut() {
            if tree.serial(level.state) == Some(level.serial)
                && let Some(at) = level.untried.pop()
            {
                return Some((level.state, level.serial, at));
            }
            self.levels.pop();
        }
        None
    }

    /// Goes on from `state`, the state a call of the descent made, unless that is past
    /// [`MAX_DEPTH`]; whether it does.
    pub(super) fn descend(&mut self, (state, serial): (State, u64), rng: &mut Rng) -> bool {
        if self.levels.len() > MAX_DEPTH {
            return false;
        }
        self.kept += 1;
        self.levels.push(Level {
            state,
            serial,
            untried: shuffled(self.callees, rng),
        });
        self.deepest = self.deepest.max(self.depth());
        true
    }

    /// How many calls the current level is from the first.
    pub(super) fn depth(&self) -> usize {
        self.levels.len().saturating_sub(1)
    }

    /// Whether the descent is done: every level left, or its time up.
    pub(super) fn over(&self) -> bool {
        self.levels.is_empty() || self.started.elapsed() >= JOB_TIME
    }

    /// How long it has run.
    pub(super) fn took(&self) -> Duration {
        self.started.elapsed()
    }

    /// The states it goes on from, which the tree must keep.
    pub(super) fn held(&self) -> impl Iterator<Item = State> + '_ {
        self.levels.iter().map(|level| level.state)
    }
}

/// The indices below `n` in a random order.
fn shuffled(n: usize, rng: &mut Rng) -> Vec<usize> {
    let mut all: Vec<usize> = (0..n).collect();
    for at in (1..n).rev() {
        all.swap(at, rng.below(at + 1));
    }
    all
}

#[cfg(test)]
mod tests {
    use super::*;
    use ouroboros_concrete::{Block, Config, Interp, World};

    /// An empty world with a tree at its root.
    fn rooted() -> (Interp<'static, ()>, Tree) {
        let interp = Interp::new(World::default(), Block::default(), Config::default(), ());
        let tree = Tree::new(&interp);
        (interp, tree)
    }

    fn serial(tree: &Tree, state: State) -> (State, u64) {
        (state, tree.serial(state).unwrap())
    }

    /// A descent asks every handler from the deepest state it went into, then the ones left
    /// from the state above, and is over once the first is done.
    #[test]
    fn a_descent_asks_from_its_deepest_state_then_goes_back_up() {
        let (interp, mut tree) = rooted();
        let (a, b) = (tree.keep(&interp), tree.keep(&interp));
        let mut rng = Rng::new(1);
        let mut descent = Descent::new(1, serial(&tree, a), 2, &mut rng);
        let (from, _, first) = descent.next(&tree).unwrap();
        assert_eq!((from, descent.depth()), (a, 0));
        assert!(descent.descend(serial(&tree, b), &mut rng));
        assert_eq!(descent.depth(), 1);
        assert_eq!(descent.held().collect::<Vec<_>>(), [a, b]);
        let mut asked: Vec<usize> = (0..2)
            .map(|_| {
                let (from, _, at) = descent.next(&tree).unwrap();
                assert_eq!(from, b);
                at
            })
            .collect();
        asked.sort_unstable();
        assert_eq!(asked, [0, 1]);
        let (from, _, second) = descent.next(&tree).unwrap();
        assert_eq!(from, a);
        assert_ne!(first, second);
        assert!(!descent.over());
        assert_eq!(descent.next(&tree), None);
        assert!(descent.over());
        assert_eq!((descent.kept, descent.deepest), (1, 1));
    }

    /// A level whose state the tree evicted is left for the one above.
    #[test]
    fn a_level_whose_state_left_the_tree_is_left() {
        let (mut interp, mut tree) = rooted();
        let a = tree.keep(&interp);
        let b = tree.keep(&interp);
        let mut rng = Rng::new(1);
        let mut descent = Descent::new(1, serial(&tree, a), 2, &mut rng);
        assert!(descent.descend(serial(&tree, b), &mut rng));
        tree.load(&mut interp, State::ROOT);
        tree.evict(b);
        let (from, ..) = descent.next(&tree).unwrap();
        assert_eq!(from, a);
        assert_eq!(descent.depth(), 0);
    }

    /// Past [`MAX_DEPTH`] levels below its first, a descent goes no deeper.
    #[test]
    fn a_descent_goes_no_deeper_than_its_limit() {
        let (interp, mut tree) = rooted();
        let a = tree.keep(&interp);
        let mut rng = Rng::new(1);
        let mut descent = Descent::new(1, serial(&tree, a), 1, &mut rng);
        for _ in 0..MAX_DEPTH {
            assert!(descent.descend(serial(&tree, a), &mut rng));
        }
        assert!(!descent.descend(serial(&tree, a), &mut rng));
        assert_eq!((descent.depth(), descent.deepest), (MAX_DEPTH, MAX_DEPTH));
        assert_eq!(descent.kept, MAX_DEPTH as u64);
    }

    #[test]
    fn a_shuffle_holds_each_index_once() {
        let mut rng = Rng::new(7);
        let mut all = shuffled(9, &mut rng);
        all.sort_unstable();
        assert_eq!(all, (0..9).collect::<Vec<_>>());
        assert_eq!(shuffled(0, &mut rng), Vec::<usize>::new());
    }
}
