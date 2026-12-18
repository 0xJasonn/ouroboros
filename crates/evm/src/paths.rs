//! Ball–Larus path numbering over a contextual graph ([`Graph`]).
//!
//! Back edges are found by depth-first search from the entry, and a recursive call edge
//! counts as one whatever the search order: it closes the cycle that folding the
//! recursion made. Cutting them leaves a DAG. As in Ball and Larus (MICRO 1996), each
//! back edge `v → w` becomes the end of a path at `v` and the start of paths at `w`, so a
//! path is one of: entry to an end, entry to a back edge, a loop head to a back edge (one
//! iteration), or a loop head to an end. An end is a leaf of the graph (exit, guard,
//! unresolved, collapsed); a side a branch's condition rules out ([`Leaf::Infeasible`])
//! is no path.
//!
//! One pass in reverse topological order counts the paths from each node, and gives each
//! edge the number of paths through its node's earlier edges, so the sum of a path's
//! values, plus its start's, is unique in `0..total` and decodes back to the path. Where a
//! node would have more than [`MAX_PATHS`] paths below it, the edge that would pass it is
//! cut like a back edge (§5.3 of the paper), and the paths through it end there, as
//! unknown.

use crate::graph::{Graph, Leaf, Succ};

/// The most paths a node may have below it before an edge into that count is cut.
pub const MAX_PATHS: u64 = 100_000_000;

/// How a path ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PathEnd {
    Leaf(Leaf),
    /// A back edge: the next path starts at `to`, a loop head or a recursion's inner
    /// entry.
    Back {
        to: u32,
    },
    /// An edge cut at the cap: the next path starts at `to`, and this one is unknown past
    /// here.
    Cut {
        to: u32,
    },
}

/// What taking an edge does to a path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    /// Goes on to node `to`.
    Next { to: u32, value: u64 },
    /// Ends the path.
    End { end: PathEnd, value: u64 },
}

/// A path: the node it starts at and the edge it takes at each node, as an index into
/// that node's successors. The last edge ends it.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NumberedPath {
    pub start: u32,
    pub edges: Vec<u32>,
}

/// An edge's part in the numbering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// No path takes it: a side its branch's condition rules out.
    None,
    Next(u32),
    End(PathEnd),
}

/// A graph's edges with its back edges marked, before any path is counted.
#[derive(Clone, Debug)]
pub struct Edges {
    /// Node `n`'s edges are `first[n]..first[n + 1]`, in [`Graph::successors`] order.
    first: Vec<u32>,
    kind: Vec<Kind>,
    /// The nodes in the order the search finished them: each after the nodes it goes to.
    finished: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct Numbering {
    edges: Edges,
    value: Vec<u64>,
    /// Paths from each node; 0 for nodes the entry doesn't reach.
    paths: Vec<u64>,
    /// The nodes paths start at, entry first, and the value of each start: sorted by value.
    starts: Vec<(u32, u64)>,
    total: u64,
    /// Back edges reached from the entry.
    back_edges: u32,
    cuts: u32,
    cap: u64,
}

impl Edges {
    /// The edges of a graph of `len` nodes with these successors, from node 0, with the
    /// back edges a depth-first search finds marked.
    pub(crate) fn search<'g>(
        len: usize,
        successors: impl Fn(u32) -> &'g [Succ],
        recursive: impl Fn(u32, u32) -> bool,
    ) -> Self {
        let node = |i: usize| u32::try_from(i).unwrap_or(u32::MAX);
        let mut first = Vec::with_capacity(len + 1);
        let mut kind = Vec::new();
        first.push(0);
        for n in 0..len {
            kind.extend(successors(node(n)).iter().map(|&succ| match succ {
                Succ::Node(to) => Kind::Next(to),
                Succ::Leaf(Leaf::Infeasible) => Kind::None,
                Succ::Leaf(leaf) => Kind::End(PathEnd::Leaf(leaf)),
            }));
            first.push(node(kind.len()));
        }
        let edges = |n: u32| {
            let n = n as usize;
            let (start, end) = (first.get(n).copied(), first.get(n + 1).copied());
            start.unwrap_or(0) as usize..end.unwrap_or(0) as usize
        };

        // Depth-first search from the entry, then from each recursion's inner entry not
        // reached by then: back edges, and the order in which every node finishes.
        const NEW: u8 = 0;
        const OPEN: u8 = 1;
        const DONE: u8 = 2;
        let mut state = vec![NEW; len];
        let color = |state: &[u8], n: u32| state.get(n as usize).copied();
        let set_color = |state: &mut [u8], n: u32, c: u8| {
            if let Some(s) = state.get_mut(n as usize) {
                *s = c;
            }
        };
        let mut finished = Vec::with_capacity(len);
        let mut roots = vec![0u32];
        let mut next_root = 0;
        let mut stack: Vec<(u32, usize)> = Vec::new();
        while let Some(&root) = roots.get(next_root) {
            next_root += 1;
            if color(&state, root) != Some(NEW) {
                continue;
            }
            set_color(&mut state, root, OPEN);
            stack.push((root, edges(root).start));
            while let Some(&mut (n, ref mut at)) = stack.last_mut() {
                if *at >= edges(n).end {
                    set_color(&mut state, n, DONE);
                    finished.push(n);
                    stack.pop();
                    continue;
                }
                let e = *at;
                *at += 1;
                let Some(&Kind::Next(to)) = kind.get(e) else {
                    continue;
                };
                let to_color = color(&state, to);
                if recursive(n, to) || to_color == Some(OPEN) {
                    if let Some(k) = kind.get_mut(e) {
                        *k = Kind::End(PathEnd::Back { to });
                    }
                    if to_color == Some(NEW) {
                        roots.push(to);
                    }
                } else if to_color == Some(NEW) {
                    set_color(&mut state, to, OPEN);
                    stack.push((to, edges(to).start));
                }
            }
        }
        Self {
            first,
            kind,
            finished,
        }
    }

    /// How many nodes the graph has.
    pub(crate) fn len(&self) -> usize {
        self.first.len().saturating_sub(1)
    }

    /// Node `n`'s edges, in [`Graph::successors`] order.
    pub(crate) fn of(&self, n: u32) -> &[Kind] {
        let n = n as usize;
        let (start, end) = (self.first.get(n).copied(), self.first.get(n + 1).copied());
        self.kind
            .get(start.unwrap_or(0) as usize..end.unwrap_or(0) as usize)
            .unwrap_or_default()
    }
}

impl Numbering {
    /// The paths of `graph` from its entry, node 0.
    pub fn new(graph: &Graph) -> Self {
        Self::build(
            graph.len(),
            |n| graph.successors(n),
            |from, to| graph.is_recursive_call(from, to),
            MAX_PATHS,
        )
    }

    /// The numbering of a graph of `len` nodes with these successors, from node 0.
    pub(crate) fn build<'g>(
        len: usize,
        successors: impl Fn(u32) -> &'g [Succ],
        recursive: impl Fn(u32, u32) -> bool,
        cap: u64,
    ) -> Self {
        Self::count(Edges::search(len, successors, recursive), cap)
    }

    /// The numbering of the same graph with only the edges `keep` keeps (node, successor
    /// index): the back edges stay those of `self`, and the counts, cuts and starts are
    /// made again.
    pub fn pruned(&self, keep: impl Fn(u32, u32) -> bool) -> Self {
        let mut edges = self.edges.clone();
        for (n, pair) in edges.first.windows(2).enumerate() {
            let n = u32::try_from(n).unwrap_or(u32::MAX);
            let [start, end] = [pair.first(), pair.get(1)].map(|e| e.copied().unwrap_or(0));
            for e in start..end {
                let Some(k) = edges.kind.get_mut(e as usize) else {
                    continue;
                };
                if !keep(n, e - start) {
                    *k = Kind::None;
                } else if let Kind::End(PathEnd::Cut { to }) = *k {
                    *k = Kind::Next(to);
                }
            }
        }
        Self::count(edges, self.cap)
    }

    /// Counts the paths of a graph whose back edges are marked, given its nodes in an order
    /// where each comes after every node its edges go to, and gives each edge its value.
    /// An edge into more than `cap` paths is cut. Paths start at the entry and at the
    /// targets of the back edges and cuts reached from it, in the order a search finds
    /// them.
    fn count(mut edges: Edges, cap: u64) -> Self {
        let len = edges.len();
        let Edges {
            first,
            kind,
            finished,
        } = &mut edges;
        let (first, finished) = (&*first, &*finished);
        let range = |n: u32| {
            let n = n as usize;
            let (start, end) = (first.get(n).copied(), first.get(n + 1).copied());
            start.unwrap_or(0) as usize..end.unwrap_or(0) as usize
        };
        let mut paths = vec![0u64; len];
        let mut value = vec![0u64; kind.len()];
        let mut cuts = 0;
        for &n in finished {
            let mut sum = 0u64;
            for e in range(n) {
                let Some(k) = kind.get(e).copied() else {
                    continue;
                };
                let count = match k {
                    Kind::None => 0,
                    Kind::End(_) => 1,
                    Kind::Next(to) => {
                        let below = paths.get(to as usize).copied().unwrap_or(0);
                        if sum.saturating_add(below) > cap && below > 0 {
                            if let Some(k) = kind.get_mut(e) {
                                *k = Kind::End(PathEnd::Cut { to });
                            }
                            cuts += 1;
                            1
                        } else {
                            below
                        }
                    }
                };
                if let Some(v) = value.get_mut(e) {
                    *v = sum;
                }
                sum = sum.saturating_add(count);
            }
            if let Some(p) = paths.get_mut(n as usize) {
                *p = sum;
            }
        }

        // Starts: a search from the entry, where a back edge or cut adds its target.
        const SEEN: u8 = 1;
        const START: u8 = 2;
        let mut state = vec![0u8; len];
        let mut starts = Vec::new();
        let mut work = Vec::new();
        let mut back_edges = 0;
        if let Some(s) = state.first_mut() {
            *s = SEEN | START;
            starts.push(0);
            work.push(0);
        }
        while let Some(n) = work.pop() {
            for e in range(n) {
                let (to, starts_there) = match kind.get(e) {
                    Some(&Kind::Next(to)) => (to, false),
                    Some(&Kind::End(PathEnd::Back { to })) => {
                        back_edges += 1;
                        (to, true)
                    }
                    Some(&Kind::End(PathEnd::Cut { to })) => (to, true),
                    Some(Kind::None | Kind::End(PathEnd::Leaf(_))) | None => continue,
                };
                let Some(s) = state.get_mut(to as usize) else {
                    continue;
                };
                if starts_there && *s & START == 0 {
                    *s |= START;
                    starts.push(to);
                }
                if *s & SEEN == 0 {
                    *s |= SEEN;
                    work.push(to);
                }
            }
        }

        let mut total = 0u64;
        let starts = starts
            .into_iter()
            .map(|n| {
                let at = total;
                total = total.saturating_add(paths.get(n as usize).copied().unwrap_or(0));
                (n, at)
            })
            .collect();
        Self {
            edges,
            value,
            paths,
            starts,
            total,
            back_edges,
            cuts,
            cap,
        }
    }

    /// How many nodes the graph has.
    pub fn len(&self) -> usize {
        self.paths.len()
    }

    pub fn is_empty(&self) -> bool {
        self.paths.is_empty()
    }

    /// The edges with their back edges and cuts marked.
    pub fn edges(&self) -> &Edges {
        &self.edges
    }

    /// How many successors node `n` has, ruled-out sides included.
    pub fn degree(&self, n: u32) -> u32 {
        let n = n as usize;
        match (self.edges.first.get(n), self.edges.first.get(n + 1)) {
            (Some(&start), Some(&end)) => end - start,
            _ => 0,
        }
    }

    /// How many paths there are: ids are `0..total`.
    pub fn total(&self) -> u64 {
        self.total
    }

    /// How many paths end the way `keep` accepts: one pass in the order [`Numbering::total`]
    /// was counted in, so exact however many paths there are, short of `u64` saturating.
    pub fn count_ending(&self, keep: impl Fn(PathEnd) -> bool) -> u64 {
        let mut below = vec![0u64; self.len()];
        for &n in &self.edges.finished {
            let sum = self
                .edges
                .of(n)
                .iter()
                .map(|&kind| match kind {
                    Kind::None => 0,
                    Kind::End(end) => u64::from(keep(end)),
                    Kind::Next(to) => below.get(to as usize).copied().unwrap_or(0),
                })
                .fold(0, u64::saturating_add);
            if let Some(b) = below.get_mut(n as usize) {
                *b = sum;
            }
        }
        self.starts
            .iter()
            .map(|&(n, _)| below.get(n as usize).copied().unwrap_or(0))
            .fold(0, u64::saturating_add)
    }

    /// Back edges reached from the entry, recursive calls among them.
    pub fn back_edges(&self) -> u32 {
        self.back_edges
    }

    /// Edges cut at [`MAX_PATHS`].
    pub fn cuts(&self) -> u32 {
        self.cuts
    }

    /// Paths from node `n` to the end of its path.
    pub fn paths_from(&self, n: u32) -> u64 {
        self.paths.get(n as usize).copied().unwrap_or(0)
    }

    /// The value a path starting at node `n` starts with, if paths start there.
    pub fn start(&self, n: u32) -> Option<u64> {
        self.starts
            .iter()
            .find(|&&(start, _)| start == n)
            .map(|&(_, value)| value)
    }

    /// The nodes paths start at: the entry, then the loop heads, recursions' inner entries
    /// and cut targets reached from it.
    pub fn starts(&self) -> impl Iterator<Item = u32> + '_ {
        self.starts.iter().map(|&(n, _)| n)
    }

    /// What taking node `n`'s successor `i` does; `None` for no such edge or a side its
    /// branch's condition rules out.
    pub fn step(&self, n: u32, i: u32) -> Option<Step> {
        let e = self.edges.first.get(n as usize)? + i;
        if e >= *self.edges.first.get(n as usize + 1)? {
            return None;
        }
        let value = *self.value.get(e as usize)?;
        match *self.edges.kind.get(e as usize)? {
            Kind::None => None,
            Kind::Next(to) => Some(Step::Next { to, value }),
            Kind::End(end) => Some(Step::End { end, value }),
        }
    }

    /// The id of `path`, if it is one.
    pub fn encode(&self, path: &NumberedPath) -> Option<u64> {
        let mut id = self.start(path.start)?;
        let mut n = path.start;
        let (last, init) = path.edges.split_last()?;
        for &i in init {
            match self.step(n, i)? {
                Step::Next { to, value } => {
                    id += value;
                    n = to;
                }
                Step::End { .. } => return None,
            }
        }
        match self.step(n, *last)? {
            Step::End { value, .. } => Some(id + value),
            Step::Next { .. } => None,
        }
    }

    /// The path whose id is `id`, if `id < total`.
    pub fn decode(&self, id: u64) -> Option<NumberedPath> {
        if id >= self.total {
            return None;
        }
        let at = self.starts.partition_point(|&(_, value)| value <= id);
        let &(start, value) = self.starts.get(at.checked_sub(1)?)?;
        let mut rest = id - value;
        let mut path = NumberedPath {
            start,
            edges: Vec::new(),
        };
        let mut n = start;
        loop {
            let degree = self.degree(n);
            // The last edge whose value is at most what is left. An edge to a node with
            // no paths has the value of the next edge that has some, which comes after it.
            let mut chosen = None;
            for i in 0..degree {
                let Some(step) = self.step(n, i) else {
                    continue;
                };
                let value = match step {
                    Step::Next { value, .. } | Step::End { value, .. } => value,
                };
                if value <= rest {
                    chosen = Some((i, step, value));
                }
            }
            let (i, step, value) = chosen?;
            rest -= value;
            path.edges.push(i);
            match step {
                Step::Next { to, .. } => n = to,
                Step::End { .. } => return (rest == 0).then_some(path),
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::graph::tests::{graph, self_recursive};
    use Succ::Node as N;
    use proptest::prelude::*;

    pub(crate) fn number(succ: &[Vec<Succ>], recursive: &[(u32, u32)], cap: u64) -> Numbering {
        Numbering::build(
            succ.len(),
            |n| succ.get(n as usize).map_or(&[][..], Vec::as_slice),
            |from, to| recursive.contains(&(from, to)),
            cap,
        )
    }

    /// Every path, by walking each start's edges.
    fn enumerate(numbering: &Numbering) -> Vec<NumberedPath> {
        let mut paths = Vec::new();
        for start in numbering.starts() {
            let mut work = vec![(start, Vec::new())];
            while let Some((n, edges)) = work.pop() {
                for i in 0..numbering.degree(n) {
                    let mut taken = edges.clone();
                    taken.push(i);
                    match numbering.step(n, i) {
                        Some(Step::Next { to, .. }) => work.push((to, taken)),
                        Some(Step::End { .. }) => paths.push(NumberedPath {
                            start,
                            edges: taken,
                        }),
                        None => {}
                    }
                }
            }
        }
        paths
    }

    /// How `path` ends.
    fn end_of(numbering: &Numbering, path: &NumberedPath) -> PathEnd {
        let mut n = path.start;
        for &i in &path.edges {
            match numbering.step(n, i).unwrap() {
                Step::Next { to, .. } => n = to,
                Step::End { end, .. } => return end,
            }
        }
        panic!("{path:?} has no end");
    }

    /// Ids are unique and dense, each decodes to its path, and the count is exact.
    fn check(numbering: &Numbering) -> Vec<NumberedPath> {
        let paths = enumerate(numbering);
        assert_eq!(paths.len() as u64, numbering.total(), "{paths:?}");
        let mut ids: Vec<u64> = paths
            .iter()
            .map(|path| numbering.encode(path).unwrap())
            .collect();
        for (path, &id) in paths.iter().zip(&ids) {
            assert_eq!(numbering.decode(id).as_ref(), Some(path));
        }
        ids.sort_unstable();
        assert!(ids.iter().copied().eq(0..numbering.total()), "{ids:?}");
        assert_eq!(numbering.decode(numbering.total()), None);
        let guard = PathEnd::Leaf(Leaf::Guard);
        let guards = paths
            .iter()
            .filter(|path| end_of(numbering, path) == guard)
            .count();
        let guards = u64::try_from(guards).unwrap();
        assert_eq!(numbering.count_ending(|end| end == guard), guards);
        assert_eq!(
            numbering.count_ending(|end| end != guard),
            numbering.total() - guards
        );
        // Every node the entry reaches, by any edge, lies on a path if it has paths.
        let mut on_path = vec![false; numbering.len()];
        for path in &paths {
            let mut n = path.start;
            on_path[n as usize] = true;
            for &i in &path.edges {
                if let Some(Step::Next { to, .. }) = numbering.step(n, i) {
                    n = to;
                    on_path[n as usize] = true;
                }
            }
        }
        let mut reached = vec![false; numbering.len()];
        let mut work = vec![0u32];
        while let Some(n) = work.pop() {
            if numbering.is_empty() || std::mem::replace(&mut reached[n as usize], true) {
                continue;
            }
            for i in 0..numbering.degree(n) {
                match numbering.step(n, i) {
                    Some(
                        Step::Next { to, .. }
                        | Step::End {
                            end: PathEnd::Back { to } | PathEnd::Cut { to },
                            ..
                        },
                    ) => work.push(to),
                    Some(Step::End {
                        end: PathEnd::Leaf(_),
                        ..
                    })
                    | None => {}
                }
            }
        }
        for n in 0..numbering.len() {
            if reached[n] && numbering.paths_from(u32::try_from(n).unwrap()) > 0 {
                assert!(on_path[n], "node {n} is on no path: {numbering:?}");
            }
        }
        paths
    }

    const EXIT: Succ = Succ::Leaf(Leaf::Exit);
    const GUARD: Succ = Succ::Leaf(Leaf::Guard);

    #[test]
    fn a_diamond_has_two_paths() {
        let numbering = number(
            &[vec![N(1), N(2)], vec![N(3)], vec![N(3)], vec![EXIT]],
            &[],
            MAX_PATHS,
        );
        check(&numbering);
        assert_eq!((numbering.total(), numbering.back_edges()), (2, 0));
    }

    #[test]
    fn a_loop_has_the_four_kinds_of_path() {
        // 0 → 1; 1 → 2 or exit; 2 → 1. Entry to exit, entry to the back edge, one
        // iteration, and the head to the exit.
        let numbering = number(&[vec![N(1)], vec![N(2), EXIT], vec![N(1)]], &[], MAX_PATHS);
        let paths = check(&numbering);
        assert_eq!((numbering.total(), numbering.back_edges()), (4, 1));
        assert_eq!(numbering.starts().collect::<Vec<_>>(), [0, 1]);
        assert_eq!(
            numbering.step(2, 0),
            Some(Step::End {
                end: PathEnd::Back { to: 1 },
                value: 0
            })
        );
        assert!(paths.contains(&NumberedPath {
            start: 1,
            edges: vec![0, 0]
        }));
    }

    #[test]
    fn nested_loops() {
        // 0 → 1; 1 → 2 or exit; 2 → 3; 3 → 2 (inner) or 4; 4 → 1 (outer).
        let numbering = number(
            &[
                vec![N(1)],
                vec![N(2), EXIT],
                vec![N(3)],
                vec![N(2), N(4)],
                vec![N(1)],
            ],
            &[],
            MAX_PATHS,
        );
        check(&numbering);
        // From 0 and from 1: 1→Exit, 1→2→3→back, 1→2→3→4→back. From 2: two.
        assert_eq!((numbering.total(), numbering.back_edges()), (8, 2));
    }

    #[test]
    fn a_self_loop_at_the_entry() {
        let numbering = number(&[vec![N(0), EXIT]], &[], MAX_PATHS);
        check(&numbering);
        assert_eq!((numbering.total(), numbering.back_edges()), (2, 1));
        assert_eq!(numbering.starts().collect::<Vec<_>>(), [0]);
    }

    #[test]
    fn an_irreducible_loop() {
        // 0 → 1 or 2; 1 → 2 or exit; 2 → 1 or guard: the cycle has two heads.
        let numbering = number(
            &[vec![N(1), N(2)], vec![N(2), EXIT], vec![N(1), GUARD]],
            &[],
            MAX_PATHS,
        );
        check(&numbering);
        assert_eq!(numbering.back_edges(), 1);
    }

    #[test]
    fn only_paths_encode() {
        // 0 → 1 or a ruled-out side; 1 → 2 or exit; 2 → exit; 3 is a node with no edges.
        let numbering = number(
            &[
                vec![N(1), Succ::Leaf(Leaf::Infeasible)],
                vec![N(2), EXIT],
                vec![EXIT],
                vec![],
            ],
            &[],
            MAX_PATHS,
        );
        check(&numbering);
        let path = |start, edges: &[u32]| NumberedPath {
            start,
            edges: edges.to_vec(),
        };
        assert!(numbering.encode(&path(0, &[0, 1])).is_some());
        // Ending at 1's exit and going on; stopping before an end; a ruled-out side;
        // no such edge; a start no path has; no edges.
        for bad in [
            path(0, &[0, 1, 0]),
            path(0, &[0, 1, 1]),
            path(0, &[0, 0]),
            path(0, &[1]),
            path(0, &[0, 2]),
            path(1, &[1]),
            path(3, &[]),
            path(0, &[]),
        ] {
            assert_eq!(numbering.encode(&bad), None, "{bad:?}");
        }
        assert_eq!(numbering.paths_from(3), 0);
    }

    #[test]
    fn an_infeasible_side_is_no_path() {
        let numbering = number(
            &[vec![N(1), Succ::Leaf(Leaf::Infeasible)], vec![EXIT]],
            &[],
            MAX_PATHS,
        );
        check(&numbering);
        assert_eq!(numbering.total(), 1);
        assert_eq!(numbering.step(0, 1), None);
    }

    #[test]
    fn a_recursive_call_is_a_back_edge_even_forward_in_the_search() {
        // 0 calls 1 (the inner entry) recursively; 1 → exit. Without the mark, 0 → 1 would
        // be a tree edge.
        let succ = [vec![N(1)], vec![EXIT]];
        assert_eq!(number(&succ, &[], MAX_PATHS).total(), 1);
        let numbering = number(&succ, &[(0, 1)], MAX_PATHS);
        check(&numbering);
        assert_eq!(numbering.starts().collect::<Vec<_>>(), [0, 1]);
        assert_eq!((numbering.total(), numbering.back_edges()), (2, 1));
    }

    #[test]
    fn the_folded_recursion_of_a_real_graph() {
        let (_, graph) = graph(&self_recursive());
        let numbering = Numbering::new(&graph);
        check(&numbering);
        // Both recursive calls end paths, and each returns' continuations are reached.
        assert!(numbering.back_edges() >= 2, "{numbering:?}");
        let inner = numbering.starts().nth(1).unwrap();
        assert!(
            (0..u32::try_from(graph.len()).unwrap()).any(|n| graph.is_recursive_call(n, inner)),
            "{numbering:?}"
        );
    }

    #[test]
    fn a_count_past_the_cap_is_cut() {
        // A chain of k diamonds has 2^k paths: with a cap of 4, edges get cut and the
        // pieces still number exactly.
        let k = 6;
        let mut succ = Vec::new();
        for d in 0..k {
            let base = 3 * d;
            succ.push(vec![N(base + 1), N(base + 2)]);
            succ.push(vec![N(base + 3)]);
            succ.push(vec![N(base + 3)]);
        }
        succ.push(vec![EXIT]);
        assert_eq!(number(&succ, &[], MAX_PATHS).total(), 1 << k);
        let numbering = number(&succ, &[], 4);
        check(&numbering);
        assert!(numbering.cuts() > 0);
        assert!((0..succ.len()).all(|n| numbering.paths_from(u32::try_from(n).unwrap()) <= 4 + 2));
    }

    pub(crate) fn arbitrary_graph() -> impl Strategy<Value = (Vec<Vec<Succ>>, Vec<(u32, u32)>)> {
        (1u32..10).prop_flat_map(|len| {
            let succ = prop_oneof![
                3 => (0..len).prop_map(Succ::Node),
                1 => prop_oneof![
                    Just(Leaf::Exit),
                    Just(Leaf::Guard),
                    Just(Leaf::Unresolved),
                    Just(Leaf::Collapsed),
                    Just(Leaf::Infeasible),
                ]
                .prop_map(Succ::Leaf),
            ];
            let nodes =
                proptest::collection::vec(proptest::collection::vec(succ, 0..3), len as usize);
            let recursive = proptest::collection::vec((0..len, 0..len), 0..3);
            (nodes, recursive)
        })
    }

    proptest! {
        #[test]
        fn ids_are_unique_dense_and_decode((succ, recursive) in arbitrary_graph(), cap in 1u64..20) {
            check(&number(&succ, &recursive, MAX_PATHS));
            check(&number(&succ, &recursive, cap));
        }
    }
}
