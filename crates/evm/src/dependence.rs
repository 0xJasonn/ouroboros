//! Post-dominators and control dependence on a numbering's graph.
//!
//! The graph is the one Ball–Larus numbers: an [`Edges`] table's nodes and its edges, with
//! back edges and cuts ending paths. Each way a path can end is a class with its own exit
//! vertex, and every class exit leads to one super-exit: [`Class::Exit`] (`STOP`,
//! `RETURN`, off the end), [`Class::Guard`] (`REVERT`, `INVALID`), [`Class::Unknown`] (an
//! unresolved jump or a collapsed context), and one [`Class::Back`] per back edge. An
//! edge cut at the path cap is an ordinary edge here: the cap bounds counting, not where
//! execution goes, and relevance must not depend on it, since pruning changes where the
//! cap falls. A jump the graph can't resolve thus never reaches a
//! real exit, so it can't make a node look like it post-dominates code whose paths might
//! go anywhere; and a branch with one side unknown and the other not reaches two classes,
//! so it is relevant.
//!
//! Post-dominators are Cooper, Harvey and Kennedy's iterative dominators ("A Simple, Fast
//! Dominance Algorithm", 2001) on the reversed graph, rooted at the super-exit. Control
//! dependence follows Ferrante, Ottenstein and Warren (1987): for each edge `a → b`, every
//! vertex from `b` up the post-dominator tree to `a`'s immediate post-dominator, that one
//! excluded, is control dependent on `a`. A vertex that can't reach the super-exit (a node
//! with no edges) has no post-dominator and depends on nothing.

use std::cell::OnceCell;

use crate::graph::Leaf;
use crate::paths::{Edges, Kind, PathEnd};

/// How a path ends, as a vertex in front of the super-exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Class {
    Exit,
    Guard,
    Unknown,
    /// The back edge that is node `from`'s successor `edge`.
    Back {
        from: u32,
        edge: u32,
    },
}

/// A vertex of the graph post-dominators are computed on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Vertex {
    Node(u32),
    Class(Class),
    SuperExit,
}

/// No vertex: an immediate post-dominator not known (yet).
const NONE: u32 = u32::MAX;

#[derive(Clone, Debug)]
pub struct Dependence {
    nodes: u32,
    /// The back edges, in node and edge order: class vertex `nodes + 3 + k` is the `k`th.
    back: Vec<(u32, u32)>,
    /// Each vertex's immediate post-dominator, or [`NONE`].
    ipdom: Vec<u32>,
    /// Vertex `v`'s successors are `succ[succ_start[v]..succ_start[v + 1]]`.
    succ_start: Vec<u32>,
    succ: Vec<u32>,
    /// Made on the first [`Dependence::controls`]: most callers only ask for post-dominators.
    controls: OnceCell<Controls>,
}

/// Vertex `v` is control dependent on the branch nodes `nodes[start[v]..start[v + 1]]`.
#[derive(Clone, Debug)]
struct Controls {
    start: Vec<u32>,
    nodes: Vec<u32>,
}

impl Dependence {
    pub fn new(edges: &Edges) -> Self {
        let nodes = u32::try_from(edges.len()).unwrap_or(u32::MAX);
        let mut back = Vec::new();
        for n in 0..nodes {
            for (i, kind) in (0..).zip(edges.of(n)) {
                if let Kind::End(PathEnd::Back { .. }) = kind {
                    back.push((n, i));
                }
            }
        }
        let classes = 3 + u32::try_from(back.len()).unwrap_or(u32::MAX - 3);
        let super_exit = nodes + classes;
        let vertices = super_exit as usize + 1;
        let exit = nodes;
        let guard = nodes + 1;
        let unknown = nodes + 2;

        // Successors of every vertex, as a CSR table.
        let mut succ_start = Vec::with_capacity(vertices + 1);
        let mut succ = Vec::new();
        let mut k = 0u32;
        for n in 0..nodes {
            succ_start.push(index(succ.len()));
            for &kind in edges.of(n) {
                let to = match kind {
                    Kind::None => continue,
                    Kind::Next(to) | Kind::End(PathEnd::Cut { to }) => to,
                    Kind::End(PathEnd::Leaf(Leaf::Exit)) => exit,
                    Kind::End(PathEnd::Leaf(Leaf::Guard)) => guard,
                    Kind::End(PathEnd::Leaf(
                        Leaf::Unresolved | Leaf::Collapsed | Leaf::Infeasible,
                    )) => unknown,
                    Kind::End(PathEnd::Back { .. }) => {
                        k += 1;
                        unknown + k
                    }
                };
                succ.push(to);
            }
        }
        for _ in nodes..super_exit {
            succ_start.push(index(succ.len()));
            succ.push(super_exit);
        }
        succ_start.push(index(succ.len()));
        succ_start.push(index(succ.len()));
        let successors = |v: u32| {
            let v = v as usize;
            let (s, e) = (succ_start.get(v), succ_start.get(v + 1));
            succ.get(*s.unwrap_or(&0) as usize..*e.unwrap_or(&0) as usize)
                .unwrap_or_default()
        };

        // Predecessors, for the search of the reversed graph.
        let mut pred_start = vec![0u32; vertices + 1];
        for &to in &succ {
            if let Some(count) = pred_start.get_mut(to as usize + 1) {
                *count += 1;
            }
        }
        for v in 0..vertices {
            let before = pred_start.get(v).copied().unwrap_or(0);
            if let Some(count) = pred_start.get_mut(v + 1) {
                *count += before;
            }
        }
        let mut pred = vec![0u32; succ.len()];
        let mut fill = pred_start.clone();
        for v in 0..=super_exit {
            for &to in successors(v) {
                if let Some(at) = fill.get_mut(to as usize) {
                    if let Some(slot) = pred.get_mut(*at as usize) {
                        *slot = v;
                    }
                    *at += 1;
                }
            }
        }
        let predecessors = |v: u32| {
            let v = v as usize;
            let (s, e) = (pred_start.get(v), pred_start.get(v + 1));
            pred.get(*s.unwrap_or(&0) as usize..*e.unwrap_or(&0) as usize)
                .unwrap_or_default()
        };

        // Reverse postorder of the reversed graph from the super-exit.
        let mut order = vec![NONE; vertices];
        let mut postorder = Vec::with_capacity(vertices);
        let mut seen = vec![0u64; vertices.div_ceil(64)];
        let mark = |seen: &mut [u64], v: u32| -> bool {
            let (word, bit) = (v as usize / 64, 1u64 << (v % 64));
            seen.get_mut(word).is_some_and(|w| {
                let new = *w & bit == 0;
                *w |= bit;
                new
            })
        };
        mark(&mut seen, super_exit);
        let mut stack = vec![(super_exit, 0usize)];
        while let Some(&mut (v, ref mut at)) = stack.last_mut() {
            if let Some(&p) = predecessors(v).get(*at) {
                *at += 1;
                if mark(&mut seen, p) {
                    stack.push((p, 0));
                }
            } else {
                postorder.push(v);
                stack.pop();
            }
        }
        let rpo: Vec<u32> = postorder.iter().rev().copied().collect();
        for (i, &v) in rpo.iter().enumerate() {
            if let Some(o) = order.get_mut(v as usize) {
                *o = index(i);
            }
        }

        let mut ipdom = vec![NONE; vertices];
        if let Some(root) = ipdom.get_mut(super_exit as usize) {
            *root = super_exit;
        }
        let at = |v: u32| order.get(v as usize).copied().unwrap_or(NONE);
        let mut changed = true;
        while changed {
            changed = false;
            for &v in rpo.iter().skip(1) {
                let mut new = NONE;
                for &s in successors(v) {
                    if ipdom.get(s as usize).copied().unwrap_or(NONE) == NONE {
                        continue;
                    }
                    new = if new == NONE {
                        s
                    } else {
                        let (mut a, mut b) = (s, new);
                        while a != b {
                            while at(a) > at(b) {
                                a = ipdom.get(a as usize).copied().unwrap_or(super_exit);
                            }
                            while at(b) > at(a) {
                                b = ipdom.get(b as usize).copied().unwrap_or(super_exit);
                            }
                        }
                        a
                    };
                }
                if let Some(slot) = ipdom.get_mut(v as usize)
                    && *slot != new
                {
                    *slot = new;
                    changed = true;
                }
            }
        }

        Self {
            nodes,
            back,
            ipdom,
            succ_start,
            succ,
            controls: OnceCell::new(),
        }
    }

    fn vertex(&self, v: u32) -> Option<Vertex> {
        let back_at = v.checked_sub(self.nodes + 3);
        Some(match v.checked_sub(self.nodes) {
            None => Vertex::Node(v),
            Some(0) => Vertex::Class(Class::Exit),
            Some(1) => Vertex::Class(Class::Guard),
            Some(2) => Vertex::Class(Class::Unknown),
            Some(_) => match back_at.and_then(|k| self.back.get(k as usize)) {
                Some(&(from, edge)) => Vertex::Class(Class::Back { from, edge }),
                None if v as usize + 1 == self.ipdom.len() => Vertex::SuperExit,
                None => return None,
            },
        })
    }

    fn id(&self, v: Vertex) -> Option<u32> {
        match v {
            Vertex::Node(n) => (n < self.nodes).then_some(n),
            Vertex::Class(Class::Exit) => Some(self.nodes),
            Vertex::Class(Class::Guard) => Some(self.nodes + 1),
            Vertex::Class(Class::Unknown) => Some(self.nodes + 2),
            Vertex::Class(Class::Back { from, edge }) => self
                .back
                .binary_search(&(from, edge))
                .ok()
                .map(|k| self.nodes + 3 + index(k)),
            Vertex::SuperExit => Some(index(self.ipdom.len()) - 1),
        }
    }

    /// `v`'s immediate post-dominator; `None` for the super-exit and for vertices that
    /// can't reach it.
    pub fn ipdom(&self, v: Vertex) -> Option<Vertex> {
        if v == Vertex::SuperExit {
            return None;
        }
        let p = *self.ipdom.get(self.id(v)? as usize)?;
        if p == NONE {
            return None;
        }
        self.vertex(p)
    }

    /// The branch nodes `v` is control dependent on, in node order.
    pub fn controls(&self, v: Vertex) -> &[u32] {
        let Some(v) = self.id(v) else {
            return &[];
        };
        let controls = self.controls.get_or_init(|| self.control_dependence());
        let v = v as usize;
        match (controls.start.get(v), controls.start.get(v + 1)) {
            (Some(&s), Some(&e)) => controls
                .nodes
                .get(s as usize..e as usize)
                .unwrap_or_default(),
            _ => &[],
        }
    }

    fn successors(&self, v: u32) -> &[u32] {
        let v = v as usize;
        let (s, e) = (self.succ_start.get(v), self.succ_start.get(v + 1));
        self.succ
            .get(*s.unwrap_or(&0) as usize..*e.unwrap_or(&0) as usize)
            .unwrap_or_default()
    }

    /// Walks up from each edge's target to its source's ipdom. Each vertex's nodes come out
    /// in node order, a node's repeats together, so a counting sort by vertex keeps them
    /// sorted and dropping adjacent repeats leaves each once.
    fn control_dependence(&self) -> Controls {
        let vertices = self.ipdom.len();
        let ipdom = |v: u32| self.ipdom.get(v as usize).copied().unwrap_or(NONE);
        let walks = |visit: &mut dyn FnMut(u32, u32)| {
            for n in 0..self.nodes {
                let stop = ipdom(n);
                if stop == NONE {
                    continue;
                }
                for &s in self.successors(n) {
                    // A target that can't reach the super-exit depends on nothing.
                    if ipdom(s) == NONE {
                        continue;
                    }
                    let mut runner = s;
                    while runner != stop && runner != NONE {
                        visit(runner, n);
                        runner = ipdom(runner);
                    }
                }
            }
        };
        let mut count = vec![0u32; vertices + 1];
        walks(&mut |runner, _| {
            if let Some(c) = count.get_mut(runner as usize + 1) {
                *c += 1;
            }
        });
        for v in 1..count.len() {
            let before = count.get(v - 1).copied().unwrap_or(0);
            if let Some(c) = count.get_mut(v) {
                *c += before;
            }
        }
        let mut sorted = vec![NONE; count.last().map_or(0, |&c| c as usize)];
        let mut fill = count.clone();
        walks(&mut |runner, n| {
            if let Some(at) = fill.get_mut(runner as usize) {
                if let Some(slot) = sorted.get_mut(*at as usize) {
                    *slot = n;
                }
                *at += 1;
            }
        });
        let mut start = Vec::with_capacity(vertices + 1);
        let mut nodes = Vec::with_capacity(sorted.len());
        for v in 0..vertices {
            start.push(index(nodes.len()));
            let (Some(&s), Some(&e)) = (count.get(v), count.get(v + 1)) else {
                continue;
            };
            for &n in sorted.get(s as usize..e as usize).unwrap_or_default() {
                if nodes.len() == *start.last().unwrap_or(&0) as usize || nodes.last() != Some(&n) {
                    nodes.push(n);
                }
            }
        }
        start.push(index(nodes.len()));
        Controls { start, nodes }
    }

    /// The back edges, each a class: (node, successor index), in node order.
    pub fn back_edges(&self) -> &[(u32, u32)] {
        &self.back
    }
}

fn index(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::Succ;
    use crate::paths::tests::{arbitrary_graph, number};
    use crate::paths::{MAX_PATHS, Numbering, Step};
    use Succ::Node as N;
    use Vertex::Node as V;
    use proptest::prelude::*;

    const EXIT: Succ = Succ::Leaf(Leaf::Exit);
    const GUARD: Succ = Succ::Leaf(Leaf::Guard);
    const UNRESOLVED: Succ = Succ::Leaf(Leaf::Unresolved);
    const X: Vertex = Vertex::Class(Class::Exit);
    const G: Vertex = Vertex::Class(Class::Guard);
    const U: Vertex = Vertex::Class(Class::Unknown);

    fn of(succ: &[Vec<Succ>]) -> Dependence {
        Dependence::new(number(succ, &[], MAX_PATHS).edges())
    }

    #[test]
    fn a_diamond() {
        let d = of(&[vec![N(1), N(2)], vec![N(3)], vec![N(3)], vec![EXIT]]);
        assert_eq!(d.ipdom(V(0)), Some(V(3)));
        assert_eq!(d.ipdom(V(1)), Some(V(3)));
        assert_eq!(d.ipdom(V(3)), Some(X));
        assert_eq!(d.ipdom(X), Some(Vertex::SuperExit));
        assert_eq!(d.controls(V(1)), [0]);
        assert_eq!(d.controls(V(2)), [0]);
        // Both sides reach the same exit: nothing after the join depends on the branch.
        assert_eq!(d.controls(V(3)), [0u32; 0]);
        assert_eq!(d.controls(X), [0u32; 0]);
    }

    #[test]
    fn an_if_without_else() {
        let d = of(&[vec![N(1), N(2)], vec![N(2)], vec![EXIT]]);
        assert_eq!(d.ipdom(V(0)), Some(V(2)));
        assert_eq!(d.controls(V(1)), [0]);
        assert_eq!(d.controls(V(2)), [0u32; 0]);
    }

    #[test]
    fn a_jump_listing_one_target_twice_controls_it_once() {
        let d = of(&[vec![N(1), N(1), N(2)], vec![EXIT], vec![GUARD]]);
        assert_eq!(d.controls(V(1)), [0]);
        assert_eq!(d.controls(X), [0]);
        assert_eq!(d.controls(G), [0]);
    }

    #[test]
    fn sides_ending_in_different_classes() {
        // 0 → 1 or 4; 1 → exit or 3; 3 → guard; 4 → exit. The guard depends on 1, which
        // depends on 0; the exit on both.
        let d = of(&[
            vec![N(1), N(4)],
            vec![EXIT, N(3)],
            vec![],
            vec![GUARD],
            vec![EXIT],
        ]);
        assert_eq!(d.ipdom(V(0)), Some(Vertex::SuperExit));
        assert_eq!(d.controls(G), [1]);
        assert_eq!(d.controls(X), [0, 1]);
        assert_eq!(d.controls(V(1)), [0]);
        assert_eq!(d.controls(V(3)), [1]);
        // A node with no edges reaches no exit.
        assert_eq!(d.ipdom(V(2)), None);
        assert_eq!(d.controls(V(2)), [0u32; 0]);
    }

    #[test]
    fn a_loop_ends_at_its_back_edges_class() {
        // 0 → 1; 1 → 2 or exit; 2 → 1 (back).
        let d = of(&[vec![N(1)], vec![N(2), EXIT], vec![N(1)]]);
        assert_eq!(d.back_edges(), [(2, 0)]);
        let back = Vertex::Class(Class::Back { from: 2, edge: 0 });
        assert_eq!(d.ipdom(V(2)), Some(back));
        assert_eq!(d.ipdom(V(1)), Some(Vertex::SuperExit));
        assert_eq!(d.controls(V(2)), [1]);
        assert_eq!(d.controls(back), [1]);
        assert_eq!(d.controls(X), [1]);
    }

    #[test]
    fn an_unresolved_side_post_dominates_nothing() {
        // 0 → 1 or 2; 1 → 3; 2 → unresolved; 3 → exit. Node 3 doesn't post-dominate 0:
        // the unresolved jump might go anywhere, so it ends at the unknown class.
        let d = of(&[vec![N(1), N(2)], vec![N(3)], vec![UNRESOLVED], vec![EXIT]]);
        assert_eq!(d.ipdom(V(0)), Some(Vertex::SuperExit));
        assert_eq!(d.ipdom(V(2)), Some(U));
        assert_eq!(d.controls(V(3)), [0]);
        assert_eq!(d.controls(U), [0]);
        assert_eq!(d.controls(X), [0]);
    }

    #[test]
    fn a_ruled_out_side_is_no_edge() {
        let d = of(&[vec![N(1), Succ::Leaf(Leaf::Infeasible)], vec![EXIT]]);
        assert_eq!(d.ipdom(V(0)), Some(V(1)));
        assert_eq!(d.controls(V(1)), [0u32; 0]);
    }

    /// Every vertex as an id, with its successors in the numbering's graph.
    fn successors(d: &Dependence, numbering: &Numbering) -> Vec<Vec<u32>> {
        let mut out = Vec::new();
        for n in 0..d.nodes {
            let mut s = Vec::new();
            for i in 0..numbering.degree(n) {
                let v = match numbering.step(n, i) {
                    None => continue,
                    Some(
                        Step::Next { to, .. }
                        | Step::End {
                            end: PathEnd::Cut { to },
                            ..
                        },
                    ) => V(to),
                    Some(Step::End { end, .. }) => match end {
                        PathEnd::Leaf(Leaf::Exit) => X,
                        PathEnd::Leaf(Leaf::Guard) => G,
                        PathEnd::Leaf(Leaf::Unresolved | Leaf::Collapsed | Leaf::Infeasible)
                        | PathEnd::Cut { .. } => U,
                        PathEnd::Back { .. } => Vertex::Class(Class::Back { from: n, edge: i }),
                    },
                };
                s.push(d.id(v).unwrap());
            }
            out.push(s);
        }
        let super_exit = d.id(Vertex::SuperExit).unwrap();
        for _ in d.nodes..super_exit {
            out.push(vec![super_exit]);
        }
        out.push(Vec::new());
        out
    }

    /// Whether every path from `u` to the super-exit passes `v`, by searching from `u`
    /// with `v` removed; `None` if `u` can't reach the super-exit at all.
    fn post_dominates(succ: &[Vec<u32>], v: u32, u: u32) -> Option<bool> {
        let super_exit = u32::try_from(succ.len()).unwrap() - 1;
        let reaches = |avoid: Option<u32>| {
            let mut seen = vec![false; succ.len()];
            let mut work = vec![u];
            while let Some(w) = work.pop() {
                if Some(w) == avoid || std::mem::replace(&mut seen[w as usize], true) {
                    continue;
                }
                if w == super_exit {
                    return true;
                }
                work.extend(&succ[w as usize]);
            }
            false
        };
        reaches(None).then(|| u == v || !reaches(Some(v)))
    }

    proptest! {
        #[test]
        fn matches_the_definitions((graph, recursive) in arbitrary_graph(), cap in 1u64..20) {
            for cap in [cap, MAX_PATHS] {
                let numbering = number(&graph, &recursive, cap);
                let d = Dependence::new(numbering.edges());
                let succ = successors(&d, &numbering);
                let all = u32::try_from(succ.len()).unwrap();
                let super_exit = all - 1;
                for u in 0..super_exit {
                    let ipdom = d.ipdom(d.vertex(u).unwrap()).and_then(|p| d.id(p));
                    if post_dominates(&succ, u, u).is_none() {
                        prop_assert_eq!(ipdom, None);
                    } else {
                        {
                            // The immediate post-dominator: a strict post-dominator that
                            // every other strict post-dominator post-dominates.
                            let p = ipdom.unwrap();
                            prop_assert!(p != u && post_dominates(&succ, p, u) == Some(true));
                            for w in 0..all {
                                if w != u && post_dominates(&succ, w, u) == Some(true) {
                                    prop_assert!(w == p || post_dominates(&succ, w, p) == Some(true));
                                }
                            }
                        }
                    }
                }
                // n depends on branch b: some edge b → s has n post-dominating s (or n = s),
                // and n doesn't strictly post-dominate b.
                for n in 0..super_exit {
                    let expected: Vec<u32> = (0..d.nodes)
                        .filter(|&b| {
                            post_dominates(&succ, b, b).is_some()
                                && succ[b as usize].iter().any(|&s| {
                                    post_dominates(&succ, n, s) == Some(true)
                                })
                                && !(n != b && post_dominates(&succ, n, b) == Some(true))
                        })
                        .collect();
                    prop_assert_eq!(d.controls(d.vertex(n).unwrap()), expected.as_slice(), "vertex {}", n);
                }
            }
        }
    }
}
