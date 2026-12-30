//! Targets, relevant branches, and the numbering pruned to them
//! (`cfg-design.md`, "Targets and relevant branches" and "Numbering over relevant branches
//! only").
//!
//! A target is a node whose block changes state another frame can see: `SSTORE`,
//! `TSTORE`, a call but `STATICCALL`, `CREATE`, `CREATE2` or `SELFDESTRUCT`. A branch (a
//! node with two sides that paths take) is relevant when a target or a class exit is control
//! dependent on it, directly or through other relevant branches. At every other branch
//! pruning keeps only the first side: its sides hold no target, no relevant branch and no
//! class exit, and both reach its immediate post-dominator, so the kept side leaves one
//! path per class, and numbering what is left counts each class once.

use crate::blocks::Blocks;
use crate::dependence::{Class, Dependence, Vertex};
use crate::graph::Graph;
use crate::opcode::Opcode;
use crate::paths::{Numbering, Step};
use crate::program::Program;

/// Whether `op` changes state another frame can see, so that the branches deciding
/// whether it runs are relevant. Every call but `STATICCALL` is one: a `CALL` may send
/// value, and any of them runs code that may write.
pub fn is_target(op: &Opcode) -> bool {
    match op {
        Opcode::SStore
        | Opcode::TStore
        | Opcode::Call
        | Opcode::CallCode
        | Opcode::DelegateCall
        | Opcode::Create
        | Opcode::Create2
        | Opcode::SelfDestruct => true,
        Opcode::Stop
        | Opcode::Add
        | Opcode::Mul
        | Opcode::Sub
        | Opcode::Div
        | Opcode::SDiv
        | Opcode::Mod
        | Opcode::SMod
        | Opcode::AddMod
        | Opcode::MulMod
        | Opcode::Exp
        | Opcode::SignExtend
        | Opcode::Lt
        | Opcode::Gt
        | Opcode::Slt
        | Opcode::Sgt
        | Opcode::Eq
        | Opcode::IsZero
        | Opcode::And
        | Opcode::Or
        | Opcode::Xor
        | Opcode::Not
        | Opcode::Byte
        | Opcode::Shl
        | Opcode::Shr
        | Opcode::Sar
        | Opcode::Clz
        | Opcode::Keccak256
        | Opcode::Address
        | Opcode::Balance
        | Opcode::Origin
        | Opcode::Caller
        | Opcode::CallValue
        | Opcode::CallDataLoad
        | Opcode::CallDataSize
        | Opcode::CallDataCopy
        | Opcode::CodeSize
        | Opcode::CodeCopy
        | Opcode::GasPrice
        | Opcode::ExtCodeSize
        | Opcode::ExtCodeCopy
        | Opcode::ReturnDataSize
        | Opcode::ReturnDataCopy
        | Opcode::ExtCodeHash
        | Opcode::BlockHash
        | Opcode::Coinbase
        | Opcode::Timestamp
        | Opcode::Number
        | Opcode::PrevRandao
        | Opcode::GasLimit
        | Opcode::ChainId
        | Opcode::SelfBalance
        | Opcode::BaseFee
        | Opcode::BlobHash
        | Opcode::BlobBaseFee
        | Opcode::Pop
        | Opcode::MLoad
        | Opcode::MStore
        | Opcode::MStore8
        | Opcode::SLoad
        | Opcode::Jump
        | Opcode::JumpI
        | Opcode::Pc
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::JumpDest
        | Opcode::TLoad
        | Opcode::MCopy
        | Opcode::Push { .. }
        | Opcode::Dup(_)
        | Opcode::Swap(_)
        | Opcode::Log { .. }
        | Opcode::Return
        | Opcode::StaticCall
        | Opcode::Revert
        | Opcode::Invalid
        | Opcode::Unknown(_) => false,
    }
}

/// A set of nodes as a bitset.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Nodes(Vec<u64>);

impl Nodes {
    fn with_len(len: usize) -> Self {
        Self(vec![0; len.div_ceil(64)])
    }

    fn contains(&self, n: u32) -> bool {
        self.0
            .get(n as usize / 64)
            .is_some_and(|w| w & (1 << (n % 64)) != 0)
    }

    /// Adds `n`; whether it was new.
    fn insert(&mut self, n: u32) -> bool {
        self.0.get_mut(n as usize / 64).is_some_and(|w| {
            let bit = 1 << (n % 64);
            let new = *w & bit == 0;
            *w |= bit;
            new
        })
    }
}

#[derive(Clone, Debug)]
pub struct Relevance {
    targets: Nodes,
    branches: Nodes,
    relevant: Nodes,
}

impl Relevance {
    /// The targets of `graph`'s nodes, by their blocks' instructions, and the branches
    /// relevant to them.
    pub fn new(
        program: &Program,
        blocks: &Blocks,
        graph: &Graph,
        numbering: &Numbering,
        dependence: &Dependence,
    ) -> Self {
        let instrs = program.instrs();
        Self::from_targets(numbering, dependence, |n| {
            graph.block(n).is_some_and(|b| {
                instrs
                    .get(blocks.instrs(b))
                    .unwrap_or_default()
                    .iter()
                    .any(|instr| is_target(&instr.op))
            })
        })
    }

    pub(crate) fn from_targets(
        numbering: &Numbering,
        dependence: &Dependence,
        is_target: impl Fn(u32) -> bool,
    ) -> Self {
        let len = numbering.len();
        let nodes = u32::try_from(len).unwrap_or(u32::MAX);
        let mut targets = Nodes::with_len(len);
        let mut branches = Nodes::with_len(len);
        for n in 0..nodes {
            if is_target(n) {
                targets.insert(n);
            }
            let sides = (0..numbering.degree(n))
                .filter(|&i| has_paths(numbering, n, i))
                .count();
            if sides >= 2 {
                branches.insert(n);
            }
        }
        // Everything a target or a class exit depends on, transitively.
        let mut relevant = Nodes::with_len(len);
        let mut work: Vec<Vertex> = (0..nodes)
            .filter(|&n| targets.contains(n))
            .map(Vertex::Node)
            .chain(
                [Class::Exit, Class::Guard, Class::Unknown]
                    .into_iter()
                    .chain(
                        dependence
                            .back_edges()
                            .iter()
                            .map(|&(from, edge)| Class::Back { from, edge }),
                    )
                    .map(Vertex::Class),
            )
            .collect();
        while let Some(v) = work.pop() {
            for &b in dependence.controls(v) {
                if relevant.insert(b) {
                    work.push(Vertex::Node(b));
                }
            }
        }
        Self {
            targets,
            branches,
            relevant,
        }
    }

    pub fn is_target(&self, n: u32) -> bool {
        self.targets.contains(n)
    }

    /// Whether node `n` has two sides that paths take.
    pub fn is_branch(&self, n: u32) -> bool {
        self.branches.contains(n)
    }

    pub fn is_relevant(&self, n: u32) -> bool {
        self.relevant.contains(n)
    }

    /// `numbering` with each irrelevant branch reduced to its first side.
    pub fn prune(&self, numbering: &Numbering) -> Numbering {
        numbering.pruned(|n, i| {
            if !self.is_branch(n) || self.is_relevant(n) {
                return true;
            }
            let first = (0..numbering.degree(n)).find(|&j| has_paths(numbering, n, j));
            first == Some(i)
        })
    }
}

/// Whether some path takes node `n`'s successor `i`: a side its condition allows that
/// isn't a node from which no path goes on.
fn has_paths(numbering: &Numbering, n: u32, i: u32) -> bool {
    match numbering.step(n, i) {
        None => false,
        Some(Step::End { .. }) => true,
        Some(Step::Next { to, .. }) => numbering.paths_from(to) > 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::graph::{Leaf, Succ};
    use crate::paths::tests::{arbitrary_graph, number};
    use crate::paths::{MAX_PATHS, NumberedPath, PathEnd};
    use Succ::Node as N;
    use proptest::prelude::*;

    const EXIT: Succ = Succ::Leaf(Leaf::Exit);
    const GUARD: Succ = Succ::Leaf(Leaf::Guard);

    /// The numbering, its relevance with `targets`, and the pruned numbering.
    fn prune(succ: &[Vec<Succ>], targets: &[u32]) -> (Numbering, Relevance, Numbering) {
        let numbering = number(succ, &[], MAX_PATHS);
        let dependence = Dependence::new(numbering.edges());
        let relevance = Relevance::from_targets(&numbering, &dependence, |n| targets.contains(&n));
        let pruned = relevance.prune(&numbering);
        (numbering, relevance, pruned)
    }

    #[test]
    fn a_require_before_a_write_is_relevant() {
        // 0 → 1 (writes) or guard; 1 → exit.
        let (numbering, relevance, pruned) = prune(&[vec![N(1), GUARD], vec![EXIT]], &[1]);
        assert!(relevance.is_relevant(0));
        assert_eq!((numbering.total(), pruned.total()), (2, 2));
    }

    #[test]
    fn an_irrelevant_diamond_before_a_relevant_branch_counts_once() {
        // 0 → 1 or 2 → 3; 3 → 4 (writes) → exit, or guard.
        let (numbering, relevance, pruned) = prune(
            &[
                vec![N(1), N(2)],
                vec![N(3)],
                vec![N(3)],
                vec![N(4), GUARD],
                vec![EXIT],
            ],
            &[4],
        );
        assert!(!relevance.is_relevant(0));
        assert!(relevance.is_relevant(3));
        assert!(relevance.is_branch(0) && !relevance.is_branch(1));
        assert_eq!((numbering.total(), pruned.total()), (4, 2));
        // The kept side is the first.
        assert_eq!(pruned.step(0, 1), None);
    }

    #[test]
    fn a_check_after_the_last_write_is_relevant() {
        // 0 writes → 1; 1 → exit or guard: the revert undoes the write.
        let (_, relevance, pruned) = prune(&[vec![N(1)], vec![EXIT, GUARD]], &[0]);
        assert!(relevance.is_relevant(1));
        assert_eq!(pruned.total(), 2);
    }

    #[test]
    fn a_branch_whose_sides_both_revert_is_irrelevant() {
        let (numbering, relevance, pruned) = prune(&[vec![GUARD, GUARD]], &[]);
        assert!(relevance.is_branch(0));
        assert!(!relevance.is_relevant(0));
        assert_eq!((numbering.total(), pruned.total()), (2, 1));
    }

    #[test]
    fn relevance_is_transitive() {
        // 0 → 1 or 3; 1 → 2 (writes) or 3; 2 → 3; 3 → exit. The write depends on 1 only,
        // and 1 on 0: with direct relevance alone, pruning 0 would lose the path 0 → 3.
        let (_, relevance, pruned) = prune(
            &[vec![N(1), N(3)], vec![N(2), N(3)], vec![N(3)], vec![EXIT]],
            &[2],
        );
        assert!(relevance.is_relevant(1));
        assert!(relevance.is_relevant(0));
        assert_eq!(pruned.total(), 3);
    }

    #[test]
    fn a_loop_exit_is_relevant() {
        // 0 → 1; 1 → 2 or exit; 2 → 1: the back edge is its own class.
        let (_, relevance, pruned) = prune(&[vec![N(1)], vec![N(2), EXIT], vec![N(1)]], &[]);
        assert!(relevance.is_relevant(1));
        assert_eq!(pruned.total(), 4);
    }

    #[test]
    fn pruning_undoes_cuts_it_no_longer_needs() {
        // Six diamonds in a row, no target: 64 paths, cut at a cap of 4; pruned, one path.
        let mut succ = Vec::new();
        for d in 0..6 {
            let base = 3 * d;
            succ.push(vec![N(base + 1), N(base + 2)]);
            succ.push(vec![N(base + 3)]);
            succ.push(vec![N(base + 3)]);
        }
        succ.push(vec![EXIT]);
        let numbering = number(&succ, &[], 4);
        assert!(numbering.cuts() > 0);
        let dependence = Dependence::new(numbering.edges());
        let relevance = Relevance::from_targets(&numbering, &dependence, |_| false);
        let pruned = relevance.prune(&numbering);
        assert_eq!((pruned.total(), pruned.cuts()), (1, 0));
    }

    #[test]
    fn targets_by_opcode() {
        for op in [
            Opcode::SStore,
            Opcode::TStore,
            Opcode::Call,
            Opcode::CallCode,
            Opcode::DelegateCall,
            Opcode::Create,
            Opcode::Create2,
            Opcode::SelfDestruct,
        ] {
            assert!(is_target(&op), "{op:?}");
        }
        for op in [Opcode::StaticCall, Opcode::SLoad, Opcode::Log { topics: 2 }] {
            assert!(!is_target(&op), "{op:?}");
        }
    }

    /// What a path decides: its start, the targets it passes and the sides it takes at
    /// relevant branches in order, and how it ends.
    #[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
    enum Event {
        Target(u32),
        Branch(u32, u32),
        End(String),
    }

    fn signature(
        numbering: &Numbering,
        relevance: &Relevance,
        path: &NumberedPath,
    ) -> (u32, Vec<Event>) {
        let mut events = Vec::new();
        let mut n = path.start;
        for &i in &path.edges {
            if relevance.is_target(n) {
                events.push(Event::Target(n));
            }
            if relevance.is_relevant(n) {
                events.push(Event::Branch(n, i));
            }
            match numbering.step(n, i).unwrap() {
                Step::Next { to, .. } => n = to,
                Step::End { end, .. } => events.push(Event::End(match end {
                    PathEnd::Leaf(Leaf::Exit) => "exit".to_owned(),
                    PathEnd::Leaf(Leaf::Guard) => "guard".to_owned(),
                    PathEnd::Leaf(Leaf::Unresolved | Leaf::Collapsed | Leaf::Infeasible)
                    | PathEnd::Cut { .. } => "unknown".to_owned(),
                    PathEnd::Back { .. } => format!("back {n} {i}"),
                })),
            }
        }
        (path.start, events)
    }

    fn signatures(numbering: &Numbering, relevance: &Relevance) -> Vec<(u32, Vec<Event>)> {
        let mut out: Vec<_> = (0..numbering.total())
            .map(|id| signature(numbering, relevance, &numbering.decode(id).unwrap()))
            .collect();
        out.sort();
        out
    }

    proptest! {
        #[test]
        fn pruning_keeps_one_path_per_signature(
            (succ, recursive) in arbitrary_graph(),
            targets in proptest::collection::vec(any::<bool>(), 10),
        ) {
            let numbering = number(&succ, &recursive, MAX_PATHS);
            let dependence = Dependence::new(numbering.edges());
            let relevance = Relevance::from_targets(&numbering, &dependence, |n| {
                targets.get(n as usize).copied().unwrap_or(false)
            });
            let pruned = relevance.prune(&numbering);
            let before = signatures(&numbering, &relevance);
            let after = signatures(&pruned, &relevance);
            let mut distinct = before;
            distinct.dedup();
            // Every signature survives, once.
            let mut unique = after.clone();
            unique.dedup();
            prop_assert_eq!(&unique, &after);
            prop_assert_eq!(distinct, after);
        }
    }
}
