//! A run's path ids (`cfg-design.md`, "A run's path id", option a): the [`Record`] of a run
//! walked over each frame's contextual graph after the run.
//!
//! A frame starts in the graph from block 0, which follows the dispatcher until the run
//! enters a function's entry block, and goes on in that function's graph. The walk is
//! deterministic but for the events it reads: a branch's outcome picks its side, a jump
//! from the stack gives a target the graph may not know, and a return through a folded
//! recursion goes back to the continuation of the innermost recursive call the walk took,
//! kept on a shadow stack (the interpreter reports such a return only when it doesn't
//! fold it). Static jumps and returns to a known context need nothing. The walk moves
//! lazily: an event at a pc outside the current block first follows the static edges to
//! the block that holds it, and a frame's exit follows them to a leaf.
//!
//! Each edge the walk takes adds its value under two numberings of the function: every
//! path ([`Function::full`]), and paths over relevant branches only
//! ([`Function::pruned`]), where a side pruning deleted adds nothing, so a run gets its
//! class's id. A back edge or cut ends a piece and starts the next at its target.
//!
//! [`Record`]: crate::Record

use alloy_primitives::Address;
use fixedbitset::FixedBitSet;
use ouroboros_evm::{
    Blocks, Dependence, Entry, Graph, Leaf, NumberedPath, Numbering, Opcode, PathEnd, Program,
    Relevance, Step, Succ, dispatch,
};
use std::ops::Range;

use crate::{Event, Write};

/// One function of a code: the graph from its entry, its numberings, and its relevant
/// branches.
#[derive(Debug)]
pub struct Function {
    pub entry: Entry,
    pub graph: Graph,
    pub full: Numbering,
    pub pruned: Numbering,
    pub relevance: Relevance,
    steps: Steps,
}

/// A code analysed for walking: its blocks, the graph from block 0 for the dispatcher,
/// and each function the dispatcher hands calls to.
#[derive(Debug)]
pub struct Analysis {
    program: Program,
    blocks: Blocks,
    dispatcher: Graph,
    dispatcher_steps: Steps,
    functions: Vec<Function>,
    /// Each entry block and the first function entered there, sorted by block.
    entry_blocks: Vec<(u32, u32)>,
}

impl Analysis {
    pub fn new(bytes: &[u8]) -> Self {
        let program = Program::decode(bytes);
        let blocks = Blocks::new(&program);
        let found = dispatch(&program, &blocks);
        let dispatcher = Graph::new(&program, &blocks, 0, &found.tables);
        let instrs = program.instrs();
        let block_pcs: Vec<Option<(u32, u32)>> = (0..blocks.len())
            .map(|b| {
                let range = blocks.instrs(index(b));
                let first = instrs.get(range.start)?.pc.get();
                let last = instrs.get(range.end.checked_sub(1)?)?.pc.get();
                Some((index(first), index(last)))
            })
            .collect();
        let mut branches = FixedBitSet::with_capacity(blocks.len());
        for b in 0..blocks.len() {
            let range = blocks.instrs(index(b));
            if range
                .end
                .checked_sub(1)
                .and_then(|last| instrs.get(last))
                .is_some_and(|instr| matches!(instr.op, Opcode::JumpI))
            {
                branches.insert(b);
            }
        }
        let functions: Vec<Function> = found
            .entries
            .iter()
            .map(|&entry| {
                // A function never comes back to the dispatcher's table jump.
                let graph = Graph::new(&program, &blocks, entry.block, &[]);
                let full = Numbering::new(&graph);
                let dependence = Dependence::new(full.edges());
                let relevance = Relevance::new(&program, &blocks, &graph, &full, &dependence);
                let pruned = relevance.prune(&full);
                let steps = Steps::new(&graph, &block_pcs, Some((&pruned, &branches)), &[]);
                Function {
                    entry,
                    graph,
                    full,
                    pruned,
                    relevance,
                    steps,
                }
            })
            .collect();
        let mut entry_blocks: Vec<(u32, u32)> = functions
            .iter()
            .enumerate()
            .map(|(f, function)| (function.entry.block, index(f)))
            .collect();
        entry_blocks.sort_unstable();
        entry_blocks.dedup_by_key(|&mut (block, _)| block);
        let dispatcher_steps = Steps::new(&dispatcher, &block_pcs, None, &entry_blocks);
        Self {
            program,
            blocks,
            dispatcher,
            dispatcher_steps,
            functions,
            entry_blocks,
        }
    }

    pub fn functions(&self) -> &[Function] {
        &self.functions
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    pub fn blocks(&self) -> &Blocks {
        &self.blocks
    }

    fn function_at(&self, block: u32) -> Option<u32> {
        let at = self
            .entry_blocks
            .binary_search_by_key(&block, |&(b, _)| b)
            .ok()?;
        self.entry_blocks.get(at).map(|&(_, f)| f)
    }

    /// How function `f`'s pruned path `path`, decoded, ends.
    pub fn end(&self, f: u32, path: &NumberedPath) -> Option<PathEnd> {
        let function = self.functions.get(f as usize)?;
        let mut node = path.start;
        for &edge in &path.edges {
            match function.pruned.step(node, edge)? {
                Step::Next { to, .. } => node = to,
                Step::End { end, .. } => return Some(end),
            }
        }
        None
    }

    /// The instructions function `f`'s pruned path `path`, decoded, runs: each node's block,
    /// in order. Blocks a merged branch's sides hold aren't on it.
    pub fn instrs(&self, f: u32, path: &NumberedPath) -> Option<Vec<Range<usize>>> {
        let function = self.functions.get(f as usize)?;
        let mut node = path.start;
        let mut instrs = Vec::with_capacity(path.edges.len());
        for &edge in &path.edges {
            instrs.push(self.blocks.instrs(function.graph.block(node)?));
            match function.pruned.step(node, edge)? {
                Step::Next { to, .. } => node = to,
                Step::End { .. } => return Some(instrs),
            }
        }
        None
    }

    /// Where function `f`'s pruned path `target` leaves its path `reached`, both decoded:
    /// the first node whose edges differ. `None` if they start at different nodes or are the
    /// same path.
    pub fn flip(&self, f: u32, target: &NumberedPath, reached: &NumberedPath) -> Option<Flip> {
        let function = self.functions.get(f as usize)?;
        if target.start != reached.start {
            return None;
        }
        let mut node = target.start;
        let mut prefix = 0;
        for (&side, &other) in target.edges.iter().zip(&reached.edges) {
            if side != other {
                return Some(Flip {
                    node,
                    pc: self.last_pc(function, node)?,
                    side,
                    prefix,
                });
            }
            if function.relevance.is_branch(node) && function.relevance.is_relevant(node) {
                prefix += 1;
            }
            match function.pruned.step(node, side)? {
                Step::Next { to, .. } => node = to,
                Step::End { .. } => return None,
            }
        }
        None
    }

    /// The pc of the last instruction of node `n`'s block in `function`'s graph: a branch
    /// node's `JUMPI`.
    fn last_pc(&self, function: &Function, n: u32) -> Option<u32> {
        let range = self.blocks.instrs(function.graph.block(n)?);
        let instr = self.program.instrs().get(range.end.checked_sub(1)?)?;
        Some(index(instr.pc.get()))
    }

    /// The pcs of the `JUMPI`s relevant in every function's graph that has them, the
    /// branches a pruned id records a side of wherever a call runs them, as a set over the
    /// code's pcs. One relevant in some functions only, as shared code can be, is left out:
    /// a call running it in another function keeps the id it had, so a side no kept path
    /// took is no new coverage there.
    pub fn relevant_branches(&self) -> FixedBitSet {
        let size = self
            .program
            .instrs()
            .last()
            .map_or(0, |instr| instr.pc.get() + 1);
        let mut pcs = FixedBitSet::with_capacity(size);
        let mut elsewhere = FixedBitSet::with_capacity(size);
        for function in &self.functions {
            for n in 0..index(function.graph.len()) {
                let Some(pc) = self.last_pc(function, n) else {
                    continue;
                };
                // Only a `JUMPI` is ever relevant, so other pcs are no matter here.
                if function.relevance.is_branch(n) && function.relevance.is_relevant(n) {
                    pcs.insert(pc as usize);
                } else {
                    elsewhere.insert(pc as usize);
                }
            }
        }
        pcs.difference_with(&elsewhere);
        pcs
    }

    /// The relevant `JUMPI` sides `path`, a pruned path of function `f`, takes: each as its
    /// pc and side, 0 the jump and 1 the fall through.
    pub fn relevant_sides(&self, f: u32, path: &NumberedPath) -> Vec<(u32, u32)> {
        let Some(function) = self.functions.get(f as usize) else {
            return Vec::new();
        };
        let mut sides = Vec::new();
        let mut node = path.start;
        for &side in &path.edges {
            if function.relevance.is_branch(node)
                && function.relevance.is_relevant(node)
                && let Some(pc) = self.last_pc(function, node)
            {
                sides.push((pc, side.min(1)));
            }
            match function.pruned.step(node, side) {
                Some(Step::Next { to, .. }) => node = to,
                Some(Step::End { .. }) | None => break,
            }
        }
        sides
    }
}

/// Where a path the runs didn't take leaves one they did ([`Analysis::flip`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flip {
    /// The node whose edges differ, and the pc of its block's last instruction: the `JUMPI`.
    pub node: u32,
    pub pc: u32,
    /// The successor the path not taken takes there: 0 the jump, 1 the fall-through.
    pub side: u32,
    /// The relevant branches both paths take the same way before it.
    pub prefix: u32,
}

fn index(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// A path the walk took: where it started, the edge it took at each node (an index into
/// that node's successors) if the walk keeps them ([`Detail::Full`]), its id, and how it
/// ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Piece {
    pub start: u32,
    pub edges: Vec<u32>,
    pub id: u64,
    pub end: PathEnd,
}

/// Why a walk stopped following its frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lost {
    /// A jump the graph doesn't resolve, at `pc`; the piece ends there as unknown.
    Unresolved { pc: u32 },
    /// An edge past one of the graph's caps, at `pc`; the piece ends there as unknown.
    Collapsed { pc: u32 },
    /// The run took a side the graph rules out: a graph bug.
    Infeasible { pc: u32 },
    /// An event the walk can't place: it needed one it didn't get, got one at a pc it
    /// can't reach without another, or a jump went somewhere the graph doesn't: a bug in
    /// the graph or the recorder.
    Mismatch { pc: u32 },
}

/// How a frame's walk ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkEnd {
    /// At a leaf matching how the frame ended: an exit if it succeeded, a guard if not.
    Complete,
    /// The frame failed before reaching a guard (out of gas, a stack error): its last
    /// piece has no id.
    Aborted,
    Lost(Lost),
    /// No analysis for the frame's code.
    Unknown,
}

/// What the walk found in one frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameWalk {
    pub code: Address,
    /// The function the dispatcher handed the call to, by its index in
    /// [`Analysis::functions`]; `None` if it never did.
    pub function: Option<u32>,
    pub full: Vec<Piece>,
    pub pruned: Vec<Piece>,
    /// Writes that changed their slot, as (node, pc), in order.
    pub changing_writes: Vec<(u32, u32)>,
    pub end: WalkEnd,
    /// Under [`Detail::Lines`], the blocks the walk went through, in order, a block entered
    /// again at once listed once; empty otherwise.
    pub blocks: Vec<u32>,
}

/// One numbering's piece in progress.
struct Counter {
    start: u32,
    value: u64,
    keep: Detail,
    edges: Vec<u32>,
}

impl Counter {
    fn new(numbering: &Numbering, keep: Detail) -> Self {
        Self {
            start: 0,
            value: numbering.start(0).unwrap_or(0),
            keep,
            edges: Vec::new(),
        }
    }

    /// Takes an edge, its node's successor `i`, that does `count`. Under `pruned`, an edge
    /// pruning deleted adds nothing.
    fn take(
        &mut self,
        i: u32,
        count: Option<Count>,
        pruned: bool,
        pieces: &mut Vec<Piece>,
    ) -> Option<()> {
        match self.keep {
            Detail::Full => self.edges.push(i),
            Detail::Pruned | Detail::Lines => {}
        }
        match count {
            Some(Count {
                step: Step::Next { value, .. },
                ..
            }) => self.value += value,
            Some(Count {
                step: Step::End { end, value },
                restart,
            }) => {
                pieces.push(Piece {
                    start: self.start,
                    edges: std::mem::take(&mut self.edges),
                    id: self.value + value,
                    end,
                });
                match end {
                    PathEnd::Back { to } | PathEnd::Cut { to } => {
                        self.start = to;
                        self.value = restart?;
                    }
                    PathEnd::Leaf(_) => {}
                }
            }
            None if pruned => {}
            None => return None,
        }
        Some(())
    }
}

enum Phase {
    /// In the graph from block 0, not yet at a function's entry.
    Dispatch,
    Function {
        f: u32,
        full: Counter,
        pruned: Counter,
    },
}

/// A frame being walked.
struct Frame<'a> {
    analysis: &'a Analysis,
    /// The graph the walk is in, and its walk table.
    graph: &'a Graph,
    steps: &'a Steps,
    detail: Detail,
    phase: Phase,
    node: u32,
    /// The recursive calls taken and not yet returned from, by calling node.
    shadow: Vec<u32>,
    /// A taken branch's pc: the jump event that may follow it is already walked.
    branched: Option<u32>,
    /// Where the walk stopped: a leaf, or lost.
    done: Option<Result<Leaf, Lost>>,
    walk: FrameWalk,
}

impl<'a> Frame<'a> {
    fn new(analysis: &'a Analysis, code: Address, detail: Detail) -> Self {
        let mut frame = Self {
            analysis,
            graph: &analysis.dispatcher,
            steps: &analysis.dispatcher_steps,
            detail,
            phase: Phase::Dispatch,
            node: 0,
            shadow: Vec::new(),
            branched: None,
            done: None,
            walk: FrameWalk {
                code,
                function: None,
                full: Vec::new(),
                pruned: Vec::new(),
                changing_writes: Vec::new(),
                end: WalkEnd::Complete,
                blocks: Vec::new(),
            },
        };
        frame.ran();
        frame.enter_function();
        frame
    }

    fn graph(&self) -> &'a Graph {
        self.graph
    }

    /// In the dispatcher, at a function's entry block: goes on in that function's graph.
    fn enter_function(&mut self) {
        if !matches!(self.phase, Phase::Dispatch)
            || !self.steps.node(self.node).is_some_and(Node::enters)
        {
            return;
        }
        let Some(f) = self
            .analysis
            .dispatcher
            .block(self.node)
            .and_then(|b| self.analysis.function_at(b))
        else {
            return;
        };
        let Some(function) = self.analysis.functions.get(f as usize) else {
            return;
        };
        self.phase = Phase::Function {
            f,
            full: Counter::new(&function.full, self.detail),
            pruned: Counter::new(&function.pruned, self.detail),
        };
        self.graph = &function.graph;
        self.steps = &function.steps;
        self.node = 0;
        self.shadow.clear();
        self.walk.function = Some(f);
    }

    fn pcs(&self, n: u32) -> Option<(u32, u32)> {
        self.steps.node(n).and_then(Node::pcs)
    }

    fn successors(&self, n: u32) -> &'a [Edge] {
        self.steps.successors(n)
    }

    fn is_recursive_return(&self, n: u32) -> bool {
        self.steps.node(n).is_some_and(Node::returns)
    }

    fn lose(&mut self, lost: Lost) {
        if self.done.is_none() {
            self.done = Some(Err(lost));
        }
    }

    /// Takes the current node's edge `i`, at `pc` (for reporting).
    fn take(&mut self, i: u32, pc: u32) {
        let graph = self.graph();
        let n = self.node;
        let Some(edge) = self.successors(n).get(i as usize) else {
            return self.lose(Lost::Mismatch { pc });
        };
        let succ = edge.succ();
        if succ == Succ::Leaf(Leaf::Infeasible) {
            return self.lose(Lost::Infeasible { pc });
        }
        if let Phase::Function { f, full, pruned } = &mut self.phase
            && let Some(function) = self.analysis.functions.get(*f as usize)
        {
            // A full step fails only at a side the checks above lose the walk at, missing or
            // ruled out, or at a back edge or cut whose target starts no path; but every one
            // a walk from the entry can take does. So a walk for pruned ids needs no full one.
            let full = match self.detail {
                Detail::Full => {
                    let count = Count::new(&function.full, n, i);
                    full.take(i, count, false, &mut self.walk.full)
                }
                Detail::Pruned | Detail::Lines => Some(()),
            };
            let count = self.steps.count(edge);
            let counted = full.and_then(|()| pruned.take(i, count, true, &mut self.walk.pruned));
            if counted.is_none() {
                return self.lose(Lost::Mismatch { pc });
            }
        }
        match succ {
            Succ::Node(m) => {
                if self.steps.node(n).is_some_and(Node::calls) && graph.is_recursive_call(n, m) {
                    self.shadow.push(n);
                }
                self.node = m;
                self.ran();
                self.enter_function();
            }
            Succ::Leaf(leaf @ (Leaf::Exit | Leaf::Guard)) => self.done = Some(Ok(leaf)),
            Succ::Leaf(Leaf::Unresolved) => self.lose(Lost::Unresolved { pc }),
            Succ::Leaf(Leaf::Collapsed) => self.lose(Lost::Collapsed { pc }),
            Succ::Leaf(Leaf::Infeasible) => self.lose(Lost::Infeasible { pc }),
        }
    }

    /// The edge a return through a recursion's continuations takes: back to the innermost
    /// recursive call's continuation.
    fn recursive_return(&mut self) -> Option<u32> {
        let graph = self.graph();
        let call = self.shadow.pop()?;
        let to = graph.return_to(self.node, call)?;
        self.successors(self.node)
            .iter()
            .position(|edge| edge.succ() == Succ::Node(to))
            .map(index)
    }

    /// Follows the edges that need no event until `at` holds for the current block's pcs;
    /// with `at` never true, to a leaf. `false` if it stopped first. With `skip`, `at` holds
    /// at no node a hop leaves, so a run of hops is taken in one step.
    fn advance(&mut self, at: impl Fn(&Self, u32, u32) -> bool, skip: bool) -> bool {
        // A walk with no event moves through each node at most once per context it can
        // reach without one: past that it is in a loop no run leaves without a branch.
        for _ in 0..=self.graph().len() {
            if self.done.is_some() {
                return false;
            }
            let Some((first, last)) = self.pcs(self.node) else {
                self.lose(Lost::Mismatch { pc: u32::MAX });
                return false;
            };
            if at(self, first, last) {
                return true;
            }
            // A hop adds nothing to a pruned id, and pruned ids need nothing else of it.
            if self.detail == Detail::Pruned
                && let Some((to, end)) = self.steps.hop(self.node)
            {
                self.node = if skip { end } else { to };
                continue;
            }
            let i = if self.is_recursive_return(self.node) {
                self.recursive_return()
            } else if self.successors(self.node).len() == 1 {
                Some(0)
            } else {
                None
            };
            let Some(i) = i else {
                self.lose(Lost::Mismatch { pc: last });
                return false;
            };
            self.take(i, last);
        }
        self.lose(Lost::Mismatch { pc: u32::MAX });
        false
    }

    /// Whether a jump from the current node can go to `to`: false only where the graph fixes
    /// its one successor elsewhere.
    fn may_jump_to(&self, to: u32) -> bool {
        match self.successors(self.node) {
            [edge] if !self.is_recursive_return(self.node) => match edge.succ() {
                Succ::Node(m) => self.pcs(m).map(|(first, _)| first) == Some(to),
                Succ::Leaf(_) => true,
            },
            [..] => true,
        }
    }

    fn branch(&mut self, pc: u32, taken: bool) {
        self.branched = None;
        if self.pruned_branch(pc, taken) {
            return;
        }
        // A branch's pc ends a block with a `JUMPI`, never one with a hop.
        if !self.advance(|_, _, last| last == pc, true) {
            return;
        }
        let sides = index(self.successors(self.node).len());
        let i = match (taken, self.is_recursive_return(self.node)) {
            (true, true) => self.recursive_return(),
            (true, false) => Some(0),
            (false, true | false) => sides.checked_sub(1),
        };
        match i {
            Some(i) if sides >= 2 => {
                self.take(i, pc);
                if taken {
                    self.branched = Some(pc);
                }
            }
            Some(_) | None => self.lose(Lost::Mismatch { pc }),
        }
    }

    /// [`Frame::branch`] for pruned ids, where the run of hops before the branch and the
    /// side it takes, to a node and ending no piece, are all there is to it: the node
    /// records read once each. `false`, having changed nothing, for any other branch, which
    /// the general walk takes.
    fn pruned_branch(&mut self, pc: u32, taken: bool) -> bool {
        if self.detail != Detail::Pruned || self.done.is_some() {
            return false;
        }
        let steps = self.steps;
        let Some(mut node) = steps.node(self.node) else {
            return false;
        };
        if node.pcs().map(|(_, last)| last) != Some(pc) {
            if node.meta & Node::HOP == 0 {
                return false;
            }
            let Some(end) = steps.node(node.hop_end) else {
                return false;
            };
            node = end;
            if node.pcs().map(|(_, last)| last) != Some(pc) {
                return false;
            }
        }
        let sides = node.meta & Node::LEN;
        if node.meta & (Node::RETURNS | Node::CALLS) != 0 || sides < 2 {
            return false;
        }
        let i = if taken { 0 } else { sides - 1 };
        let Some(&edge) = steps.edges.get((node.start + i) as usize) else {
            return false;
        };
        if edge.to >= Edge::LEAF {
            return false;
        }
        match (&mut self.phase, edge.step & Edge::KIND) {
            (Phase::Function { pruned, .. }, Edge::NEXT) => pruned.value += edge.value,
            // The dispatcher numbers no paths.
            (Phase::Dispatch, _) | (Phase::Function { .. }, Edge::DELETED) => {}
            (Phase::Function { .. }, _) => return false,
        }
        self.node = edge.to;
        self.enter_function();
        if taken {
            self.branched = Some(pc);
        }
        true
    }

    fn jump(&mut self, pc: u32, to: u32) {
        if self.branched.take() == Some(pc) {
            // The taken side of the branch just walked: it must be where the run went.
            if self.done.is_none() && self.pcs(self.node).map(|(first, _)| first) != Some(to) {
                self.lose(Lost::Mismatch { pc });
            }
            return;
        }
        // A jump the graph resolves needs no event, and the interpreter reports one only on
        // some visits, so a visit whose one successor isn't `to` is one it left unreported.
        // A walk for pruned ids takes a jump that only ever leaves hops as the hop it is.
        if self.detail == Detail::Pruned && self.steps.only_hops_end(pc) {
            return;
        }
        let skip = !self.steps.ends_hop(pc);
        if !self.advance(|walk, _, last| last == pc && walk.may_jump_to(to), skip) {
            return;
        }
        let succ = self.successors(self.node);
        let i = if self.is_recursive_return(self.node) {
            self.recursive_return()
        } else if succ.len() == 1 {
            Some(0)
        } else {
            // A jump table's slots: the one the run went to.
            succ.iter()
                .position(|edge| {
                    matches!(edge.succ(), Succ::Node(m) if self.pcs(m).map(|(first, _)| first) == Some(to))
                })
                .map(index)
        };
        let Some(i) = i else {
            return self.lose(Lost::Mismatch { pc });
        };
        let goes_to = match succ.get(i as usize).map(Edge::succ) {
            Some(Succ::Node(m)) => self.pcs(m).map(|(first, _)| first) == Some(to),
            // A jump to no `JUMPDEST` halts the frame; the graph leaves the rest unknown.
            Some(Succ::Leaf(_)) => true,
            None => false,
        };
        if goes_to {
            self.take(i, pc);
        } else {
            self.lose(Lost::Mismatch { pc });
        }
    }

    fn store(&mut self, pc: u32, write: Option<&Write>) {
        self.branched = None;
        // Pruned ids need no writes.
        if self.detail == Detail::Pruned {
            return;
        }
        if !self.advance(|_, first, last| (first..=last).contains(&pc), false) {
            return;
        }
        if matches!(self.phase, Phase::Function { .. })
            && write.is_some_and(|write| write.old != write.new)
        {
            self.walk.changing_writes.push((self.node, pc));
        }
    }

    /// Ends the frame as `success` says, and puts its walk in `slot` in place of what was
    /// there.
    fn exit(&mut self, success: bool, slot: &mut FrameWalk) {
        let before = self.done;
        self.advance(|_, _, _| false, true);
        self.walk.end = match (self.done, success) {
            (Some(Ok(Leaf::Exit)), true) | (Some(Ok(Leaf::Guard)), false) => WalkEnd::Complete,
            (
                Some(Ok(Leaf::Guard | Leaf::Unresolved | Leaf::Collapsed | Leaf::Infeasible)),
                true | false,
            ) => WalkEnd::Lost(Lost::Mismatch { pc: u32::MAX }),
            // Stopped where it needed an event it didn't get: the frame halted first.
            (Some(Err(Lost::Mismatch { .. })), false) if before.is_none() => WalkEnd::Aborted,
            (Some(Err(lost)), true | false) => WalkEnd::Lost(lost),
            // Failed at the exit itself (a `RETURN` whose memory runs out of gas), or with
            // no leaf reached.
            (Some(Ok(Leaf::Exit)), false) | (None, true | false) => WalkEnd::Aborted,
        };
        std::mem::swap(slot, &mut self.walk);
    }

    /// Under [`Detail::Lines`], lists the current node's block as run.
    fn ran(&mut self) {
        if self.detail != Detail::Lines {
            return;
        }
        let Some(block) = self.graph.block(self.node) else {
            return;
        };
        if self.walk.blocks.last() != Some(&block) {
            self.walk.blocks.push(block);
        }
    }
}

/// Walks a run's `trace` and `writes` (a [`Record`](crate::Record)'s), with `analysis`
/// giving each frame's code by its code address, recording what `detail` asks for. One
/// [`FrameWalk`] per frame, in the order the frames started.
pub fn walk<'a>(
    trace: &[Event],
    writes: &[Write],
    mut analysis: impl FnMut(Address) -> Option<&'a Analysis>,
    detail: Detail,
) -> Vec<FrameWalk> {
    let mut walks: Vec<FrameWalk> = Vec::new();
    // Each open frame, innermost last, with its slot in `walks` (`None` for initcode, which
    // has none) and its walk (`None` for code with no analysis). A frame's walk goes to its
    // slot when it exits, and the frame is dropped where it is.
    let mut open: Vec<(Option<usize>, Option<Frame<'a>>)> = Vec::new();
    let mut stores = writes.iter();
    for event in trace {
        match *event {
            Event::Enter(code) => {
                open.push((
                    Some(walks.len()),
                    analysis(code).map(|a| Frame::new(a, code, detail)),
                ));
                walks.push(FrameWalk {
                    code,
                    function: None,
                    full: Vec::new(),
                    pruned: Vec::new(),
                    changing_writes: Vec::new(),
                    end: WalkEnd::Unknown,
                    blocks: Vec::new(),
                });
            }
            // Initcode has no analysis: its frame is walked as nothing, so that the frames
            // inside it still are.
            Event::EnterInit(_) => open.push((None, None)),
            Event::Exit { success } => {
                if let Some((Some(at), Some(frame))) = open.last_mut()
                    && let Some(slot) = walks.get_mut(*at)
                {
                    frame.exit(success, slot);
                }
                open.truncate(open.len().saturating_sub(1));
            }
            Event::Branch { pc, taken } => {
                if let Some((_, Some(frame))) = open.last_mut() {
                    frame.branch(pc, taken);
                }
            }
            Event::Jump { pc, to } => {
                if let Some((_, Some(frame))) = open.last_mut() {
                    frame.jump(pc, to);
                }
            }
            Event::Store { pc } => {
                let write = stores.next();
                if let Some((_, Some(frame))) = open.last_mut() {
                    frame.store(pc, write);
                }
            }
        }
    }
    walks
}

/// Consecutive iterations of each loop in `pieces`, as (loop head, the earlier
/// iteration's id, the later one's): a piece ending at a back edge to a head follows the
/// last piece that did, until a piece from that head ends some other way.
pub fn iteration_pairs(pieces: &[Piece]) -> Vec<(u32, u64, u64)> {
    let mut last: Vec<(u32, u64)> = Vec::new();
    let mut pairs = Vec::new();
    for piece in pieces {
        match piece.end {
            PathEnd::Back { to } => match last.iter_mut().find(|(head, _)| *head == to) {
                Some((_, id)) => {
                    pairs.push((to, *id, piece.id));
                    *id = piece.id;
                }
                None => last.push((to, piece.id)),
            },
            PathEnd::Leaf(_) | PathEnd::Cut { .. } => {
                last.retain(|&(head, _)| head != piece.start);
            }
        }
    }
    pairs
}

/// What a walk records of the pieces it finds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Detail {
    /// The pruned pieces' ids alone: which class of path a run took. Writes aren't walked,
    /// so [`FrameWalk::changing_writes`] stays empty.
    Pruned,
    /// The pieces under both numberings, with their edges: for checking the numberings.
    Full,
    /// The pruned pieces' ids, and the blocks each frame ran: for line coverage.
    Lines,
}

/// A graph as the walk reads it at every step: one record per node, and the graph's edges
/// in the same order. A step loads its node's record and edges, rather than a field from
/// each of the graph's columns, the block's pcs, and two sorted lists for recursion.
#[derive(Debug)]
struct Steps {
    nodes: Vec<Node>,
    /// Each node's edges, with what each does to a pruned path id: the pruned numbering
    /// lists its edges in the same order.
    edges: Vec<Edge>,
    /// By node, the value a pruned path starting there starts at: read only where an edge
    /// ends a piece at a back edge or cut. Empty for the dispatcher, which numbers no paths.
    starts: Vec<Option<u64>>,
    /// Two bits per pc: some node with a hop ends at it, and only such nodes do.
    hop_ends: FixedBitSet,
}

impl Steps {
    /// `graph`'s table, with `block_pcs` the pcs of each block's first and last
    /// instructions (none for an empty block), `pruned` the graph's pruned numbering with the
    /// blocks that end in a `JUMPI`, and `entries` the function entry blocks, sorted, as
    /// (block, function).
    fn new(
        graph: &Graph,
        block_pcs: &[Option<(u32, u32)>],
        pruned: Option<(&Numbering, &FixedBitSet)>,
        entries: &[(u32, u32)],
    ) -> Self {
        let mut nodes = Vec::with_capacity(graph.len());
        let mut edges = Vec::new();
        for n in 0..index(graph.len()) {
            let succ = graph.successors(n);
            let start = index(edges.len());
            edges.extend(
                succ.iter().zip(0..).map(|(&to, i)| {
                    Edge::new(to, pruned.and_then(|(pruned, _)| pruned.step(n, i)))
                }),
            );
            let pcs = graph
                .block(n)
                .and_then(|b| block_pcs.get(b as usize).copied().flatten());
            let calls = succ
                .iter()
                .any(|&to| matches!(to, Succ::Node(m) if graph.is_recursive_call(n, m)));
            let len = index(succ.len());
            debug_assert!(len <= Node::LEN, "node {n} has {len} edges");
            let mut meta = len & Node::LEN;
            if graph.is_recursive_return(n) {
                meta |= Node::RETURNS;
            }
            if calls {
                meta |= Node::CALLS;
            }
            if graph
                .block(n)
                .is_some_and(|b| entries.binary_search_by_key(&b, |&(b, _)| b).is_ok())
            {
                meta |= Node::ENTERS;
            }
            let hop = pruned.and_then(|(pruned, branches)| hop(graph, pruned, branches, n));
            if hop.is_some() {
                meta |= Node::HOP;
            }
            let (first, last) = pcs.unwrap_or_else(|| {
                meta |= Node::NO_PCS;
                (0, 0)
            });
            let hop = hop.unwrap_or_default();
            nodes.push(Node {
                first,
                last,
                start,
                meta,
                hop,
                hop_end: hop,
            });
        }
        // Each run of hops ends: hops make no cycle, since a cycle holds a back edge, which
        // ends a piece; the bound guards against a graph that breaks that.
        for n in 0..nodes.len() {
            let Some(&node) = nodes.get(n) else {
                continue;
            };
            if node.meta & Node::HOP == 0 {
                continue;
            }
            let mut end = node.hop;
            for _ in 0..nodes.len() {
                match nodes.get(end as usize) {
                    Some(next) if next.meta & Node::HOP != 0 => end = next.hop,
                    Some(_) | None => break,
                }
            }
            if let Some(node) = nodes.get_mut(n) {
                node.hop_end = end;
            }
        }
        let mut hop_ends = FixedBitSet::new();
        let mut other_ends = FixedBitSet::new();
        for node in &nodes {
            let Some((_, last)) = node.pcs() else {
                continue;
            };
            let ends = if node.meta & Node::HOP != 0 {
                &mut hop_ends
            } else {
                &mut other_ends
            };
            ends.grow(last as usize + 1);
            ends.insert(last as usize);
        }
        // Both bits of a pc in one word, for the one load a jump event makes.
        let mut ends = FixedBitSet::with_capacity(2 * hop_ends.len());
        for pc in hop_ends.ones() {
            ends.insert(2 * pc);
            if !other_ends.contains(pc) {
                ends.insert(2 * pc + 1);
            }
        }
        let mut starts = Vec::new();
        if let Some((pruned, _)) = pruned {
            starts.resize(graph.len(), None);
            for n in pruned.starts() {
                if let Some(start) = starts.get_mut(n as usize) {
                    *start = pruned.start(n);
                }
            }
        }
        Self {
            nodes,
            edges,
            starts,
            hop_ends: ends,
        }
    }

    fn node(&self, n: u32) -> Option<Node> {
        self.nodes.get(n as usize).copied()
    }

    /// Node `n`'s edges, in [`Graph::successors`]'s order.
    fn successors(&self, n: u32) -> &[Edge] {
        self.node(n)
            .and_then(|node| {
                let start = node.start as usize;
                self.edges
                    .get(start..start + (node.meta & Node::LEN) as usize)
            })
            .unwrap_or_default()
    }

    /// What `edge`, one of this table's, does to a pruned path id; `None` for one pruning
    /// deleted, or any in the dispatcher's.
    fn count(&self, edge: &Edge) -> Option<Count> {
        let step = edge.step()?;
        let restart = match step {
            Step::End {
                end: PathEnd::Back { to } | PathEnd::Cut { to },
                ..
            } => self.starts.get(to as usize).copied().flatten(),
            Step::Next { .. }
            | Step::End {
                end: PathEnd::Leaf(_),
                ..
            } => None,
        };
        Some(Count { step, restart })
    }

    /// Where node `n`'s hop goes, and where its run of hops ends, if it has one.
    fn hop(&self, n: u32) -> Option<(u32, u32)> {
        let node = self.node(n)?;
        (node.meta & Node::HOP != 0).then_some((node.hop, node.hop_end))
    }

    /// Whether some node with a hop ends at `pc`.
    fn ends_hop(&self, pc: u32) -> bool {
        self.hop_ends.contains(2 * pc as usize)
    }

    /// Whether every node that ends at `pc` has a hop.
    fn only_hops_end(&self, pc: u32) -> bool {
        self.hop_ends.contains(2 * pc as usize + 1)
    }
}

/// One node of a [`Steps`] table: 24 bytes, all a step past a node with a hop reads.
#[derive(Clone, Copy, Debug)]
struct Node {
    /// The pcs of its block's first and last instructions, unless [`Node::NO_PCS`].
    first: u32,
    last: u32,
    /// Where its edges start in [`Steps::edges`].
    start: u32,
    /// Its edge count under [`Node::LEN`], and the flags above it.
    meta: u32,
    /// Under [`Node::HOP`], its hop target and the end of its run of hops, the first node
    /// after it with no hop.
    hop: u32,
    hop_end: u32,
}

impl Node {
    /// It returns through a recursion's continuations slot ([`Graph::is_recursive_return`]).
    const RETURNS: u32 = 1 << 31;
    /// One of its edges is a recursive call ([`Graph::is_recursive_call`]).
    const CALLS: u32 = 1 << 30;
    /// Its block is empty: no pcs.
    const NO_PCS: u32 = 1 << 29;
    /// It has a hop ([`hop`]).
    const HOP: u32 = 1 << 28;
    /// Its block is a function's entry: only in the dispatcher's table.
    const ENTERS: u32 = 1 << 27;
    const LEN: u32 = Self::ENTERS - 1;

    fn pcs(self) -> Option<(u32, u32)> {
        (self.meta & Self::NO_PCS == 0).then_some((self.first, self.last))
    }

    fn returns(self) -> bool {
        self.meta & Self::RETURNS != 0
    }

    fn calls(self) -> bool {
        self.meta & Self::CALLS != 0
    }

    fn enters(self) -> bool {
        self.meta & Self::ENTERS != 0
    }
}

/// One edge of a [`Steps`] table: 16 bytes, where it goes and what it does to a pruned path
/// id, all a step reads of it.
#[derive(Clone, Copy, Debug)]
struct Edge {
    /// Its [`Succ`]: a node below [`Edge::LEAF`], a leaf as `LEAF` plus its code.
    to: u32,
    /// Its pruned step's kind in the low bits ([`Edge::NEXT`] and the others), and above
    /// them the leaf code, or the node a back edge or cut starts the next piece at.
    step: u32,
    value: u64,
}

impl Edge {
    const LEAF: u32 = u32::MAX - 8;
    const KIND: u32 = 0b111;
    const DELETED: u32 = 0;
    const NEXT: u32 = 1;
    const END_LEAF: u32 = 2;
    const END_BACK: u32 = 3;
    const END_CUT: u32 = 4;

    fn new(to: Succ, step: Option<Step>) -> Self {
        let to = match to {
            Succ::Node(m) => {
                debug_assert!(m < Self::LEAF, "node {m}");
                m
            }
            Succ::Leaf(leaf) => Self::LEAF + leaf_code(leaf),
        };
        let (step, value) = match step {
            None => (Self::DELETED, 0),
            Some(Step::Next { value, .. }) => (Self::NEXT, value),
            Some(Step::End { end, value }) => {
                let (kind, at) = match end {
                    PathEnd::Leaf(leaf) => (Self::END_LEAF, leaf_code(leaf)),
                    PathEnd::Back { to } => (Self::END_BACK, to),
                    PathEnd::Cut { to } => (Self::END_CUT, to),
                };
                debug_assert!(at <= u32::MAX >> 3, "node {at}");
                (kind | at << 3, value)
            }
        };
        Self { to, step, value }
    }

    fn succ(&self) -> Succ {
        match self.to.checked_sub(Self::LEAF) {
            Some(code) => Succ::Leaf(leaf_of(code)),
            None => Succ::Node(self.to),
        }
    }

    fn step(&self) -> Option<Step> {
        let value = self.value;
        let at = self.step >> 3;
        let end = match self.step & Self::KIND {
            Self::NEXT => {
                return Some(Step::Next { to: self.to, value });
            }
            Self::END_LEAF => PathEnd::Leaf(leaf_of(at)),
            Self::END_BACK => PathEnd::Back { to: at },
            Self::END_CUT => PathEnd::Cut { to: at },
            _ => return None,
        };
        Some(Step::End { end, value })
    }
}

fn leaf_code(leaf: Leaf) -> u32 {
    match leaf {
        Leaf::Exit => 0,
        Leaf::Guard => 1,
        Leaf::Unresolved => 2,
        Leaf::Collapsed => 3,
        Leaf::Infeasible => 4,
    }
}

fn leaf_of(code: u32) -> Leaf {
    match code {
        0 => Leaf::Exit,
        1 => Leaf::Guard,
        2 => Leaf::Unresolved,
        3 => Leaf::Collapsed,
        _ => Leaf::Infeasible,
    }
}

/// What taking an edge does to a path id: the numbering's step, and for a back edge or cut
/// the value of the path it starts next.
#[derive(Clone, Copy, Debug)]
struct Count {
    step: Step,
    restart: Option<u64>,
}

impl Count {
    /// Node `n`'s successor `i` under `numbering`; `None` for no such edge or one ruled out.
    fn new(numbering: &Numbering, n: u32, i: u32) -> Option<Self> {
        let step = numbering.step(n, i)?;
        let restart = match step {
            Step::End {
                end: PathEnd::Back { to } | PathEnd::Cut { to },
                ..
            } => numbering.start(to),
            Step::Next { .. }
            | Step::End {
                end: PathEnd::Leaf(_),
                ..
            } => None,
        };
        Some(Self { step, restart })
    }
}

/// Where node `n` goes by a hop: its only edge, when that goes to a node, is no recursive
/// call or return, and ends no piece, and its block, unlike those in `branches`, ends in no
/// `JUMPI`. A walk for pruned ids takes a hop without the general step: as a node's first
/// edge it adds 0 to any id, deleted by pruning or not.
fn hop(graph: &Graph, pruned: &Numbering, branches: &FixedBitSet, n: u32) -> Option<u32> {
    let &[Succ::Node(to)] = graph.successors(n) else {
        return None;
    };
    if graph.is_recursive_return(n)
        || graph.is_recursive_call(n, to)
        || graph
            .block(n)
            .is_some_and(|b| branches.contains(b as usize))
    {
        return None;
    }
    match Count::new(pruned, n, 0) {
        None => Some(to),
        Some(Count {
            step: Step::Next { value, .. },
            ..
        }) => {
            debug_assert_eq!(value, 0, "node {n}'s first edge");
            Some(to)
        }
        Some(Count {
            step: Step::End { .. },
            ..
        }) => None,
    }
}
