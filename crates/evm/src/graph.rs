//! The contextual control-flow graph: [`Blocks`] with each block copied per calling
//! context, so that the return jumps of Solidity internal functions resolve.
//!
//! A node is a block and the abstract stack it is entered with. Each slot of the abstract
//! stack is a known `JUMPDEST`, pushed as a constant; a mask, a constant whose low 16 bits
//! are all set; or unknown. Below the slots it holds, the stack is unknown. A mask is kept
//! because solc's legacy code generator jumps through function pointers as
//! `PUSH4 0xffffffff PUSH2 tag AND JUMP`, and code offsets are below 2^16, so `AND` with a
//! mask leaves a `JUMPDEST` as it is. A jump whose target slot is a known `JUMPDEST` goes
//! there, so a helper called from two places is two nodes, each returning to its own
//! caller. The known slots are the context: the return addresses pending.
//!
//! The graph is built from one entry, breadth first, so its node numbering is the same on
//! every run. Each node keeps the entry blocks of its pending frames: an edge that adds
//! known `JUMPDEST`s to the context is a call and appends its target, with the other slots
//! it adds as continuations in no function, and an edge that removes slots is a return and
//! drops as many. A call to a block already among the frames is recursive. Repeats in the
//! context itself don't decide it: the optimiser lets two call sites share one return
//! address, and a function pointer passed down is on the stack once per frame.
//!
//! Recursion is folded into a loop, so that every execution is a walk in the graph. The
//! outermost invocation keeps its context. A recursive call goes to the *inner* copy of the
//! function for its arguments, entered with the arguments the call passes and, in place of
//! the return address, a slot that stands for every continuation of that recursion: the
//! return address of each recursive call into the copy. The copy's own recursive calls go
//! back to its entry, an edge like a loop's back edge. A return through that slot has an
//! edge to each continuation, entered with its call site's stack below the return address
//! and what the callee left above it. The inner copy has its own entry stack rather than
//! the outer invocation's, because the outer one may be entered with constants (a `false`
//! argument) whose branches the inner calls take both ways. The graph doesn't tell which
//! level a return in the inner copy goes back to: a walk that follows an execution needs
//! the execution's own stack of call sites to pick the continuation.
//!
//! Slots also hold whether a value is zero, for the branch in the next block: solc tests a
//! call's success flag as `DUP1 ISZERO PUSH tag JUMPI` and tests it again at the tag, where
//! the taken side knows the flag is zero, and compiles `a || b` as a jump to a shared
//! `JUMPI` with `PUSH1 1` on one side. A branch refines the stack on each side, a pushed
//! constant is known, and a side the condition rules out ends at [`Leaf::Infeasible`].
//! Followed, that side would run code whose stack layout solc never meant for it, and read
//! a data slot as a return address.
//!
//! A jump through a selector-indexed table (Solar's dispatch, as [`dispatch`](crate::dispatch)
//! finds it) has a target no slot holds: its node gets an edge to each slot's block.
//!
//! Two caps bound the rest, heimdall's: at most [`MAX_DEPTH`] known slots on a stack, and
//! at most [`MAX_CONTEXTS`] stacks per block. An edge past either cap ends at
//! [`Leaf::Collapsed`], as a jump to an unknown target ends at [`Leaf::Unresolved`]: those
//! paths are unknown, never assumed to go anywhere.

use alloy_primitives::U256;
use rustc_hash::FxHashMap;

use crate::blocks::{Blocks, End, Target};
use crate::entries::JumpTable;
use crate::intern::{Interner, Lists};
use crate::opcode::Opcode;
use crate::program::Program;

/// The most known `JUMPDEST`s a stack may hold: deeper calls collapse.
pub const MAX_DEPTH: usize = 20;
/// The most contexts one block may have. 2,048 is the lowest power of two at which no
/// measured contract (a real-contract corpus and five DeFi projects' `src/`) collapses;
/// Liquity's `MetadataNFT` needs 1,944.
pub const MAX_CONTEXTS: u32 = 2048;

/// An abstract stack slot that holds no known `JUMPDEST` or mask.
const UNKNOWN: u32 = u32::MAX;
/// A constant whose low 16 bits are all set.
const MASK: u32 = u32::MAX - 1;
/// A value known to be zero: pushed, or branched on, in the block just left.
const ZERO: u32 = u32::MAX - 2;
/// A value known not to be zero, the same way.
const NONZERO: u32 = u32::MAX - 3;
/// [`ZERO`] and [`NONZERO`] inherited by the block being run: they decide its branches and
/// are forgotten when it ends.
const ZERO_IN: u32 = u32::MAX - 4;
const NONZERO_IN: u32 = u32::MAX - 5;
/// How many recursions a graph may fold: the slots below [`NONZERO_IN`] stand for the
/// continuations of one each.
const RECURSIONS: u32 = 1 << 20;
/// No node: the end of a block's chain of nodes.
const NO_NODE: u32 = u32::MAX;

/// Whether `slot` is a known `JUMPDEST`'s block.
pub(crate) fn is_dest(slot: u32) -> bool {
    slot < NONZERO_IN - RECURSIONS
}

/// The slot that stands for the continuations of recursion `k`.
fn continuations_slot(k: u32) -> u32 {
    NONZERO_IN - 1 - k
}

/// The recursion whose continuations `slot` stands for, if it does.
fn recursion_of(slot: u32) -> Option<u32> {
    (NONZERO_IN - RECURSIONS..NONZERO_IN)
        .contains(&slot)
        .then(|| NONZERO_IN - 1 - slot)
}

/// Whether `slot` is a pending return: a known `JUMPDEST` or a recursion's continuations.
fn is_return(slot: u32) -> bool {
    is_dest(slot) || recursion_of(slot).is_some()
}

/// Whether `slot` is known to be zero (`Some(true)`), known not to be, or neither.
fn is_zero(slot: u32) -> Option<bool> {
    match slot {
        ZERO | ZERO_IN => Some(true),
        UNKNOWN => None,
        _ => Some(false),
    }
}

/// The slot at index `cond` is a copy of the slot at `source`, negated by an odd number of
/// `ISZERO`s if `!same`: what a branch on `cond` tells about `source`.
#[derive(Clone, Copy)]
struct Link {
    cond: usize,
    source: usize,
    same: bool,
}

/// Where a path ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Leaf {
    /// `STOP`, `RETURN`, `SELFDESTRUCT` or off the end of the code.
    Exit,
    /// `REVERT`, `INVALID`, a byte that is no instruction, or a jump to a constant that
    /// is no `JUMPDEST`.
    Guard,
    /// A jump to a target the abstract stack doesn't know.
    Unresolved,
    /// An edge past [`MAX_DEPTH`] or [`MAX_CONTEXTS`], or past the `RECURSIONS` a graph
    /// may fold.
    Collapsed,
    /// The side of a branch its condition rules out.
    Infeasible,
}

/// Where an edge goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Succ {
    Node(u32),
    Leaf(Leaf),
}

#[derive(Clone, Debug)]
pub struct Graph {
    /// Each node's block.
    block: Vec<u32>,
    /// Node `n`'s abstract stack is list `n`: bottom first, without unknown slots at the
    /// bottom.
    stacks: Lists,
    /// Node `n`'s edges are `edges[edge_start[n]..edge_start[n + 1]]`: for a branch, the
    /// taken side first.
    edge_start: Vec<u32>,
    edges: Vec<Succ>,
    /// How many contexts each block has.
    contexts: Vec<u32>,
    /// Edges that ended at [`Leaf::Collapsed`] for depth, then for width.
    collapsed_depth: u32,
    collapsed_width: u32,
    /// Recursive call edges: each enters an inner copy.
    recursive_calls: u32,
    /// The recursive call edges as (from, to) nodes, sorted.
    recursive: Vec<(u32, u32)>,
    /// Returns through a recursion's continuations slot as (returning node, calling node,
    /// node returned to), sorted: the call whose return address the slot stands for picks
    /// the edge.
    returns: Vec<(u32, u32, u32)>,
}

/// What a graph holds, for measuring it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub nodes: usize,
    pub edges: usize,
    /// Blocks with at least one node.
    pub blocks_reached: usize,
    /// The most contexts any block has.
    pub max_contexts: u32,
    pub unresolved: usize,
    /// Recursive call edges.
    pub recursion: u32,
    pub collapsed_depth: u32,
    pub collapsed_width: u32,
}

fn index(i: usize) -> u32 {
    // Nodes are at most blocks times MAX_CONTEXTS, far below 2^32 for any code size.
    u32::try_from(i).unwrap_or(u32::MAX)
}

impl Graph {
    /// The graph reachable from block `entry`, entered with nothing known on the stack;
    /// `tables` are the code's selector-indexed jump tables.
    pub fn new(program: &Program, blocks: &Blocks, entry: u32, tables: &[JumpTable]) -> Self {
        // Most blocks have one or two contexts, of a few slots each, and two edges.
        let nodes = 2 * blocks.len();
        let mut builder = Builder {
            program,
            blocks,
            tables,
            graph: Graph {
                block: Vec::with_capacity(nodes),
                stacks: Lists::with_capacity(nodes, 4 * nodes),
                edge_start: Vec::with_capacity(nodes + 1),
                edges: Vec::with_capacity(2 * nodes),
                contexts: vec![0; blocks.len()],
                collapsed_depth: 0,
                collapsed_width: 0,
                recursive_calls: 0,
                recursive: Vec::new(),
                returns: Vec::new(),
            },
            newest: vec![NO_NODE; blocks.len()],
            previous: Vec::with_capacity(nodes),
            side: Vec::new(),
            frames: Lists::with_capacity(nodes, nodes),
            frame_scratch: Vec::new(),
            from_frames: Vec::new(),
            current: 0,
            recursions: Interner::default(),
            recursion: Vec::new(),
            returns: Vec::new(),
            out: Vec::new(),
        };
        builder.node(entry, &[]);
        let mut scratch = Vec::new();
        let mut next = 0;
        // Nodes are numbered as they are found and processed in that order, so each
        // node's edges are appended in node order: the edge table is built in place.
        while let Some(&block) = builder.graph.block.get(next) {
            builder
                .graph
                .edge_start
                .push(index(builder.graph.edges.len()));
            enter(builder.graph.stacks.get(index(next)), &mut scratch);
            builder.from_frames.clear();
            builder
                .from_frames
                .extend_from_slice(builder.frames.get(index(next)));
            builder.current = index(next);
            builder.successors(block, &mut scratch);
            next += 1;
        }
        builder
            .graph
            .edge_start
            .push(index(builder.graph.edges.len()));
        builder.splice_returns();
        builder.graph.recursive.sort_unstable();
        builder.graph.recursive.dedup();
        builder.graph.returns.sort_unstable();
        builder.graph.returns.dedup();
        builder.graph
    }

    /// Whether the edge from node `from` to node `to` is a recursive call: it enters the
    /// inner copy of a function already among the pending frames.
    pub fn is_recursive_call(&self, from: u32, to: u32) -> bool {
        self.recursive.binary_search(&(from, to)).is_ok()
    }

    /// Whether node `n` returns through a recursion's continuations slot: its edges go to
    /// the continuation of every recursive call into the copy, and the innermost pending
    /// one picks which ([`Self::return_to`]).
    pub fn is_recursive_return(&self, n: u32) -> bool {
        let at = self.returns.partition_point(|&(from, _, _)| from < n);
        self.returns.get(at).is_some_and(|&(from, _, _)| from == n)
    }

    /// The node `n`, a [`recursive return`](Self::is_recursive_return), returns to when the
    /// recursive call it returns from was made at node `call`.
    pub fn return_to(&self, n: u32, call: u32) -> Option<u32> {
        let at = self
            .returns
            .partition_point(|&(from, site, _)| (from, site) < (n, call));
        self.returns
            .get(at)
            .filter(|&&(from, site, _)| (from, site) == (n, call))
            .map(|&(_, _, to)| to)
    }

    /// How many nodes there are.
    pub fn len(&self) -> usize {
        self.block.len()
    }

    pub fn is_empty(&self) -> bool {
        self.block.is_empty()
    }

    /// Node `n`'s block.
    pub fn block(&self, n: u32) -> Option<u32> {
        self.block.get(n as usize).copied()
    }

    /// Node `n`'s context: the known `JUMPDEST` blocks on its stack, innermost last.
    pub fn context(&self, n: u32) -> impl Iterator<Item = u32> + '_ {
        self.stacks
            .get(n)
            .iter()
            .copied()
            .filter(|&slot| is_dest(slot))
    }

    /// Node `n`'s edges; a branch's taken side first.
    pub fn successors(&self, n: u32) -> &[Succ] {
        let n = n as usize;
        let start = self.edge_start.get(n).map_or(0, |&s| s as usize);
        let end = self.edge_start.get(n + 1).map_or(start, |&e| e as usize);
        self.edges.get(start..end).unwrap_or_default()
    }

    /// How many contexts block `b` has.
    pub fn contexts_of(&self, b: u32) -> u32 {
        self.contexts.get(b as usize).copied().unwrap_or(0)
    }

    pub fn stats(&self) -> Stats {
        Stats {
            nodes: self.len(),
            edges: self.edges.len(),
            blocks_reached: self.contexts.iter().filter(|&&c| c > 0).count(),
            max_contexts: self.contexts.iter().copied().max().unwrap_or(0),
            unresolved: self
                .edges
                .iter()
                .filter(|&&e| e == Succ::Leaf(Leaf::Unresolved))
                .count(),
            recursion: self.recursive_calls,
            collapsed_depth: self.collapsed_depth,
            collapsed_width: self.collapsed_width,
        }
    }
}

struct Builder<'a> {
    program: &'a Program,
    blocks: &'a Blocks,
    tables: &'a [JumpTable],
    graph: Graph,
    /// Each block's newest node, and each node's previous one of its block: a block has a
    /// few contexts, so a node is found by walking its block's.
    newest: Vec<u32>,
    previous: Vec<u32>,
    /// The other side's stack of the branch whose edges are being made.
    side: Vec<u32>,
    /// Node `n`'s pending frames are list `n`: the entry block of each context slot's
    /// frame, as long as the context.
    frames: Lists,
    /// The frames of the node being made.
    frame_scratch: Vec<u32>,
    /// The frames of the node whose edges are being made.
    from_frames: Vec<u32>,
    /// The node whose edges are being made.
    current: u32,
    /// Each inner copy's entry block and arguments, its id the recursion's index.
    recursions: Interner,
    recursion: Vec<Recursion>,
    /// Edges of returns through a recursion's continuations slot, by returning node, in
    /// the order they were made: spliced in for [`RETURNS`] when the graph is done.
    returns: Vec<(u32, Succ)>,
    /// The edges of the node being expanded.
    out: Vec<Succ>,
}

/// One folded recursion: its inner copy, the continuations of the recursive calls into it,
/// and the returns out of it.
struct Recursion {
    entry: Succ,
    continuations: Vec<Continuation>,
    /// Each returning node and its stack after the jump: what the callee leaves.
    returns: Vec<(u32, Box<[u32]>)>,
}

/// Where a recursive call returns to: the return address's block, the call site's stack
/// below it, and the frames of that stack.
struct Continuation {
    /// The node making the recursive call.
    call: u32,
    block: u32,
    below: Box<[u32]>,
    frames: Box<[u32]>,
}

/// Stands in a node's edges for its returns through a recursion's continuations slot,
/// which are only all known when the graph is done.
const RETURNS: Succ = Succ::Node(u32::MAX);

impl Builder<'_> {
    /// The node for entering `block` with `stack`, made if new; a leaf past a cap.
    fn node(&mut self, block: u32, stack: &[u32]) -> Succ {
        let first_known = stack
            .iter()
            .position(|&slot| slot != UNKNOWN)
            .unwrap_or(stack.len());
        let stack = stack.get(first_known..).unwrap_or_default();
        let mut n = self.newest.get(block as usize).copied().unwrap_or(NO_NODE);
        while n != NO_NODE {
            if self.graph.stacks.get(n) == stack {
                return Succ::Node(n);
            }
            n = self.previous.get(n as usize).copied().unwrap_or(NO_NODE);
        }
        let depth = stack.iter().filter(|&&slot| is_return(slot)).count();
        let calls = depth > self.from_frames.len();
        if calls && self.from_frames.contains(&block) {
            return self.recursive_call(block, stack);
        }
        if depth > MAX_DEPTH {
            self.graph.collapsed_depth += 1;
            return Succ::Leaf(Leaf::Collapsed);
        }
        let Some(contexts) = self.graph.contexts.get_mut(block as usize) else {
            return Succ::Leaf(Leaf::Unresolved);
        };
        if *contexts >= MAX_CONTEXTS {
            self.graph.collapsed_width += 1;
            return Succ::Leaf(Leaf::Collapsed);
        }
        *contexts += 1;
        let mut frames = std::mem::take(&mut self.frame_scratch);
        frames.clear();
        if calls {
            // A call that pushes more than one address, as `f(g(x))` compiles, runs the
            // callee first and leaves the others as continuations, in no function yet.
            let added = depth - self.from_frames.len();
            frames.extend(&self.from_frames);
            frames.extend(std::iter::repeat_n(UNKNOWN, added - 1));
            frames.push(block);
        } else {
            frames.extend(self.from_frames.iter().take(depth));
        }
        self.frames.push(&frames);
        self.frame_scratch = frames;
        let n = index(self.graph.block.len());
        self.graph.block.push(block);
        self.graph.stacks.push(stack);
        if let Some(newest) = self.newest.get_mut(block as usize) {
            self.previous.push(*newest);
            *newest = n;
        }
        Succ::Node(n)
    }

    /// [`Self::node`] with `frames` as the frames of the edge's source.
    fn node_from(&mut self, block: u32, stack: &[u32], frames: &[u32]) -> Succ {
        let source = std::mem::replace(&mut self.from_frames, frames.to_vec());
        let succ = self.node(block, stack);
        self.from_frames = source;
        succ
    }

    /// A call to `block`, already among the frames, with `stack`:
    /// an edge to the inner copy for its arguments, and a continuation for the copy's returns.
    fn recursive_call(&mut self, block: u32, stack: &[u32]) -> Succ {
        // The callee's return address: solc places a call's return address right after
        // the calling jump, which tells it from a function pointer passed as an argument
        // (a comparator passed down a recursive sort). Without one there, the newest.
        // Frames of ordinary calls keep the newest: they only label pending returns, and a
        // continuation can follow a call too (`f(g())` with `f`'s return address after the
        // jump to `g`), which this rule would take for `g`'s and so see recursion that isn't.
        let call_block = self
            .graph
            .block
            .get(self.current as usize)
            .copied()
            .unwrap_or(u32::MAX);
        let Some(at) = stack
            .iter()
            .rposition(|&slot| slot == call_block.wrapping_add(1))
            .or_else(|| stack.iter().rposition(|&slot| is_return(slot)))
        else {
            return Succ::Leaf(Leaf::Unresolved);
        };
        let (Some(&returns_to), Some(below), Some(arguments)) =
            (stack.get(at), stack.get(..at), stack.get(at + 1..))
        else {
            return Succ::Leaf(Leaf::Unresolved);
        };
        let key: Vec<u32> = std::iter::once(block)
            .chain(arguments.iter().copied())
            .collect();
        let k = if let Some(k) = self.recursions.find(&key) {
            k
        } else {
            let k = index(self.recursion.len());
            if k >= RECURSIONS {
                self.graph.collapsed_depth += 1;
                return Succ::Leaf(Leaf::Collapsed);
            }
            let entry_stack: Vec<u32> = std::iter::once(continuations_slot(k))
                .chain(arguments.iter().copied())
                .collect();
            self.recursions.intern(&key);
            self.recursion.push(Recursion {
                entry: Succ::Leaf(Leaf::Collapsed),
                continuations: Vec::new(),
                returns: Vec::new(),
            });
            // A function pointer among the arguments is a pending return as far as the
            // frames go, as on every call.
            let frames: Vec<u32> = std::iter::once(block)
                .chain(
                    arguments
                        .iter()
                        .filter(|&&slot| is_return(slot))
                        .map(|_| UNKNOWN),
                )
                .collect();
            let entry = self.node_from(block, &entry_stack, &frames);
            if let Some(recursion) = self.recursion.get_mut(k as usize) {
                recursion.entry = entry;
            }
            k
        };
        let Some(entry) = self.recursion.get(k as usize).map(|r| r.entry) else {
            return Succ::Leaf(Leaf::Unresolved);
        };
        if entry == Succ::Leaf(Leaf::Collapsed) {
            return entry;
        }
        self.graph.recursive_calls += 1;
        if let Succ::Node(to) = entry {
            self.graph.recursive.push((self.current, to));
        }
        // The continuation's frames are the caller's, and continuations in no function for
        // the other return addresses left below the callee's.
        let pending = below.iter().filter(|&&slot| is_return(slot)).count();
        let frames: Box<[u32]> = self
            .from_frames
            .iter()
            .copied()
            .take(pending)
            .chain(std::iter::repeat_n(
                UNKNOWN,
                pending.saturating_sub(self.from_frames.len()),
            ))
            .collect();
        let continuation = Continuation {
            call: self.current,
            block: returns_to,
            below: below.into(),
            frames,
        };
        let returns = self
            .recursion
            .get(k as usize)
            .map_or_default(|r| r.returns.clone());
        for (from, left) in &returns {
            let succ = self.continue_at(&continuation, left);
            self.returns.push((*from, succ));
            if let Succ::Node(to) = succ {
                self.graph.returns.push((*from, continuation.call, to));
            }
        }
        if let Some(recursion) = self.recursion.get_mut(k as usize) {
            recursion.continuations.push(continuation);
        }
        entry
    }

    /// A return through recursion `k`'s continuations slot, leaving `stack`: an edge to each
    /// continuation, those found later included.
    fn recursive_return(&mut self, k: u32, stack: &[u32]) -> Succ {
        let continuations = self
            .recursion
            .get_mut(k as usize)
            .map_or_default(|r| std::mem::take(&mut r.continuations));
        for continuation in &continuations {
            let succ = self.continue_at(continuation, stack);
            self.returns.push((self.current, succ));
            if let Succ::Node(to) = succ {
                self.graph
                    .returns
                    .push((self.current, continuation.call, to));
            }
        }
        if let Some(recursion) = self.recursion.get_mut(k as usize) {
            // Calls found while the continuations were out are after them.
            let found = std::mem::replace(&mut recursion.continuations, continuations);
            recursion.continuations.extend(found);
            recursion.returns.push((self.current, stack.into()));
        }
        RETURNS
    }

    /// The node a return to `continuation` reaches when the callee leaves `left`.
    fn continue_at(&mut self, continuation: &Continuation, left: &[u32]) -> Succ {
        let stack: Vec<u32> = continuation.below.iter().chain(left).copied().collect();
        self.node_from(continuation.block, &stack, &continuation.frames)
    }

    /// Replaces each [`RETURNS`] edge with the node's returns to continuations, in the
    /// order they were made, each once.
    fn splice_returns(&mut self) {
        if self.returns.is_empty() {
            return;
        }
        let mut by_node: FxHashMap<u32, Vec<Succ>> = FxHashMap::default();
        for &(from, succ) in &self.returns {
            let list = by_node.entry(from).or_default();
            if !list.contains(&succ) {
                list.push(succ);
            }
        }
        let graph = &mut self.graph;
        let mut edges = Vec::with_capacity(graph.edges.len() + self.returns.len());
        let mut edge_start = Vec::with_capacity(graph.edge_start.len());
        for n in 0..index(graph.len()) {
            edge_start.push(index(edges.len()));
            for &succ in graph.successors(n) {
                if succ == RETURNS {
                    edges.extend(by_node.get(&n).into_iter().flatten().copied());
                } else {
                    edges.push(succ);
                }
            }
        }
        edge_start.push(index(edges.len()));
        graph.edges = edges;
        graph.edge_start = edge_start;
    }

    /// Runs `block` over the abstract `stack` and appends its edges.
    fn successors(&mut self, block: u32, stack: &mut Vec<u32>) {
        let (program, blocks, tables) = (self.program, self.blocks, self.tables);
        let mut side = std::mem::take(&mut self.side);
        let mut out = std::mem::take(&mut self.out);
        out.clear();
        expand(
            self, program, blocks, tables, block, stack, &mut side, &mut out,
        );
        self.graph.edges.extend_from_slice(&out);
        self.side = side;
        self.out = out;
    }
}

/// How [`expand`] makes the nodes an edge goes to: the eager graph's builder, with its
/// frames, folded recursion and caps, or the flow's graph grown on demand ([`Grown`]).
trait Make {
    /// The node for entering `block` with `stack`, made if new; a leaf past a cap.
    fn node(&mut self, block: u32, stack: &[u32]) -> Succ;

    /// A return through recursion `k`'s continuations slot, leaving `stack`.
    fn recursive_return(&mut self, k: u32, stack: &[u32]) -> Succ;
}

/// Runs `block` over the abstract `stack` (entered as [`enter`] leaves it) and pushes its
/// edges onto `out`, making their nodes with `make`; `side` is scratch for a branch's
/// other side.
#[expect(
    clippy::too_many_arguments,
    reason = "the code, the maker and the scratch the node's expansion writes"
)]
fn expand(
    make: &mut impl Make,
    program: &Program,
    blocks: &Blocks,
    tables: &[JumpTable],
    block: u32,
    stack: &mut Vec<u32>,
    side: &mut Vec<u32>,
    out: &mut Vec<Succ>,
) {
    let mut target = UNKNOWN;
    let mut last = None;
    let mut link = None;
    // The condition slot of a closing JUMPI and what it links to, before it is popped.
    let mut branch = (UNKNOWN, None);
    for instr in program
        .instrs()
        .get(blocks.instrs(block))
        .unwrap_or_default()
    {
        if matches!(instr.op, Opcode::JumpI) {
            let cond = stack.len().checked_sub(2);
            let slot = cond
                .and_then(|at| stack.get(at))
                .copied()
                .unwrap_or(UNKNOWN);
            branch = (slot, link.filter(|link: &Link| Some(link.cond) == cond));
        }
        target = step(program, blocks, &instr.op, stack, &mut link);
        last = Some(&instr.op);
    }
    // Facts last one edge: the test they serve is in the next block, and kept longer
    // they would split nodes no later branch tells apart.
    for slot in stack.iter_mut() {
        if matches!(*slot, ZERO_IN | NONZERO_IN) {
            *slot = UNKNOWN;
        }
    }
    let resolve = |make: &mut _, to: Target, stack: &[u32]| match to {
        Target::Block(b) => Make::node(make, b, stack),
        Target::Invalid => Succ::Leaf(Leaf::Guard),
        Target::Dynamic => match recursion_of(target) {
            Some(k) => Make::recursive_return(make, k, stack),
            None if is_dest(target) => Make::node(make, target, stack),
            None => Succ::Leaf(Leaf::Unresolved),
        },
    };
    match blocks.end(block) {
        Some(End::Jump(to)) => {
            let table = tables.iter().find(|table| table.block == block);
            match table {
                Some(table)
                    if matches!(to, Target::Dynamic)
                        && !is_dest(target)
                        && recursion_of(target).is_none() =>
                {
                    for &slot in &table.slots {
                        out.push(make.node(slot, stack));
                    }
                }
                Some(_) | None => out.push(resolve(make, to, stack)),
            }
        }
        Some(End::Branch { taken, fall }) => {
            let (cond, link) = branch;
            side.clone_from(stack);
            let taken = if refine(side, cond, link, false) {
                resolve(make, taken, side)
            } else {
                Succ::Leaf(Leaf::Infeasible)
            };
            let fall = if refine(stack, cond, link, true) {
                fall.map_or(Succ::Leaf(Leaf::Exit), |f| make.node(f, stack))
            } else {
                Succ::Leaf(Leaf::Infeasible)
            };
            out.extend([taken, fall]);
        }
        Some(End::Next(to)) => out.push(make.node(to, stack)),
        Some(End::Halt) => {
            let leaf = if matches!(
                last,
                Some(Opcode::Stop | Opcode::Return | Opcode::SelfDestruct)
            ) {
                Leaf::Exit
            } else {
                Leaf::Guard
            };
            out.push(Succ::Leaf(leaf));
        }
        Some(End::OffEnd) => out.push(Succ::Leaf(Leaf::Exit)),
        None => {}
    }
}

/// Applies `op` to the abstract stack and to `link`; for a jump, returns the target slot it
/// popped.
fn step(
    program: &Program,
    blocks: &Blocks,
    op: &Opcode,
    stack: &mut Vec<u32>,
    link: &mut Option<Link>,
) -> u32 {
    let top = stack.len();
    // A push leaves the link as it is; a DUP or ISZERO of the linked slot sets it.
    let kept = match (op, *link) {
        (Opcode::Push { size: _, value: _ }, kept) => kept,
        (Opcode::Dup(depth), _) => top.checked_sub(depth.get()).map(|source| Link {
            cond: top,
            source,
            same: true,
        }),
        (Opcode::IsZero, Some(link)) if link.cond + 1 == top => Some(Link {
            same: !link.same,
            ..link
        }),
        (_, _) => None,
    };
    *link = kept;
    if let Opcode::Push { size: _, value } = op {
        stack.push(constant_slot(program, blocks, *value));
    } else if let Opcode::Dup(depth) = op {
        let slot = stack
            .len()
            .checked_sub(depth.get())
            .and_then(|at| stack.get(at))
            .copied()
            .unwrap_or(UNKNOWN);
        stack.push(slot);
    } else if let Opcode::Swap(depth) = op {
        let depth = depth.get();
        if stack.len() <= depth {
            let missing = depth + 1 - stack.len();
            stack.splice(0..0, std::iter::repeat_n(UNKNOWN, missing));
        }
        let top = stack.len() - 1;
        stack.swap(top, top - depth);
    } else if matches!(op, Opcode::And) {
        let (a, b) = (
            stack.pop().unwrap_or(UNKNOWN),
            stack.pop().unwrap_or(UNKNOWN),
        );
        stack.push(match (a, b) {
            (dest, MASK) | (MASK, dest) if is_dest(dest) => dest,
            (MASK, MASK) => MASK,
            _ => UNKNOWN,
        });
    } else if matches!(op, Opcode::IsZero) {
        let slot = stack.pop().unwrap_or(UNKNOWN);
        stack.push(match is_zero(slot) {
            Some(true) => NONZERO,
            Some(false) => ZERO,
            None => UNKNOWN,
        });
    } else if matches!(op, Opcode::Jump) {
        return stack.pop().unwrap_or(UNKNOWN);
    } else if matches!(op, Opcode::JumpI) {
        let target = stack.pop().unwrap_or(UNKNOWN);
        stack.pop();
        return target;
    } else {
        let (pops, pushes) = op.stack_io();
        stack.truncate(stack.len().saturating_sub(pops));
        stack.extend(std::iter::repeat_n(UNKNOWN, pushes));
    }
    UNKNOWN
}

impl Make for Builder<'_> {
    fn node(&mut self, block: u32, stack: &[u32]) -> Succ {
        Builder::node(self, block, stack)
    }

    fn recursive_return(&mut self, k: u32, stack: &[u32]) -> Succ {
        Builder::recursive_return(self, k, stack)
    }
}

/// A node's abstract stack as its block runs on it, into `entry`: what the node knows of
/// words being zero, [`ZERO`] and [`NONZERO`], decides the block's branch and is forgotten
/// when the block ends.
fn enter(stack: &[u32], entry: &mut Vec<u32>) {
    entry.clear();
    entry.extend(stack.iter().map(|&slot| match slot {
        ZERO => ZERO_IN,
        NONZERO => NONZERO_IN,
        slot => slot,
    }));
}

/// The slot of a constant pushed: a `JUMPDEST`'s block, a mask, zero or not zero.
fn constant_slot(program: &Program, blocks: &Blocks, value: U256) -> u32 {
    let low = U256::from(u16::MAX);
    match program.jump_dest(value).and_then(|i| blocks.block_of(i)) {
        Some(dest) => dest,
        None if value & low == low => MASK,
        None if value.is_zero() => ZERO,
        None => NONZERO,
    }
}

/// The slot of a word on a live stack, as a context knows it: a constant is a `JUMPDEST`'s
/// block or a mask as when pushed, anything else unknown. Whether it is zero is no
/// context's: a node keeps that only for its own block's branch.
pub(crate) fn live_slot(program: &Program, blocks: &Blocks, word: Option<U256>) -> u32 {
    match word.map(|value| constant_slot(program, blocks, value)) {
        Some(slot) if is_dest(slot) || slot == MASK => slot,
        Some(_) | None => UNKNOWN,
    }
}

/// `stack` with what it knows of words being zero forgotten, appended to `place`: nodes of
/// one block that differ only in that are one place in the code, entered from different
/// sides of a branch.
fn place_of(stack: &[u32], place: &mut Vec<u32>) {
    let known = |slot: u32| match slot {
        ZERO | NONZERO | ZERO_IN | NONZERO_IN => UNKNOWN,
        slot => slot,
    };
    let first = stack
        .iter()
        .position(|&slot| known(slot) != UNKNOWN)
        .unwrap_or(stack.len());
    place.extend(stack.iter().skip(first).map(|&slot| known(slot)));
}

/// The merge flow's graph, grown from the nodes it is asked about: a node is made when an
/// edge first reaches it and expanded when first asked for its edges. Its edges are a
/// function of its block and stack alone, so what any node leads to is the same whichever
/// nodes were made before: no frames, so no recursion is folded (a recursive call is a
/// deeper context, until [`MAX_DEPTH`] collapses it), and no [`MAX_CONTEXTS`] cap, which
/// counts in the order nodes are made.
#[derive(Clone, Debug)]
pub(crate) struct Grown {
    block: Vec<u32>,
    /// Node `n`'s abstract stack is list `n`, as in [`Graph`].
    stacks: Lists,
    /// Node `n`'s edges are `edges[range[n].0..range[n].1]` once expanded,
    /// [`NOT_EXPANDED`] before: nodes are expanded in the order they are asked about.
    range: Vec<(u32, u32)>,
    edges: Vec<Succ>,
    /// Each block's newest node, and each node's previous one of its block.
    newest: Vec<u32>,
    previous: Vec<u32>,
    entry: Vec<u32>,
    side: Vec<u32>,
    out: Vec<Succ>,
}

/// A node of [`Grown`] not expanded yet.
const NOT_EXPANDED: (u32, u32) = (u32::MAX, u32::MAX);

impl Grown {
    pub(crate) fn new(blocks: usize) -> Self {
        Self {
            block: Vec::new(),
            stacks: Lists::default(),
            range: Vec::new(),
            edges: Vec::new(),
            newest: vec![NO_NODE; blocks],
            previous: Vec::new(),
            entry: Vec::new(),
            side: Vec::new(),
            out: Vec::new(),
        }
    }

    /// How many nodes have been made.
    pub(crate) fn len(&self) -> usize {
        self.block.len()
    }

    pub(crate) fn block(&self, n: u32) -> Option<u32> {
        self.block.get(n as usize).copied()
    }

    /// Node `n`'s abstract stack, bottom first, without unknown slots at the bottom.
    pub(crate) fn stack(&self, n: u32) -> &[u32] {
        self.stacks.get(n)
    }

    /// Node `n`'s place, appended to `place` (see [`place_of`]).
    pub(crate) fn place(&self, n: u32, place: &mut Vec<u32>) {
        place_of(self.stack(n), place);
    }

    /// The node for entering `block` with `stack`, made if new; [`Leaf::Collapsed`] past
    /// [`MAX_DEPTH`] return addresses.
    pub(crate) fn node(&mut self, block: u32, stack: &[u32]) -> Succ {
        let first_known = stack
            .iter()
            .position(|&slot| slot != UNKNOWN)
            .unwrap_or(stack.len());
        let stack = stack.get(first_known..).unwrap_or_default();
        let mut n = self.newest.get(block as usize).copied().unwrap_or(NO_NODE);
        while n != NO_NODE {
            if self.stacks.get(n) == stack {
                return Succ::Node(n);
            }
            n = self.previous.get(n as usize).copied().unwrap_or(NO_NODE);
        }
        if stack.iter().filter(|&&slot| is_return(slot)).count() > MAX_DEPTH {
            return Succ::Leaf(Leaf::Collapsed);
        }
        let Some(newest) = self.newest.get_mut(block as usize) else {
            return Succ::Leaf(Leaf::Unresolved);
        };
        let n = index(self.block.len());
        self.previous.push(*newest);
        *newest = n;
        self.block.push(block);
        self.stacks.push(stack);
        self.range.push(NOT_EXPANDED);
        Succ::Node(n)
    }

    /// Makes node `n`'s edges, if they aren't yet.
    pub(crate) fn expand(
        &mut self,
        n: u32,
        program: &Program,
        blocks: &Blocks,
        tables: &[JumpTable],
    ) {
        let (Some(&range), Some(block)) = (self.range.get(n as usize), self.block(n)) else {
            return;
        };
        if range != NOT_EXPANDED {
            return;
        }
        let mut entry = std::mem::take(&mut self.entry);
        let mut side = std::mem::take(&mut self.side);
        let mut out = std::mem::take(&mut self.out);
        enter(self.stacks.get(n), &mut entry);
        out.clear();
        expand(
            self, program, blocks, tables, block, &mut entry, &mut side, &mut out,
        );
        let start = index(self.edges.len());
        self.edges.extend_from_slice(&out);
        if let Some(range) = self.range.get_mut(n as usize) {
            *range = (start, index(self.edges.len()));
        }
        self.entry = entry;
        self.side = side;
        self.out = out;
    }

    /// Node `n`'s edges, a branch's taken side first; none before it is expanded.
    pub(crate) fn successors(&self, n: u32) -> &[Succ] {
        match self.range.get(n as usize) {
            Some(&(start, end)) if (start, end) != NOT_EXPANDED => self
                .edges
                .get(start as usize..end as usize)
                .unwrap_or_default(),
            Some(_) | None => &[],
        }
    }
}

impl Make for Grown {
    fn node(&mut self, block: u32, stack: &[u32]) -> Succ {
        Grown::node(self, block, stack)
    }

    /// No slot of a grown graph stands for a recursion's continuations.
    fn recursive_return(&mut self, _: u32, _: &[u32]) -> Succ {
        Succ::Leaf(Leaf::Unresolved)
    }
}

/// Refines `stack`, already popped past a branch, to the side where its condition `cond` is
/// zero (`zero`) or not; false if the condition rules that side out. A link's condition is
/// a function of its source, so a known source has a known condition, already checked.
fn refine(stack: &mut [u32], cond: u32, link: Option<Link>, zero: bool) -> bool {
    if is_zero(cond).is_some_and(|known| known != zero) {
        return false;
    }
    if let Some(link) = link
        && let Some(slot) = stack.get_mut(link.source)
        && *slot == UNKNOWN
    {
        *slot = if zero == link.same { ZERO } else { NONZERO };
    }
    true
}

#[cfg(test)]
pub(crate) mod tests {
    use Item::{Label, Op, Push};

    use super::*;

    /// Bytecode with labels: `Op` is one byte, `Push(l)` a `PUSH2` of label `l`'s
    /// offset, `Label(l)` a `JUMPDEST` at `l`.
    pub(crate) enum Item {
        Op(u8),
        Push(usize),
        Label(usize),
    }

    const JUMP: u8 = 0x56;
    const JUMPI: u8 = 0x57;
    const STOP: u8 = 0x00;
    const REVERT: u8 = 0xfd;
    const PUSH0: u8 = 0x5f;
    const CALLDATALOAD: u8 = 0x35;

    fn assemble(items: &[Item]) -> Vec<u8> {
        let mut offsets = Vec::new();
        let mut at = 0u16;
        for item in items {
            match item {
                Op(_) | Label(_) => {
                    if let Label(l) = item {
                        if offsets.len() <= *l {
                            offsets.resize(*l + 1, 0);
                        }
                        offsets[*l] = at;
                    }
                    at += 1;
                }
                Push(_) => at += 3,
            }
        }
        let mut code = Vec::new();
        for item in items {
            match item {
                Op(byte) => code.push(*byte),
                Push(l) => {
                    code.push(0x61);
                    code.extend_from_slice(&offsets[*l].to_be_bytes());
                }
                Label(_) => code.push(0x5b),
            }
        }
        code
    }

    pub(crate) fn graph(items: &[Item]) -> (Blocks, Graph) {
        let program = Program::decode(&assemble(items));
        let blocks = Blocks::new(&program);
        let graph = Graph::new(&program, &blocks, 0, &[]);
        (blocks, graph)
    }

    /// The node at `block` whose context is `context`.
    fn node(graph: &Graph, block: u32, context: &[u32]) -> u32 {
        (0..index(graph.len()))
            .find(|&n| {
                graph.block(n) == Some(block) && graph.context(n).collect::<Vec<_>>() == context
            })
            .unwrap_or_else(|| panic!("no node at block {block} in context {context:?}"))
    }

    #[test]
    fn a_helper_called_twice_returns_to_each_caller() {
        // main calls h returning to r1; r1 calls h returning to r2; h returns.
        let (r1, r2, h) = (0, 1, 2);
        let (blocks, graph) = graph(&[
            Push(r1),
            Push(h),
            Op(JUMP),
            Label(r1),
            Push(r2),
            Push(h),
            Op(JUMP),
            Label(r2),
            Op(STOP),
            Label(h),
            Op(JUMP),
        ]);
        // Blocks: main 0, r1 1, r2 2, h 3. Without contexts h's return is computed.
        assert_eq!(blocks.end(3), Some(End::Jump(Target::Dynamic)));
        assert_eq!(graph.contexts_of(3), 2);
        let first = node(&graph, 3, &[1]);
        let second = node(&graph, 3, &[2]);
        assert_eq!(graph.successors(first), [Succ::Node(node(&graph, 1, &[]))]);
        assert_eq!(graph.successors(second), [Succ::Node(node(&graph, 2, &[]))]);
        let stats = graph.stats();
        assert_eq!(stats.unresolved, 0);
        assert_eq!(stats.nodes, 5);
        assert_eq!(stats.max_contexts, 2);
    }

    #[test]
    fn a_nested_call_keeps_both_return_addresses() {
        // main calls f returning to r; f calls g returning to rf; g and f return.
        let (r, f, rf, g) = (0, 1, 2, 3);
        let (_, graph) = graph(&[
            Push(r),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(f),
            Push(rf),
            Push(g),
            Op(JUMP),
            Label(rf),
            Op(JUMP),
            Label(g),
            Op(JUMP),
        ]);
        // Blocks: main 0, r 1, f 2, rf 3, g 4.
        let g_node = node(&graph, 4, &[1, 3]);
        assert_eq!(
            graph.successors(g_node),
            [Succ::Node(node(&graph, 3, &[1]))]
        );
        let rf_node = node(&graph, 3, &[1]);
        assert_eq!(
            graph.successors(rf_node),
            [Succ::Node(node(&graph, 1, &[]))]
        );
        assert_eq!(graph.stats().unresolved, 0);
    }

    #[test]
    fn a_return_address_moved_by_swaps_still_resolves() {
        // main pushes a value, then r, and calls h, which swaps r under the value, pops
        // the value and returns.
        let (r, h) = (0, 1);
        let (_, graph) = graph(&[
            Op(PUSH0),
            Push(r),
            Push(h),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(h),
            Op(0x90), // SWAP1
            Op(0x50), // POP
            Op(JUMP),
        ]);
        assert_eq!(graph.stats().unresolved, 0);
        let h_node = node(&graph, 2, &[1]);
        assert_eq!(graph.successors(h_node), [Succ::Node(node(&graph, 1, &[]))]);
    }

    #[test]
    fn a_jump_through_a_masked_function_pointer_resolves() {
        // main calls h returning to r, jumping to h as solc's legacy code generator
        // does through a function pointer: PUSH4 0xffffffff PUSH2 h AND JUMP.
        let (r, h) = (0, 1);
        // A mask that clears a low bit leaves the target unknown: PUSH1 0xfe.
        let (_, cleared) = graph(&[Op(0x60), Op(0xfe), Push(h), Op(0x16), Op(JUMP), Label(h)]);
        assert_eq!(cleared.successors(0), [Succ::Leaf(Leaf::Unresolved)]);
        let (_, graph) = graph(&[
            Push(r),
            Op(0x63),
            Op(0xff),
            Op(0xff),
            Op(0xff),
            Op(0xff),
            Push(h),
            Op(0x16), // AND
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(h),
            Op(JUMP),
        ]);
        assert_eq!(graph.stats().unresolved, 0);
        let h_node = node(&graph, 2, &[1]);
        assert_eq!(graph.successors(h_node), [Succ::Node(node(&graph, 1, &[]))]);
    }

    #[test]
    fn a_computed_jump_is_unresolved() {
        let (_, graph) = graph(&[Op(PUSH0), Op(CALLDATALOAD), Op(JUMP)]);
        assert_eq!(graph.successors(0), [Succ::Leaf(Leaf::Unresolved)]);
        assert_eq!(graph.stats().unresolved, 1);
    }

    /// Every (source block, target block) edge of the graph.
    fn block_edges(graph: &Graph) -> std::collections::BTreeSet<(u32, u32)> {
        (0..index(graph.len()))
            .flat_map(|n| {
                graph
                    .successors(n)
                    .iter()
                    .filter_map(move |succ| match *succ {
                        Succ::Node(m) => Some((graph.block(n)?, graph.block(m)?)),
                        Succ::Leaf(_) => None,
                    })
            })
            .collect()
    }

    /// The node at `block` entered as the inner copy of recursion 0, with `arguments` above
    /// the continuations slot.
    fn inner_entry(graph: &Graph, block: u32, arguments: &[u32]) -> u32 {
        let stack: Vec<u32> = std::iter::once(continuations_slot(0))
            .chain(arguments.iter().copied())
            .collect();
        (0..index(graph.len()))
            .find(|&n| graph.block(n) == Some(block) && graph.stacks.get(n) == stack.as_slice())
            .unwrap_or_else(|| panic!("no inner entry at block {block}"))
    }

    /// `f(ret)`: returns at `base` on an unknown condition, else calls itself returning to
    /// `fr`, which returns.
    pub(crate) fn self_recursive() -> Vec<Item> {
        let (r, f, fr, base) = (0, 1, 2, 3);
        vec![
            Push(r),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(f),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(base),
            Op(JUMPI),
            Push(fr),
            Push(f),
            Op(JUMP),
            Label(fr),
            Op(JUMP),
            Label(base),
            Op(JUMP),
        ]
    }

    #[test]
    fn a_recursive_call_goes_to_an_inner_copy_that_returns_to_every_continuation() {
        let (_, graph) = graph(&self_recursive());
        // Blocks: main 0, r 1, f 2, the call 3, fr 4, base 5.
        let (r, f, call, fr, base) = (1, 2, 3, 4, 5);
        let outer_call = node(&graph, call, &[r]);
        let inner = inner_entry(&graph, f, &[]);
        assert_eq!(graph.successors(outer_call), [Succ::Node(inner)]);
        // The inner copy's own recursive call goes back to its entry.
        let inner_call = (0..index(graph.len()))
            .find(|&n| graph.block(n) == Some(call) && n != outer_call)
            .unwrap();
        assert_eq!(graph.successors(inner_call), [Succ::Node(inner)]);
        assert!(graph.is_recursive_call(outer_call, inner));
        assert!(graph.is_recursive_call(inner_call, inner));
        let ordinary = (0..index(graph.len())).flat_map(|n| {
            graph
                .successors(n)
                .iter()
                .filter_map(move |&succ| match succ {
                    Succ::Node(m) => Some((n, m)),
                    Succ::Leaf(_) => None,
                })
        });
        assert_eq!(
            ordinary
                .filter(|&(n, m)| graph.is_recursive_call(n, m))
                .count(),
            2
        );
        // Every transfer an execution can make is an edge: the outermost returns to r, an
        // inner return to fr, from both returning blocks.
        let edges = block_edges(&graph);
        for edge in [(base, r), (fr, r), (base, fr), (fr, fr), (call, f)] {
            assert!(edges.contains(&edge), "missing {edge:?} in {edges:?}");
        }
        // The inner copy never returns to main's r: its return slot holds no such address.
        let inner_base = (0..index(graph.len()))
            .find(|&n| graph.block(n) == Some(base) && graph.context(n).next().is_none())
            .unwrap();
        assert!(
            graph
                .successors(inner_base)
                .iter()
                .all(|&succ| succ != Succ::Node(node(&graph, r, &[])))
        );
        // Each inner return goes back to the continuation of the call it returns from.
        let (outer_fr, inner_fr) = (node(&graph, fr, &[r]), node(&graph, fr, &[]));
        for returning in [inner_base, inner_fr] {
            assert!(graph.is_recursive_return(returning));
            assert_eq!(graph.return_to(returning, outer_call), Some(outer_fr));
            assert_eq!(graph.return_to(returning, inner_call), Some(inner_fr));
            assert_eq!(graph.return_to(returning, returning), None);
        }
        let outer_base = node(&graph, base, &[r]);
        for outer in [outer_base, outer_fr, outer_call, inner] {
            assert!(!graph.is_recursive_return(outer), "{outer}");
        }
        let stats = graph.stats();
        assert_eq!(
            (stats.recursion, stats.unresolved, stats.collapsed_depth),
            (2, 0, 0)
        );
    }

    #[test]
    fn an_inner_copy_is_entered_with_the_recursive_calls_arguments() {
        // main passes a constant 0 as f's argument, so the outermost f's branch on it falls
        // through; the recursive call passes an unknown value, so the inner copy takes both
        // sides. Reusing the outer nodes would drop the taken side.
        let (r, f, nonzero, fr) = (0, 1, 2, 3);
        let (_, graph) = graph(&[
            Push(r),
            Op(PUSH0),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            // f(ret, x): if x != 0 return; else f(fr, unknown), then return.
            Label(f),
            Push(nonzero),
            Op(JUMPI),
            Push(fr),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(f),
            Op(JUMP),
            Label(fr),
            Op(JUMP),
            Label(nonzero),
            Op(JUMP),
        ]);
        // Blocks: main 0, r 1, f 2, f's fall-through 3, fr 4, nonzero 5.
        let (f_block, nonzero_block) = (2, 5);
        let outer_f = node(&graph, f_block, &[1]);
        assert_eq!(graph.successors(outer_f)[0], Succ::Leaf(Leaf::Infeasible));
        let inner = inner_entry(&graph, f_block, &[UNKNOWN]);
        assert!(matches!(
            graph.successors(inner),
            [Succ::Node(_), Succ::Node(_)]
        ));
        assert!(block_edges(&graph).contains(&(nonzero_block, 4)));
    }

    #[test]
    fn a_function_pointer_passed_to_a_recursive_call_is_no_return_address() {
        // main calls f(cmp) returning to r. f returns at base on an unknown condition;
        // else it calls cmp returning to c1, then calls f(cmp) returning to fr. The newest
        // address on the recursive call's stack is cmp, not the return address fr.
        let (r, cmp, f, base, c1, fr) = (0, 1, 2, 3, 4, 5);
        const DUP2: u8 = 0x81;
        const POP: u8 = 0x50;
        let (_, graph) = graph(&[
            Push(r),
            Push(cmp),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(cmp),
            Op(JUMP),
            Label(f),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(base),
            Op(JUMPI),
            Push(c1),
            Op(DUP2),
            Op(JUMP),
            Label(c1),
            Push(fr),
            Op(DUP2),
            Push(f),
            Op(JUMP),
            Label(fr),
            Op(POP),
            Op(JUMP),
            Label(base),
            Op(POP),
            Op(JUMP),
        ]);
        // Blocks: main 0, r 1, cmp 2, f 3, f's call of cmp 4, c1 5, fr 6, base 7.
        let (r, cmp, c1, fr, base) = (1, 2, 5, 6, 7);
        let edges = block_edges(&graph);
        for edge in [(base, r), (fr, r), (base, fr), (fr, fr), (cmp, c1)] {
            assert!(edges.contains(&edge), "missing {edge:?} in {edges:?}");
        }
        let stats = graph.stats();
        assert_eq!((stats.unresolved, stats.collapsed_depth), (0, 0));
        assert_eq!(stats.recursion, 2);
    }

    #[test]
    fn mutual_recursion_folds_at_the_function_called_again() {
        // main calls f returning to r; f calls g returning to fr; g returns at gb on an
        // unknown condition, else calls f returning to gr; fr and gr return.
        let (r, f, fr, g, gr, gb) = (0, 1, 2, 3, 4, 5);
        let (_, graph) = graph(&[
            Push(r),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(f),
            Push(fr),
            Push(g),
            Op(JUMP),
            Label(fr),
            Op(JUMP),
            Label(g),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(gb),
            Op(JUMPI),
            Push(gr),
            Push(f),
            Op(JUMP),
            Label(gr),
            Op(JUMP),
            Label(gb),
            Op(JUMP),
        ]);
        // Blocks: main 0, r 1, f 2, fr 3, g 4, g's call 5, gr 6, gb 7.
        let (r, f, fr, call, gr, gb) = (1, 2, 3, 5, 6, 7);
        let edges = block_edges(&graph);
        // The inner f returns into g at gr; g returns to f at fr, in either copy; the
        // outermost f returns to r.
        for edge in [(call, f), (fr, gr), (gr, fr), (gb, fr), (fr, r)] {
            assert!(edges.contains(&edge), "missing {edge:?} in {edges:?}");
        }
        let stats = graph.stats();
        assert_eq!((stats.unresolved, stats.collapsed_depth), (0, 0));
        assert!(stats.recursion >= 1);
    }

    #[test]
    fn a_function_pointer_passed_down_is_no_recursion() {
        // main passes p to s, returning to r; s passes p on to q, returning to rs; q drops
        // its copy and returns, then s drops its copy and returns.
        let (r, s, rs, q, p) = (0, 1, 2, 3, 4);
        let (_, graph) = graph(&[
            Push(p),
            Push(r),
            Push(s),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(s),
            Push(rs),
            Op(0x82), // DUP3: p
            Push(q),
            Op(JUMP),
            Label(rs),
            Op(0x90), // SWAP1
            Op(0x50), // POP
            Op(JUMP),
            Label(q),
            Op(0x50), // POP
            Op(JUMP),
            Label(p),
            Op(STOP),
        ]);
        let stats = graph.stats();
        assert_eq!((stats.recursion, stats.unresolved), (0, 0));
        // Blocks: main 0, r 1, s 2, rs 3, q 4, p 5. q runs with p twice in its context.
        let q_node = node(&graph, 4, &[5, 1, 3, 5]);
        assert_eq!(
            graph.successors(q_node),
            [Succ::Node(node(&graph, 3, &[5, 1]))]
        );
    }

    #[test]
    fn a_shared_block_reached_at_two_depths_is_no_recursion() {
        // main calls f returning to r, and f calls g returning to rf; f and g both jump
        // to the same revert block e.
        let (r, f, rf, g, e) = (0, 1, 2, 3, 4);
        let (_, graph) = graph(&[
            Push(r),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(f),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(e),
            Op(JUMPI),
            Push(rf),
            Push(g),
            Op(JUMP),
            Label(rf),
            Op(JUMP),
            Label(g),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(e),
            Op(JUMPI),
            Op(JUMP),
            Label(e),
            Op(REVERT),
        ]);
        assert_eq!(graph.stats().recursion, 0);
        assert_eq!(graph.contexts_of(7), 2, "the revert block in both contexts");
    }

    #[test]
    fn a_return_address_shared_by_two_calls_is_no_recursion() {
        // As the optimiser emits: main calls f returning to r, and f calls g returning to
        // r too. Both main and g branch to the revert block e.
        let (r, f, g, e) = (0, 1, 2, 3);
        let (_, graph) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(e),
            Op(JUMPI),
            Push(r),
            Push(f),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(f),
            Push(r),
            Push(g),
            Op(JUMP),
            Label(g),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(e),
            Op(JUMPI),
            Op(JUMP),
            Label(e),
            Op(REVERT),
        ]);
        let stats = graph.stats();
        assert_eq!((stats.recursion, stats.unresolved), (0, 0));
        // Blocks: main 0 and 1, r 2, f 3, g 4 and 5, e 6.
        assert_eq!(graph.contexts_of(6), 2, "e in both contexts");
        let g_node = node(&graph, 4, &[2, 2]);
        assert!(matches!(
            graph.successors(g_node),
            [Succ::Node(_), Succ::Node(_)]
        ));
    }

    #[test]
    fn a_call_pushing_its_continuation_too_is_no_recursion() {
        // f(g()) as solc compiles it: main pushes r and then k, and jumps to g; g returns
        // to k, which jumps to f with r still pending; f calls g again, returning to rf.
        let (r, k, f, rf, g) = (0, 1, 2, 3, 4);
        let (_, graph) = graph(&[
            Push(r),
            Push(k),
            Push(g),
            Op(JUMP),
            Label(r),
            Op(STOP),
            Label(k),
            Push(f),
            Op(JUMP),
            Label(f),
            Push(rf),
            Push(g),
            Op(JUMP),
            Label(rf),
            Op(JUMP),
            Label(g),
            Op(JUMP),
        ]);
        let stats = graph.stats();
        assert_eq!((stats.recursion, stats.unresolved), (0, 0));
        // Blocks: main 0, r 1, k 2, f 3, rf 4, g 5. g runs under k, then under rf.
        assert_eq!(graph.contexts_of(5), 2);
    }

    const ISZERO: u8 = 0x15;

    /// The edges of block `b`'s only node.
    fn edges_of(graph: &Graph, b: u32) -> Vec<Succ> {
        graph.successors(node(graph, b, &[])).to_vec()
    }

    #[test]
    fn a_flag_tested_again_after_a_branch_on_it_takes_one_side() {
        // solc's check of a call's success flag: branch on ISZERO(flag), then branch on
        // the flag again on each side, where it is known.
        let (a, b, c) = (0, 1, 2);
        let (_, graph) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Op(0x80), // DUP1
            Op(ISZERO),
            Push(a),
            Op(JUMPI),
            // Block 1: the flag is nonzero, so this jumps.
            Push(c),
            Op(JUMPI),
            // Block 2: never reached; its jump would be unresolved.
            Op(JUMP),
            // Block 3: the flag is zero, so this falls through.
            Label(a),
            Push(b),
            Op(JUMPI),
            // Block 4.
            Op(PUSH0),
            Op(PUSH0),
            Op(REVERT),
            // Block 5: never reached.
            Label(b),
            Op(JUMP),
            // Block 6.
            Label(c),
            Op(STOP),
        ]);
        assert_eq!(
            edges_of(&graph, 1),
            [
                Succ::Node(node(&graph, 6, &[])),
                Succ::Leaf(Leaf::Infeasible)
            ]
        );
        assert_eq!(
            edges_of(&graph, 3),
            [
                Succ::Leaf(Leaf::Infeasible),
                Succ::Node(node(&graph, 4, &[]))
            ]
        );
        assert_eq!((graph.contexts_of(2), graph.contexts_of(5)), (0, 0));
        assert_eq!(graph.stats().unresolved, 0);
    }

    #[test]
    fn two_iszeros_keep_the_flag_and_an_iszero_of_a_known_one_decides() {
        let (a, b, x) = (0, 1, 2);
        let (_, graph) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Op(0x80), // DUP1
            Op(ISZERO),
            Op(ISZERO),
            Push(a),
            Op(JUMPI),
            // Block 1.
            Op(STOP),
            // Block 2: the flag is nonzero, so ISZERO of it is zero and this falls through.
            Label(a),
            Op(ISZERO),
            Push(b),
            Op(JUMPI),
            // Block 3: a JUMPDEST's offset is nonzero, so this falls through too.
            Push(x),
            Op(ISZERO),
            Push(b),
            Op(JUMPI),
            // Block 4.
            Op(STOP),
            // Block 5: never reached.
            Label(b),
            Op(JUMP),
            // Block 6.
            Label(x),
            Op(STOP),
        ]);
        assert_eq!(
            edges_of(&graph, 2),
            [
                Succ::Leaf(Leaf::Infeasible),
                Succ::Node(node(&graph, 3, &[]))
            ]
        );
        assert_eq!(
            edges_of(&graph, 3),
            [
                Succ::Leaf(Leaf::Infeasible),
                Succ::Node(node(&graph, 4, &[]))
            ]
        );
        assert_eq!(graph.contexts_of(5), 0);
    }

    #[test]
    fn a_short_circuit_join_entered_with_a_constant_takes_one_side() {
        // `a || b`: if a holds, push 1 and fall into the shared JUMPI; else compute b.
        let (join, rhs, done) = (0, 1, 2);
        let (_, graph) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(rhs),
            Op(JUMPI),
            // Block 1: a holds.
            Op(0x60), // PUSH1 1
            Op(0x01),
            // Block 2: the join, entered from block 1 with 1 and from block 3 with b.
            Label(join),
            Push(done),
            Op(JUMPI),
            Op(STOP),
            // Block 4.
            Label(rhs),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(join),
            Op(JUMP),
            // Block 5.
            Label(done),
            Op(STOP),
        ]);
        let joins: Vec<Vec<Succ>> = (0..index(graph.len()))
            .filter(|&n| graph.block(n) == Some(2))
            .map(|n| graph.successors(n).to_vec())
            .collect();
        let done = Succ::Node(node(&graph, 5, &[]));
        let fall = Succ::Node(node(&graph, 3, &[]));
        // The join reached from b is found first: a branch's taken side is explored first.
        assert_eq!(
            joins,
            [vec![done, fall], vec![done, Succ::Leaf(Leaf::Infeasible)]]
        );
    }

    #[test]
    fn a_pushed_constant_splits_only_the_next_block() {
        // j is entered with a pushed 1 and with an unknown value; k, a block later, once.
        let (a, j, k) = (0, 1, 2);
        let (_, graph) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(a),
            Op(JUMPI),
            Op(0x60), // PUSH1 1
            Op(0x01),
            Push(j),
            Op(JUMP),
            Label(a),
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(j),
            Op(JUMP),
            Label(j),
            Push(k),
            Op(JUMP),
            Label(k),
            Op(STOP),
        ]);
        // Blocks: 0, the push 1, a 2, j 3, k 4.
        assert_eq!((graph.contexts_of(3), graph.contexts_of(4)), (2, 1));
    }

    #[test]
    fn a_branch_on_a_pushed_zero_falls_through() {
        let a = 0;
        let (_, graph) = graph(&[Op(PUSH0), Push(a), Op(JUMPI), Op(STOP), Label(a), Op(STOP)]);
        assert_eq!(
            edges_of(&graph, 0),
            [Succ::Leaf(Leaf::Infeasible), Succ::Node(1)]
        );
        assert_eq!(graph.contexts_of(2), 0);
    }

    #[test]
    fn a_branch_on_an_unknown_value_takes_both_sides() {
        let a = 0;
        let (_, graph) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Push(a),
            Op(JUMPI),
            Op(STOP),
            Label(a),
            Op(STOP),
        ]);
        assert_eq!(
            edges_of(&graph, 0),
            [
                Succ::Node(node(&graph, 2, &[])),
                Succ::Node(node(&graph, 1, &[]))
            ]
        );
    }

    #[test]
    fn calls_nested_past_the_depth_cap_collapse() {
        // A chain of distinct functions, each calling the next before returning.
        let depth = MAX_DEPTH + 2;
        let mut items = vec![Push(1000), Push(0), Op(JUMP), Label(1000), Op(STOP)];
        for level in 0..depth {
            items.push(Label(level));
            if level + 1 < depth {
                items.extend([
                    Push(2000 + level),
                    Push(level + 1),
                    Op(JUMP),
                    Label(2000 + level),
                ]);
            }
            items.push(Op(JUMP));
        }
        let (_, graph) = graph(&items);
        let stats = graph.stats();
        assert_eq!((stats.collapsed_depth, stats.recursion), (1, 0));
    }

    #[test]
    fn a_helper_with_more_call_sites_than_the_cap_collapses() {
        // A chain of call sites to one helper h, each returning to the next site.
        let sites = MAX_CONTEXTS as usize + 10;
        let h = sites + 1;
        let mut items = Vec::new();
        for site in 0..sites {
            if site > 0 {
                items.push(Label(site));
            }
            items.extend([Push(site + 1), Push(h), Op(JUMP)]);
        }
        items.extend([Label(sites), Op(STOP), Label(h), Op(JUMP)]);
        let (blocks, graph) = graph(&items);
        let h_block = u32::try_from(blocks.len() - 1).unwrap();
        assert_eq!(graph.contexts_of(h_block), MAX_CONTEXTS);
        assert_eq!(graph.stats().collapsed_width, 1);
        assert_eq!(
            graph.contexts_of(h_block - 1),
            0,
            "the chain ends at the cap"
        );
    }

    #[test]
    fn leaves_are_classed_by_how_the_path_ends() {
        // A branch on an unknown value whose taken side is a constant that is no
        // JUMPDEST, falling into a REVERT; and a branch at the end of the code, falling
        // off it.
        let (_, reverting) = graph(&[
            Op(PUSH0),
            Op(CALLDATALOAD),
            Op(0x60),
            Op(0x07),
            Op(JUMPI),
            Op(REVERT),
        ]);
        assert_eq!(
            reverting.successors(0),
            [Succ::Leaf(Leaf::Guard), Succ::Node(1)]
        );
        assert_eq!(reverting.successors(1), [Succ::Leaf(Leaf::Guard)]);
        let (_, off_end) = graph(&[Op(PUSH0), Op(CALLDATALOAD), Op(PUSH0), Op(JUMPI)]);
        assert_eq!(
            off_end.successors(0),
            [Succ::Leaf(Leaf::Guard), Succ::Leaf(Leaf::Exit)]
        );
        let (_, stops) = graph(&[Op(STOP)]);
        assert_eq!(stops.successors(0), [Succ::Leaf(Leaf::Exit)]);
    }
}
