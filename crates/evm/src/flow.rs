//! Where stack words go: for each node of the contextual graph ([`Grown`]), the stack slots at its
//! entry whose words reach a *sink* on some walk from there. A sink is an operand that makes
//! a query nonlinear (a product or quotient of two words that aren't constants, a power, a
//! shift by a word) or one the engine wants concrete: a memory, storage or calldata
//! location, a jump target, anything a call, a create or a log takes.
//!
//! [`Machine::merged_diamond`](crate::interp) merges two sides of a fork into one path whose
//! differing words are `ite`s. That pays when the merged words stay out of sinks and costs
//! when one feeds, say, a 512-bit `mulDiv`: both sides' terms end up inside every later
//! query. Kuznetsov et al. (PLDI 2012, query count estimation) decide a merge by what the
//! merged values reach later; this is that test, worked out once per node of the code
//! instead of per merge.
//!
//! A word stored to memory, storage or transient storage is not a sink: the pass follows
//! only the stack, so a merged word stored and loaded into a product later goes unseen.
//! Counting stores as sinks would block most merges that pay, since Solidity hashes mapping
//! keys and returns results through memory: on Foundry #18970's role-manager checks it
//! leaves four times the paths and twice the time of merging every diamond.
//!
//! Each block is summarized once, whatever its contexts: which entry slots each word it
//! leaves comes from, and which entry slots reach a sink inside it. Slots are counted from
//! the top of the stack, so a summary holds at any height. A node's slots that reach a
//! sink are its block's own and, traced back through the summary, those of every node it
//! goes to: a backward fixpoint over the graph, like liveness. An edge to an unknown place
//! (an unresolved jump, a collapsed context) counts every slot.
//!
//! The graph is grown from the forks the engine asks about, not built for the whole code:
//! a fork's node is its block entered with the return addresses its live stack holds, and
//! the flow makes, expands and solves only what that node reaches. A node's edges, sinks
//! and whether it can end other than in a revert follow from its block and stack alone
//! ([`Grown`]), so a node solved for one fork holds for every later one, and each answer is
//! the same whichever forks asked before. On the bench's contracts the forks reach 8 to 32%
//! of the graph a whole-code build makes.

use std::cell::RefCell;

use alloy_primitives::U256;
use rustc_hash::FxHashMap;

use crate::blocks::{Blocks, End};
use crate::entries::{JumpTable, dispatch};
use crate::graph::{Grown, Leaf, Succ, is_dest, live_slot};
use crate::intern::Lists;
use crate::interp::stack_only;
use crate::opcode::Opcode;
use crate::program::Program;
use crate::word::Word;

/// How many slots from the top a [`Slots`] tracks. A merge's differing words are at the top
/// of the stack, and solc reaches at most 16 words down, so deeper slots are only the
/// caller frames' words; counting them as reaching a sink keeps a set two words wide
/// instead of the EVM's 1,024 slots, sixteen.
const TRACKED: usize = u128::BITS as usize;
/// The most nodes between a branch and its join that [`Flow::join`] looks through: a side
/// the engine runs ahead goes at most 64 instructions.
const REGION: usize = 64;
/// No node.
const NONE: u32 = u32::MAX;

/// A set of stack slots, counted from the top: slot 0 is the top word. Slots from
/// [`TRACKED`] down are in every set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Slots(u128);

impl Slots {
    const EMPTY: Self = Self(0);
    const ALL: Self = Self(u128::MAX);

    fn one(slot: usize) -> Self {
        let mut slots = Self::EMPTY;
        slots.insert(slot);
        slots
    }

    /// Adds `slot`; an untracked slot is in already.
    fn insert(&mut self, slot: usize) {
        if slot < TRACKED {
            self.0 |= 1 << slot;
        }
    }

    pub(crate) fn contains(&self, slot: usize) -> bool {
        slot >= TRACKED || self.0 & (1 << slot) != 0
    }

    fn union_with(&mut self, other: &Self) {
        self.0 |= other.0;
    }

    fn iter(&self) -> impl Iterator<Item = usize> + '_ {
        let mut rest = self.0;
        std::iter::from_fn(move || {
            (rest != 0).then(|| {
                let bit = rest.trailing_zeros() as usize;
                rest &= rest - 1;
                bit
            })
        })
    }

    /// The tracked slots below `count`.
    fn below(count: usize) -> Self {
        Self(
            u128::MAX
                .checked_shr(index(TRACKED.saturating_sub(count)))
                .unwrap_or(0),
        )
    }
}

/// An alternative of a [`Cond`] that never holds: no join's stack holds every slot.
const NEVER: Slots = Slots::ALL;
/// The most [`Cond`]s a block or node keeps; past it, a cond's slots are plain sinks.
const CONDS: usize = 4;

/// Slots that reach an operand which is a sink unless, for one of `unless`, every slot in
/// it holds a constant where the merged path gets there: `x * y` is linear when `y` is a
/// constant, whether the code pushed it or only the path made it one. An alternative is
/// [`NEVER`] when its operand is built from a word read from outside the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cond {
    sinks: Slots,
    unless: [Slots; 2],
}

impl Cond {
    const NONE: Self = Self {
        sinks: Slots::EMPTY,
        unless: [NEVER, NEVER],
    };

    /// Whether `concrete`, the slots that hold constants, meets one of the alternatives.
    fn met(&self, concrete: Slots) -> bool {
        self.unless
            .iter()
            .any(|alt| *alt != NEVER && alt.0 & !concrete.0 == 0)
    }
}

/// At most [`CONDS`] conds, inline: a block or node has none or a few.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Conds {
    len: u8,
    items: [Cond; CONDS],
}

impl Conds {
    const EMPTY: Self = Self {
        len: 0,
        items: [Cond::NONE; CONDS],
    };

    fn items(&self) -> &[Cond] {
        self.items.get(..usize::from(self.len)).unwrap_or_default()
    }

    /// Adds `cond`: its slots already in `plain` drop out, a cond with the same
    /// alternatives takes the rest, and past [`CONDS`] they join `plain`.
    fn add(&mut self, mut cond: Cond, plain: &mut Slots) {
        cond.sinks.0 &= !plain.0;
        if cond.sinks == Slots::EMPTY {
            return;
        }
        let [a, b] = cond.unless;
        cond.unless = if a.0 <= b.0 { [a, b] } else { [b, a] };
        if cond.unless == [NEVER, NEVER] {
            plain.union_with(&cond.sinks);
            return;
        }
        let len = usize::from(self.len);
        if let Some(item) = self
            .items
            .get_mut(..len)
            .and_then(|items| items.iter_mut().find(|item| item.unless == cond.unless))
        {
            item.sinks.union_with(&cond.sinks);
            return;
        }
        match self.items.get_mut(len) {
            Some(slot) => {
                *slot = cond;
                self.len += 1;
            }
            None => plain.union_with(&cond.sinks),
        }
    }

    /// Drops from each cond the slots `plain` holds, and the conds left with none.
    fn prune(&mut self, plain: Slots) {
        let mut kept = Self::EMPTY;
        let mut unused = plain;
        for &item in self.items() {
            kept.add(item, &mut unused);
        }
        *self = kept;
    }

    /// The slots of the conds whose alternatives `concrete` meets none of.
    fn unmet(&self, concrete: Slots) -> Slots {
        let mut sinks = Slots::EMPTY;
        for item in self.items().iter().filter(|item| !item.met(concrete)) {
            sinks.union_with(&item.sinks);
        }
        sinks
    }
}

/// What a word is, as far as telling two sides' words apart goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Origin {
    /// The word an entry slot held, moved.
    Slot(u32),
    /// A constant the code pushed, by its id in the summary's `constants`: equal constants
    /// have one id, so comparing ids compares values.
    Const(u32),
    /// Different words from the sides of a branch, each pushed or moved there unchanged,
    /// which may still be equal: the engine sees them at the join and refuses the merge
    /// where they differ and reach a sink.
    Values,
    /// Anything else: computed or read from outside the stack.
    Computed,
}

/// A word as the block summary follows it: the entry slots it comes from, whether it is a
/// constant, whether it is pure (built from entry slots and constants alone, so a constant
/// wherever they all are), and what it is.
#[derive(Clone, Copy, Debug)]
struct Val {
    from: Slots,
    constant: bool,
    pure: bool,
    origin: Origin,
}

impl Val {
    /// A word the block reads from somewhere other than the stack.
    const FRESH: Self = Self {
        from: Slots::EMPTY,
        constant: false,
        pure: false,
        origin: Origin::Computed,
    };
}

/// Which operands of an instruction reach a sink, besides its [`concrete_operands`].
#[derive(Clone, Copy)]
enum Sink {
    No,
    /// Each that isn't a constant, unless the operands of one of two sets, as bits of their
    /// positions (0 for no set), all hold constants where the path gets there.
    Unless(u8, u8),
}

/// What an instruction leaves on the stack.
#[derive(Clone, Copy)]
enum Out {
    /// A word computed from its operands, which reach a sink as `sink` says.
    Computed { sink: Sink },
    /// A word read from outside the stack.
    Fresh,
    /// A constant, and its id where the instruction holds its value.
    Constant(Option<u32>),
    /// Its operands, moved: `DUP` and `SWAP`, done in place.
    Moved,
}

/// The first constant id of a value too large to be its own id.
const LARGE: u32 = 1 << 31;

/// One block run over a stack it knows nothing about.
#[derive(Clone, Debug)]
struct Run {
    /// The words the block has pushed or brought up, bottom first.
    stack: Vec<Val>,
    /// How many entry slots the block has taken off: entry slot `k` below them is still on
    /// the stack, under `stack`.
    taken: usize,
    sinks: Slots,
    /// The entry slots that reach a sink unless others hold constants.
    conds: Conds,
    args: Vec<Val>,
    /// Each large constant pushed, by value, as its id.
    constants: FxHashMap<U256, u32>,
}

impl Run {
    /// Makes `stack` hold at least `depth + 1` words, bringing up entry slots from below.
    fn reach(&mut self, depth: usize) {
        while self.stack.len() <= depth {
            self.stack.insert(
                0,
                Val {
                    from: Slots::one(self.taken),
                    constant: false,
                    pure: true,
                    origin: Origin::Slot(index(self.taken)),
                },
            );
            self.taken += 1;
        }
    }

    /// The id of constant `value`: a small value is its own id, so only large ones are
    /// looked up.
    fn constant_id(&mut self, value: &U256) -> u32 {
        if let Ok(small) = u32::try_from(*value)
            && small < LARGE
        {
            return small;
        }
        let next = LARGE | index(self.constants.len());
        *self.constants.entry(*value).or_insert(next)
    }

    fn pop(&mut self) -> Val {
        self.reach(0);
        self.stack.pop().unwrap_or(Val::FRESH)
    }

    fn sink(&mut self, val: Val) {
        if !val.constant {
            self.sinks.union_with(&val.from);
        }
    }

    /// Runs `op`: pops its operands and pushes what it computes from them, reads from
    /// elsewhere, or moves.
    fn step(&mut self, op: &Opcode) {
        // Moves, done in place: popping and pushing back would move every word they reach.
        if let Opcode::Dup(depth) = op {
            let depth = depth.get();
            self.reach(depth - 1);
            if let Some(&copy) = self
                .stack
                .len()
                .checked_sub(depth)
                .and_then(|at| self.stack.get(at))
            {
                self.stack.push(copy);
            }
            return;
        }
        if let Opcode::Swap(depth) = op {
            let depth = depth.get();
            self.reach(depth);
            let top = self.stack.len() - 1;
            self.stack.swap(top, top - depth);
            return;
        }
        let (ins, outs) = op.stack_io();
        let mut args = std::mem::take(&mut self.args);
        args.clear();
        for _ in 0..ins {
            args.push(self.pop());
        }
        let concrete = concrete_operands(op);
        for (i, &arg) in args.iter().enumerate() {
            if concrete & (1 << i) != 0 {
                self.sink(arg);
            }
        }
        let out = match op {
            Opcode::Add
            | Opcode::Sub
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
            | Opcode::Clz => Out::Computed { sink: Sink::No },
            Opcode::Mul => Out::Computed {
                sink: Sink::Unless(0b01, 0b10),
            },
            Opcode::Div | Opcode::SDiv | Opcode::Mod | Opcode::SMod => Out::Computed {
                sink: Sink::Unless(0b10, 0),
            },
            Opcode::AddMod => Out::Computed {
                sink: Sink::Unless(0b100, 0),
            },
            Opcode::MulMod => Out::Computed {
                sink: Sink::Unless(0b101, 0b110),
            },
            Opcode::Exp => Out::Computed {
                sink: Sink::Unless(0b11, 0),
            },
            Opcode::SignExtend | Opcode::Byte | Opcode::Shl | Opcode::Shr | Opcode::Sar => {
                Out::Computed {
                    sink: Sink::Unless(0b01, 0),
                }
            }
            Opcode::Keccak256
            | Opcode::Balance
            | Opcode::CallDataLoad
            | Opcode::CallDataCopy
            | Opcode::CodeCopy
            | Opcode::ExtCodeSize
            | Opcode::ExtCodeCopy
            | Opcode::ReturnDataCopy
            | Opcode::ExtCodeHash
            | Opcode::BlockHash
            | Opcode::BlobHash
            | Opcode::MLoad
            | Opcode::SLoad
            | Opcode::TLoad
            | Opcode::MCopy
            | Opcode::Log { topics: _ }
            | Opcode::Create
            | Opcode::Create2
            | Opcode::Call
            | Opcode::CallCode
            | Opcode::DelegateCall
            | Opcode::StaticCall
            | Opcode::Return
            | Opcode::Revert
            | Opcode::SelfDestruct
            | Opcode::Jump
            | Opcode::MStore
            | Opcode::MStore8
            | Opcode::SStore
            | Opcode::TStore
            | Opcode::JumpI
            | Opcode::Address
            | Opcode::Origin
            | Opcode::Caller
            | Opcode::CallValue
            | Opcode::CallDataSize
            | Opcode::CodeSize
            | Opcode::GasPrice
            | Opcode::ReturnDataSize
            | Opcode::Coinbase
            | Opcode::Timestamp
            | Opcode::Number
            | Opcode::PrevRandao
            | Opcode::GasLimit
            | Opcode::ChainId
            | Opcode::SelfBalance
            | Opcode::BaseFee
            | Opcode::BlobBaseFee
            | Opcode::MSize
            | Opcode::Gas
            | Opcode::Pop
            | Opcode::Stop
            | Opcode::JumpDest
            | Opcode::Invalid
            | Opcode::Unknown(_) => Out::Fresh,
            Opcode::Push { size: _, value } => Out::Constant(Some(self.constant_id(value))),
            Opcode::Pc => Out::Constant(None),
            // Moved in place above.
            Opcode::Dup(_) | Opcode::Swap(_) => Out::Moved,
        };
        let (sink, out) = match out {
            Out::Computed { sink } => {
                let mut from = Slots::EMPTY;
                for arg in &args {
                    from.union_with(&arg.from);
                }
                let constant = args.iter().all(|arg| arg.constant);
                let pure = args.iter().all(|arg| arg.pure);
                let origin = Origin::Computed;
                (
                    sink,
                    Val {
                        from,
                        constant,
                        pure,
                        origin,
                    },
                )
            }
            Out::Fresh => (Sink::No, Val::FRESH),
            Out::Constant(value) => (
                Sink::No,
                Val {
                    from: Slots::EMPTY,
                    constant: true,
                    pure: true,
                    origin: value.map_or(Origin::Computed, Origin::Const),
                },
            ),
            Out::Moved => {
                self.args = args;
                return;
            }
        };
        match sink {
            Sink::No => {}
            Sink::Unless(first, second) => {
                if let Some(cond) = conditional(&args, first, second) {
                    self.conds.add(cond, &mut self.sinks);
                }
            }
        }
        for _ in 0..outs {
            self.stack.push(out);
        }
        self.args = args;
    }
}

/// The operands of `op` the engine needs as values, as bits of their positions from the top
/// of the stack: every operand of an instruction that reads or writes outside the stack, as
/// a location, a size, an account or a target, and a store's location and a branch's
/// target. What a store stores is data (see the module docs), and a branch on a merged
/// condition is what merging is for.
fn concrete_operands(op: &Opcode) -> u8 {
    match op {
        Opcode::Keccak256
        | Opcode::Balance
        | Opcode::CallDataLoad
        | Opcode::CallDataCopy
        | Opcode::CodeCopy
        | Opcode::ExtCodeSize
        | Opcode::ExtCodeCopy
        | Opcode::ReturnDataCopy
        | Opcode::ExtCodeHash
        | Opcode::BlockHash
        | Opcode::BlobHash
        | Opcode::MLoad
        | Opcode::SLoad
        | Opcode::TLoad
        | Opcode::MCopy
        | Opcode::Log { topics: _ }
        | Opcode::Create
        | Opcode::Create2
        | Opcode::Call
        | Opcode::CallCode
        | Opcode::DelegateCall
        | Opcode::StaticCall
        | Opcode::Return
        | Opcode::Revert
        | Opcode::SelfDestruct
        | Opcode::Jump => {
            let (ins, _) = op.stack_io();
            u8::try_from((1u16 << ins) - 1).unwrap_or(u8::MAX)
        }
        Opcode::MStore | Opcode::MStore8 | Opcode::SStore | Opcode::TStore | Opcode::JumpI => 1,
        Opcode::Add
        | Opcode::Sub
        | Opcode::Mul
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
        | Opcode::Address
        | Opcode::Origin
        | Opcode::Caller
        | Opcode::CallValue
        | Opcode::CallDataSize
        | Opcode::CodeSize
        | Opcode::GasPrice
        | Opcode::ReturnDataSize
        | Opcode::Coinbase
        | Opcode::Timestamp
        | Opcode::Number
        | Opcode::PrevRandao
        | Opcode::GasLimit
        | Opcode::ChainId
        | Opcode::SelfBalance
        | Opcode::BaseFee
        | Opcode::BlobBaseFee
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::Pop
        | Opcode::Stop
        | Opcode::JumpDest
        | Opcode::Invalid
        | Opcode::Unknown(_)
        | Opcode::Push { size: _, value: _ }
        | Opcode::Pc
        | Opcode::Dup(_)
        | Opcode::Swap(_) => 0,
    }
}

/// The cond of an instruction whose operands `args` reach a sink unless the operands of
/// set `first` or `second` (bits of their positions, 0 for none) all hold constants, or
/// `None` if one set always does or no operand reaches it.
fn conditional(args: &[Val], first: u8, second: u8) -> Option<Cond> {
    let mut unless = [NEVER; 2];
    for (alt, set) in unless.iter_mut().zip([first, second]) {
        if set == 0 {
            continue;
        }
        let mut slots = Slots::EMPTY;
        let mut pure = true;
        for (i, arg) in args.iter().enumerate() {
            if set & (1 << i) != 0 {
                pure &= arg.pure;
                slots.union_with(&arg.from);
            }
        }
        if !pure {
            continue;
        }
        // Built from constants alone: the operands are constants on every path.
        if slots == Slots::EMPTY {
            return None;
        }
        *alt = slots;
    }
    let mut sinks = Slots::EMPTY;
    for arg in args.iter().filter(|arg| !arg.constant) {
        sinks.union_with(&arg.from);
    }
    (sinks != Slots::EMPTY).then_some(Cond { sinks, unless })
}

/// Where forks' sides meet and what their words reach, for one code: see the module docs.
#[derive(Clone, Debug)]
pub(crate) struct Flow {
    blocks: Blocks,
    state: RefCell<State>,
}

/// What the flow has worked out so far, grown as forks ask.
#[derive(Clone, Debug)]
struct State {
    /// The code's selector-indexed jump tables, found when the first node is expanded.
    tables: Option<Vec<JumpTable>>,
    graph: Grown,
    /// Block `b` takes `taken[b]` entry slots off and leaves `left[left_range[b].0..
    /// left_range[b].1]` on top, bottom first, as the entry slots each comes from;
    /// [`NOT_SUMMARIZED`] until a node of the block is solved or asked about.
    left_range: Vec<(u32, u32)>,
    taken: Vec<u32>,
    left: Vec<Slots>,
    /// What each word in `left` is.
    left_origin: Vec<Origin>,
    /// Which words in `left` are pure, as a bitset.
    left_pure: Vec<u64>,
    /// The blocks whose instructions are all [`stack_only`], as a bitset.
    plain: Vec<u64>,
    /// The entry slots that reach a sink inside each block.
    block_sinks: Vec<Slots>,
    /// Each block's conds, as an index into `conds`, or [`NONE`].
    block_conds: Vec<u32>,
    run: Run,
    /// Per node, as bitsets: solved (its `sinks` and `alive` are final), and alive (some
    /// path from it ends other than in a revert).
    solved: Vec<u64>,
    alive: Vec<u64>,
    /// The entry slots of each solved node that reach a sink.
    sinks: Vec<Slots>,
    /// Each node's conds, as an index into `conds`, or [`NONE`].
    node_conds: Vec<u32>,
    /// The conds of the blocks and nodes that have any.
    conds: Vec<Conds>,
    /// Each node's answer as a branch: [`UNASKED`], [`NONE`], or its join's index in
    /// `found`.
    joins: Vec<u32>,
    /// Each join found: its first instruction, the slots that reach a sink from it and its
    /// conds, and whether a word the sides compute reaches a sink from it, which only a
    /// branch testing one bit may merge (see [`Flow::join`]); its place's stack as list
    /// `id` of `found_stacks`.
    found: Vec<(usize, Slots, Conds, bool)>,
    found_stacks: Lists,
    /// Scratch: a node's index among those being solved or searched, valid where `stamp`
    /// holds the current `epoch`.
    at: Vec<u32>,
    stamp: Vec<u32>,
    epoch: u32,
}

/// A block not summarized yet.
const NOT_SUMMARIZED: (u32, u32) = (u32::MAX, u32::MAX);
/// A node no fork has asked about.
const UNASKED: u32 = u32::MAX - 1;
/// The most nodes a fork's closure may have: past it, the fork has no join.
const CLOSURE_NODES: usize = 1 << 16;
/// The most places the search for a join holds, the ones it stops at included: a set of
/// them is one `u128`.
const SEARCH: usize = u128::BITS as usize;

/// Where the two sides of a fork meet again: see [`Flow::join`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Join {
    /// The join's first instruction.
    pub(crate) index: usize,
    id: u32,
}

/// The stack between a branch and its join, against the stack the branch leaves: slot `i`
/// is `top[i]`, or for `i` past `top`, the branch's slot `i - top.len() + base`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Shape {
    top: Vec<Origin>,
    base: u32,
}

impl Shape {
    fn slot(&self, i: usize) -> Origin {
        self.top
            .get(i)
            .copied()
            .unwrap_or_else(|| Origin::Slot(index(i - self.top.len() + self.base as usize)))
    }

    /// How many words more than the branch left this stack holds.
    fn height(&self) -> i64 {
        i64::from(index(self.top.len())) - i64::from(self.base)
    }

    /// The stack on a node where either `self` or `other` came in, `None` if their heights
    /// differ.
    fn join(&self, other: &Self) -> Option<Self> {
        if self.height() != other.height() {
            return None;
        }
        let base = self.base.max(other.base);
        let len = self.top.len() + (base - self.base) as usize;
        let top = (0..len)
            .map(|i| match (self.slot(i), other.slot(i)) {
                (a, b) if a == b => a,
                (
                    Origin::Slot(_) | Origin::Const(_) | Origin::Values,
                    Origin::Slot(_) | Origin::Const(_) | Origin::Values,
                ) => Origin::Values,
                _ => Origin::Computed,
            })
            .collect();
        Some(Self { top, base })
    }
}

/// A place of the search for a join (see [`State::find_join`]): its block, whether the
/// search goes on past it, and its nodes.
struct Place {
    block: u32,
    plain: bool,
    nodes: Vec<u32>,
}

/// Where an edge between places of the search goes: a place, or out of what the search
/// follows (an end other than a revert).
const OUT: u32 = u32::MAX;

fn index(i: usize) -> u32 {
    // Blocks and nodes are far fewer than 2^32 (see `graph`).
    u32::try_from(i).unwrap_or(u32::MAX)
}

fn bit(set: &[u64], i: u32) -> bool {
    set.get(i as usize / 64)
        .is_some_and(|word| word & (1 << (i % 64)) != 0)
}

fn set_bit(set: &mut Vec<u64>, i: u32) {
    let word = i as usize / 64;
    if set.len() <= word {
        set.resize(word + 1, 0);
    }
    if let Some(w) = set.get_mut(word) {
        *w |= 1 << (i % 64);
    }
}

impl Flow {
    pub(crate) fn new(program: &Program) -> Self {
        let blocks = Blocks::new(program);
        let len = blocks.len();
        Self {
            state: RefCell::new(State {
                tables: None,
                graph: Grown::new(len),
                left_range: vec![NOT_SUMMARIZED; len],
                taken: vec![0; len],
                left: Vec::new(),
                left_origin: Vec::new(),
                left_pure: Vec::new(),
                plain: vec![0; len.div_ceil(64)],
                block_sinks: vec![Slots::EMPTY; len],
                block_conds: vec![NONE; len],
                run: Run {
                    stack: Vec::new(),
                    taken: 0,
                    sinks: Slots::EMPTY,
                    conds: Conds::EMPTY,
                    args: Vec::new(),
                    constants: FxHashMap::default(),
                },
                solved: Vec::new(),
                alive: Vec::new(),
                sinks: Vec::new(),
                node_conds: Vec::new(),
                conds: Vec::new(),
                joins: Vec::new(),
                found: Vec::new(),
                found_stacks: Lists::default(),
                at: Vec::new(),
                stamp: Vec::new(),
                epoch: 0,
            }),
            blocks,
        }
    }

    /// Where the sides of the fork at instruction `at`, a `JUMPI` that has popped its
    /// operands off `stack`, meet again, if they may merge there. The fork is the node of
    /// its block entered with what `stack` holds, rebuilt through the block's summary; its
    /// join is its immediate post-dominator among the places its sides reach through
    /// [`stack_only`] blocks, the code that only reverts dropped. `None` if there is none,
    /// or if the sides may not merge there (see [`State::mergeable`]). A word the sides
    /// compute that reaches a sink refuses the join unless the fork tests one bit
    /// (`bit_test`): the engine looks at those words at the join, and admits the two sides
    /// of an exponent step there (see `exponent_step`).
    pub(crate) fn join(
        &self,
        program: &Program,
        at: usize,
        stack: &[Word],
        bit_test: bool,
    ) -> Option<Join> {
        let b = self.blocks.block_of(at)?;
        let mut state = self.state.borrow_mut();
        let n = state.entry_node(program, &self.blocks, b, stack)?;
        let id = match state.joins.get(n as usize).copied().unwrap_or(UNASKED) {
            UNASKED => {
                let id = state.find_join(program, &self.blocks, n).unwrap_or(NONE);
                if state.joins.len() <= n as usize {
                    state.joins.resize(n as usize + 1, UNASKED);
                }
                if let Some(slot) = state.joins.get_mut(n as usize) {
                    *slot = id;
                }
                id
            }
            id => id,
        };
        let &(index, _, _, computed_sink) = state.found.get(id as usize)?;
        (bit_test || !computed_sink).then_some(Join { index, id })
    }

    /// Whether a side at instruction `at` with `stack` has reached `join`.
    pub(crate) fn reached(&self, program: &Program, join: Join, at: usize, stack: &[Word]) -> bool {
        at == join.index
            && holds(
                program,
                &self.blocks,
                self.state.borrow().found_stacks.get(join.id),
                stack,
                0,
            )
    }

    /// The slots that may reach a sink from `join`, counted from the top, when the sides
    /// leave `stack` and `other` there: a slot where both hold the same constant meets the
    /// conds that ask for one.
    pub(crate) fn sinks(&self, join: Join, stack: &[Word], other: &[Word]) -> Sinks {
        let mut concrete = Slots::EMPTY;
        for (slot, (word, other)) in stack.iter().rev().zip(other.iter().rev()).enumerate() {
            if word == other && word.concrete().is_some() {
                concrete.insert(slot);
            }
        }
        self.state.borrow().found.get(join.id as usize).map_or(
            Sinks {
                any: Slots::ALL,
                uncovered: Slots::ALL,
            },
            |&(_, any, conds, _)| Sinks {
                any,
                uncovered: conds.unmet(concrete),
            },
        )
    }
}

/// The slots of a join's stack that reach a sink, as [`Flow::sinks`] finds them for the
/// words the sides left.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sinks {
    /// Those that reach a sink whatever the other slots hold.
    pub(crate) any: Slots,
    /// Those that reach an operation the engine takes symbolically, whose other operands
    /// aren't all constant on the stack the sides left: a merged word there would make
    /// the operation nonlinear.
    pub(crate) uncovered: Slots,
}

impl Sinks {
    /// Whether a word that differs between the sides at slot `slot` refuses the merge.
    pub(crate) fn refuse(&self, slot: usize) -> bool {
        self.uncovered.contains(slot) || self.any.contains(slot)
    }
}

/// The edges out of place `p`, from `edges` sorted.
fn out_of(edges: &[(u32, u32)], p: u32) -> &[(u32, u32)] {
    let start = edges.partition_point(|&(from, _)| from < p);
    let end = edges.partition_point(|&(from, _)| from <= p);
    edges.get(start..end).unwrap_or(&[])
}

/// Whether `stack` holds the return addresses of the abstract stack `slots`, its entry slot
/// `d` (counted from the top) being `stack`'s slot `d + shift`. Slots the shift puts above
/// the top are words the block took off, and match anything.
fn holds(program: &Program, blocks: &Blocks, slots: &[u32], stack: &[Word], shift: isize) -> bool {
    slots.iter().rev().enumerate().all(|(d, &slot)| {
        if !is_dest(slot) {
            return true;
        }
        let Some(at) = d.checked_add_signed(shift) else {
            return true;
        };
        let Some(word) = stack.len().checked_sub(1 + at).and_then(|i| stack.get(i)) else {
            return false;
        };
        let pc = program
            .instrs()
            .get(blocks.instrs(slot).start)
            .map(|instr| instr.pc.get());
        pc.is_some_and(|pc| word.concrete() == Some(U256::from(pc)))
    })
}

impl State {
    /// Summarizes block `b`, if it isn't yet.
    fn summarize(&mut self, program: &Program, blocks: &Blocks, b: u32) {
        if self.left_range.get(b as usize) != Some(&NOT_SUMMARIZED) {
            return;
        }
        let run = &mut self.run;
        run.stack.clear();
        run.taken = 0;
        run.sinks = Slots::EMPTY;
        run.conds = Conds::EMPTY;
        let instrs = program.instrs().get(blocks.instrs(b)).unwrap_or_default();
        for instr in instrs {
            run.step(&instr.op);
        }
        if instrs.iter().all(|instr| stack_only(&instr.op)) {
            set_bit(&mut self.plain, b);
        }
        let start = index(self.left.len());
        for (at, val) in run.stack.iter().enumerate() {
            if val.pure {
                set_bit(&mut self.left_pure, start + index(at));
            }
        }
        self.left.extend(run.stack.iter().map(|val| val.from));
        self.left_origin
            .extend(run.stack.iter().map(|val| val.origin));
        let b = b as usize;
        if let (Some(range), Some(taken), Some(sinks)) = (
            self.left_range.get_mut(b),
            self.taken.get_mut(b),
            self.block_sinks.get_mut(b),
        ) {
            *range = (start, index(self.left.len()));
            *taken = index(run.taken);
            *sinks = run.sinks;
        }
        if run.conds.len > 0
            && let Some(slot) = self.block_conds.get_mut(b)
        {
            *slot = index(self.conds.len());
            self.conds.push(run.conds);
        }
    }

    /// Block `b`'s words left on top, bottom first, and how many entry slots it takes.
    fn left_of(&self, b: u32) -> (&[Slots], &[Origin], usize) {
        let (start, end) = match self.left_range.get(b as usize) {
            Some(&range) if range != NOT_SUMMARIZED => (range.0 as usize, range.1 as usize),
            Some(_) | None => (0, 0),
        };
        (
            self.left.get(start..end).unwrap_or_default(),
            self.left_origin.get(start..end).unwrap_or_default(),
            self.taken.get(b as usize).map_or(0, |&t| t as usize),
        )
    }

    /// The node of block `b` entered with what `stack`, left after the block ran (and its
    /// `JUMPI` popped), holds: an entry slot below what the block takes is where the block
    /// left it, one it takes is read back where the block left a copy, and the rest is
    /// unknown. `None` past [`MAX_DEPTH`](crate::graph::MAX_DEPTH).
    fn entry_node(
        &mut self,
        program: &Program,
        blocks: &Blocks,
        b: u32,
        stack: &[Word],
    ) -> Option<u32> {
        self.summarize(program, blocks, b);
        let (_, origins, taken) = self.left_of(b);
        let left = origins.len();
        let below = stack.len().checked_sub(left)?;
        // Entry slot `k` from the top, as a slot of `stack` from the top.
        let source = |k: usize| {
            if k >= taken {
                return Some(k - taken + left);
            }
            let i = origins
                .iter()
                .rposition(|&origin| origin == Origin::Slot(index(k)))?;
            Some(left - 1 - i)
        };
        let entry: Vec<u32> = (0..below + taken)
            .rev()
            .map(|k| {
                let word = source(k)
                    .and_then(|d| stack.len().checked_sub(1 + d))
                    .and_then(|i| stack.get(i))
                    .and_then(|word| word.concrete());
                live_slot(program, blocks, word)
            })
            .collect();
        match self.graph.node(b, &entry) {
            Succ::Node(n) => Some(n),
            Succ::Leaf(_) => None,
        }
    }

    /// Expands node `n` and summarizes its block.
    fn expand(&mut self, program: &Program, blocks: &Blocks, n: u32) {
        let tables = self
            .tables
            .get_or_insert_with(|| dispatch(program, blocks).tables);
        self.graph.expand(n, program, blocks, tables);
        if let Some(b) = self.graph.block(n) {
            self.summarize(program, blocks, b);
        }
    }

    /// Starts a new use of the `at` scratch.
    fn next_epoch(&mut self) -> u32 {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamp.fill(0);
            self.epoch = 1;
        }
        let len = self.graph.len();
        self.stamp.resize(len, 0);
        self.at.resize(len, 0);
        self.epoch
    }

    /// Solves every node `n` reaches: its `sinks`, the backward fixpoint of the module
    /// docs, and whether it is `alive`. Both follow only from the nodes a node reaches, so
    /// a solved node stays solved as the graph grows. False, with nothing solved, if more
    /// than [`CLOSURE_NODES`] are unsolved.
    fn solve(&mut self, program: &Program, blocks: &Blocks, n: u32) -> bool {
        if bit(&self.solved, n) {
            return true;
        }
        // The unsolved nodes `n` reaches, in the order a depth-first search finishes them:
        // mostly each after the nodes it goes to.
        let mut order: Vec<u32> = Vec::new();
        let mut path: Vec<(u32, usize)> = vec![(n, 0)];
        let epoch = self.next_epoch();
        self.mark(n, epoch);
        self.expand(program, blocks, n);
        while let Some(&mut (m, ref mut next)) = path.last_mut() {
            let Some(&succ) = self.graph.successors(m).get(*next) else {
                order.push(m);
                path.pop();
                continue;
            };
            *next += 1;
            let Succ::Node(s) = succ else {
                continue;
            };
            if bit(&self.solved, s) || self.marked(s, epoch) {
                continue;
            }
            if order.len() + path.len() >= CLOSURE_NODES {
                return false;
            }
            self.expand(program, blocks, s);
            self.grow_scratch();
            self.mark(s, epoch);
            path.push((s, 0));
        }
        let len = self.graph.len();
        if self.sinks.len() < len {
            self.sinks.resize(len, Slots::EMPTY);
            self.node_conds.resize(len, NONE);
        }
        // Alive: some edge to an end other than a revert, or to an alive node.
        let mut changed = true;
        while changed {
            changed = false;
            for &m in &order {
                if bit(&self.alive, m) {
                    continue;
                }
                let alive = self.graph.successors(m).iter().any(|&succ| match succ {
                    Succ::Node(s) => bit(&self.alive, s),
                    Succ::Leaf(Leaf::Exit | Leaf::Unresolved | Leaf::Collapsed) => true,
                    Succ::Leaf(Leaf::Guard | Leaf::Infeasible) => false,
                });
                if alive {
                    set_bit(&mut self.alive, m);
                    changed = true;
                }
            }
        }
        // Sinks: each node's own and, traced back through its block, its successors'; the
        // same for conds, whose alternatives are traced back too. Past `PASSES`, conds turn
        // into plain sinks, which only grow, so the fixpoint ends.
        const PASSES: usize = 64;
        let mut changed = true;
        let mut passes = 0;
        while changed {
            changed = false;
            passes += 1;
            for &m in &order {
                let Some(b) = self.graph.block(m) else {
                    continue;
                };
                let mut sinks = self
                    .block_sinks
                    .get(b as usize)
                    .copied()
                    .unwrap_or(Slots::ALL);
                let mut conds = self.conds_of(self.block_conds.get(b as usize).copied());
                for &succ in self.graph.successors(m) {
                    let (after, after_conds) = match succ {
                        Succ::Node(s) => (
                            self.sinks.get(s as usize).copied().unwrap_or(Slots::ALL),
                            self.conds_of(self.node_conds.get(s as usize).copied()),
                        ),
                        Succ::Leaf(Leaf::Unresolved | Leaf::Collapsed) => {
                            (Slots::ALL, Conds::EMPTY)
                        }
                        Succ::Leaf(Leaf::Exit | Leaf::Guard | Leaf::Infeasible) => continue,
                    };
                    sinks.union_with(&self.before(b, &after));
                    for item in after_conds.items() {
                        let cond = Cond {
                            sinks: self.before(b, &item.sinks),
                            unless: item.unless.map(|alt| self.before_pure(b, &alt)),
                        };
                        conds.add(cond, &mut sinks);
                    }
                }
                if passes > PASSES {
                    for item in conds.items() {
                        sinks.union_with(&item.sinks);
                    }
                    conds = Conds::EMPTY;
                }
                conds.prune(sinks);
                if let Some(old) = self.sinks.get_mut(m as usize)
                    && *old != sinks
                {
                    *old = sinks;
                    changed = true;
                }
                changed |= self.set_node_conds(m, conds);
            }
        }
        for &m in &order {
            set_bit(&mut self.solved, m);
        }
        true
    }

    fn mark(&mut self, n: u32, epoch: u32) {
        if let Some(stamp) = self.stamp.get_mut(n as usize) {
            *stamp = epoch;
        }
    }

    fn marked(&self, n: u32, epoch: u32) -> bool {
        self.stamp.get(n as usize) == Some(&epoch)
    }

    /// Grows the scratch to the nodes made since the epoch began.
    fn grow_scratch(&mut self) {
        let len = self.graph.len();
        if self.stamp.len() < len {
            self.stamp.resize(len, 0);
            self.at.resize(len, 0);
        }
    }

    /// The conds at `at`, an index into `conds` or [`NONE`].
    fn conds_of(&self, at: Option<u32>) -> Conds {
        at.and_then(|at| self.conds.get(at as usize))
            .copied()
            .unwrap_or(Conds::EMPTY)
    }

    /// Sets node `m`'s conds to `conds`, and whether they changed.
    fn set_node_conds(&mut self, m: u32, conds: Conds) -> bool {
        let Some(&at) = self.node_conds.get(m as usize) else {
            return false;
        };
        if at == NONE {
            if conds.len == 0 {
                return false;
            }
            if let Some(slot) = self.node_conds.get_mut(m as usize) {
                *slot = index(self.conds.len());
            }
            self.conds.push(conds);
            return true;
        }
        match self.conds.get_mut(at as usize) {
            Some(old) if *old != conds => {
                *old = conds;
                true
            }
            Some(_) | None => false,
        }
    }

    /// [`Self::before`] for an alternative of a cond: [`NEVER`] if one of the words block
    /// `b` leaves in `after` is not pure.
    fn before_pure(&self, b: u32, after: &Slots) -> Slots {
        if *after == NEVER {
            return NEVER;
        }
        let start = match self.left_range.get(b as usize) {
            Some(&range) if range != NOT_SUMMARIZED => range.0,
            Some(_) | None => return NEVER,
        };
        let (left, _, _) = self.left_of(b);
        let own = Slots(after.0 & Slots::below(left.len()).0);
        for slot in own.iter() {
            let Some(at) = left.len().checked_sub(1 + slot) else {
                continue;
            };
            if !bit(&self.left_pure, start + index(at)) {
                return NEVER;
            }
        }
        self.before(b, after)
    }

    /// The entry slots of block `b` that its exit slots `after` come from.
    fn before(&self, b: u32, after: &Slots) -> Slots {
        let (left, _, taken) = self.left_of(b);
        // Exit slot `slot` past the words the block leaves is entry slot
        // `slot - left.len() + taken`: one shift for them all.
        let moved = after.0.checked_shr(index(left.len())).unwrap_or(0);
        let mut before = Slots(moved.checked_shl(index(taken)).unwrap_or(0));
        let own = Slots(after.0 & Slots::below(left.len()).0);
        for slot in own.iter() {
            if let Some(from) = left.len().checked_sub(1 + slot).and_then(|at| left.get(at)) {
                before.union_with(from);
            }
        }
        // The untracked exit slots, all in `after`: the words the block leaves there, and
        // the entry slots a block that pushes more than it takes moves down there.
        for from in left.iter().rev().skip(TRACKED) {
            before.union_with(from);
        }
        before.0 |= !Slots::below((TRACKED + taken).saturating_sub(left.len())).0;
        before
    }

    /// The stack after block `b` runs on `shape`.
    fn after(&self, b: u32, shape: &Shape) -> Shape {
        let (_, origins, taken) = self.left_of(b);
        let mut top: Vec<Origin> = origins
            .iter()
            .rev()
            .map(|&origin| match origin {
                Origin::Slot(k) => shape.slot(k as usize),
                Origin::Const(_) | Origin::Values | Origin::Computed => origin,
            })
            .collect();
        top.extend(shape.top.iter().skip(taken));
        let base = shape.base + index(taken.saturating_sub(shape.top.len()));
        Shape { top, base }
    }

    fn is_plain(&self, b: u32) -> bool {
        bit(&self.plain, b)
    }

    /// The join of branch node `n`, as its index in `found`: see [`Flow::join`].
    ///
    /// The search follows `n`'s sides through the places of [`stack_only`] blocks, at most
    /// [`SEARCH`] places, and stops at places of other blocks, at ends other than a revert
    /// and back at the branch, where a loop around it brings the search; nodes from which
    /// every path reverts are dropped, as Solidity guards nearly every operation with a
    /// check that reverts and a path that reverts never reaches a join. A place is a block
    /// and a stack without what it knows of words being zero, so sides that enter a block
    /// from different sides of a branch meet there. The join is the nearest place every
    /// side passes before the search stops, the immediate post-dominator: past a stop, the
    /// sides would run a block that isn't [`stack_only`] before meeting, and couldn't merge.
    fn find_join(&mut self, program: &Program, blocks: &Blocks, n: u32) -> Option<u32> {
        if !self.solve(program, blocks, n) {
            return None;
        }
        let branch_block = self.graph.block(n)?;
        if !matches!(
            blocks.end(branch_block),
            Some(End::Branch { taken: _, fall: _ })
        ) {
            return None;
        }
        let mut branch_place = Vec::new();
        self.graph.place(n, &mut branch_place);
        // Places, each's stack as list `p` of `stacks`, and the edges between them.
        let mut places: Vec<Place> = Vec::new();
        let mut stacks = Lists::default();
        let mut edges: Vec<(u32, u32)> = Vec::new();
        let mut work: Vec<u32> = Vec::new();
        let mut key = Vec::new();
        let epoch = self.next_epoch();
        // The place of node `m`, made if new; `OUT` back at the branch, `None` past
        // [`SEARCH`].
        let mut place_of =
            |state: &mut Self, places: &mut Vec<Place>, work: &mut Vec<u32>, m: u32| {
                if state.marked(m, epoch) {
                    return state.at.get(m as usize).copied();
                }
                let b = state.graph.block(m)?;
                key.clear();
                state.graph.place(m, &mut key);
                if b == branch_block && key == branch_place {
                    return Some(OUT);
                }
                let found = (0..index(places.len())).find(|&p| {
                    places.get(p as usize).is_some_and(|place| place.block == b)
                        && stacks.get(p) == key.as_slice()
                });
                let p = if let Some(p) = found {
                    p
                } else {
                    if places.len() >= SEARCH {
                        return None;
                    }
                    stacks.push(&key);
                    places.push(Place {
                        block: b,
                        plain: state.is_plain(b),
                        nodes: Vec::new(),
                    });
                    index(places.len() - 1)
                };
                state.mark(m, epoch);
                if let Some(at) = state.at.get_mut(m as usize) {
                    *at = p;
                }
                if let Some(place) = places.get_mut(p as usize) {
                    place.nodes.push(m);
                }
                work.push(m);
                Some(p)
            };
        // The branch's sides: places, or out.
        let mut sides: Vec<u32> = Vec::new();
        for i in 0..self.graph.successors(n).len() {
            let side = match self.graph.successors(n).get(i).copied() {
                Some(Succ::Node(s)) if bit(&self.alive, s) => {
                    place_of(self, &mut places, &mut work, s)?
                }
                Some(Succ::Leaf(Leaf::Exit | Leaf::Unresolved | Leaf::Collapsed)) => OUT,
                Some(Succ::Node(_) | Succ::Leaf(Leaf::Guard | Leaf::Infeasible)) | None => continue,
            };
            if !sides.contains(&side) {
                sides.push(side);
            }
        }
        if sides.len() != 2 || sides.contains(&OUT) {
            return None;
        }
        while let Some(m) = work.pop() {
            let p = self.at.get(m as usize).copied()?;
            if !places.get(p as usize)?.plain {
                continue;
            }
            for i in 0..self.graph.successors(m).len() {
                let to = match self.graph.successors(m).get(i).copied() {
                    Some(Succ::Node(s)) if bit(&self.alive, s) => {
                        place_of(self, &mut places, &mut work, s)?
                    }
                    Some(Succ::Leaf(Leaf::Exit | Leaf::Unresolved | Leaf::Collapsed)) => OUT,
                    Some(Succ::Node(_) | Succ::Leaf(Leaf::Guard | Leaf::Infeasible)) | None => {
                        continue;
                    }
                };
                edges.push((p, to));
            }
        }
        edges.sort_unstable();
        edges.dedup();
        // Post-dominators among the places, as bitsets, shrunk from all to a fixpoint: a
        // place the search stopped at has only itself. One with an edge out keeps those of
        // its other edges, but a region holding it is no merge (see [`State::mergeable`]).
        let count = places.len();
        let all = u128::MAX.checked_shr(index(SEARCH - count)).unwrap_or(0);
        let mut pdom: Vec<u128> = vec![all; count];
        let mut changed = true;
        while changed {
            changed = false;
            for p in 0..count {
                let mut meet = all;
                let mut any = false;
                for &(_, to) in out_of(&edges, index(p)) {
                    if to != OUT {
                        meet &= pdom.get(to as usize).copied().unwrap_or(0);
                        any = true;
                    }
                }
                let new = (1u128 << p) | if any { meet } else { 0 };
                if let Some(old) = pdom.get_mut(p)
                    && new != *old
                    && new & *old == new
                {
                    *old = new;
                    changed = true;
                }
            }
        }
        let common = sides.iter().fold(all, |set, &side| {
            set & pdom.get(side as usize).copied().unwrap_or(0)
        });
        // The nearest: the one the most others post-dominate.
        let join = (0..count)
            .filter(|&p| common & (1 << p) != 0)
            .max_by_key(|&p| pdom.get(p).map_or(0, |set| set.count_ones()))?;
        let join = index(join);
        let (sinks, conds, computed_sink) = self.mergeable(&places, &edges, &sides, join)?;
        let index_of_join = blocks.instrs(places.get(join as usize)?.block).start;
        let id = index(self.found.len());
        self.found
            .push((index_of_join, sinks, conds, computed_sink));
        self.found_stacks.push(stacks.get(join));
        Some(id)
    }

    /// Whether the sides of a branch, entering places `sides`, may merge at place `join`,
    /// and if so the slots that may reach a sink from it: the places between are at most
    /// [`REGION`], with no loop, and they leave the same number of words. The last part of
    /// the answer is whether a slot a side computes reaches a sink from the join, over its
    /// nodes: only a branch testing one bit merges there, as an exponent step may. The
    /// engine then runs both sides ahead only where a merge can pay. A slot the sides only
    /// moved or pushed is left to it, two different constants included.
    fn mergeable(
        &self,
        places: &[Place],
        edges: &[(u32, u32)],
        sides: &[u32],
        join: u32,
    ) -> Option<(Slots, Conds, bool)> {
        let successors = |p: u32| out_of(edges, p).iter().map(|&(_, to)| to);
        // The places between, each after every place that goes to it.
        let mut order: Vec<u32> = Vec::new();
        let mut open: Vec<u32> = Vec::new();
        for &side in sides {
            if side == join || order.contains(&side) {
                continue;
            }
            let mut stack: Vec<(u32, usize)> = vec![(side, 0)];
            open.push(side);
            while let Some(top) = stack.last_mut() {
                let (m, next) = *top;
                top.1 += 1;
                let Some(s) = successors(m).nth(next) else {
                    stack.pop();
                    open.retain(|&o| o != m);
                    order.push(m);
                    continue;
                };
                if s == join || order.contains(&s) {
                    continue;
                }
                if s == OUT
                    || open.contains(&s)
                    || order.len() + open.len() >= REGION
                    || !places.get(s as usize)?.plain
                {
                    return None;
                }
                open.push(s);
                stack.push((s, 0));
            }
        }
        if order.len() >= REGION {
            return None;
        }
        order.reverse();
        let mut shapes: Vec<Option<Shape>> = vec![None; order.len()];
        let mut at_join: Option<Shape> = None;
        let mut arrive = |shapes: &mut Vec<Option<Shape>>, s: u32, shape: Shape| {
            let slot = if s == join {
                &mut at_join
            } else {
                match order
                    .iter()
                    .position(|&o| o == s)
                    .and_then(|i| shapes.get_mut(i))
                {
                    Some(slot) => slot,
                    None => return false,
                }
            };
            *slot = match slot.take() {
                None => Some(shape),
                Some(old) => match old.join(&shape) {
                    Some(joined) => Some(joined),
                    None => return false,
                },
            };
            true
        };
        let start = Shape {
            top: Vec::new(),
            base: 0,
        };
        for &side in sides {
            if !arrive(&mut shapes, side, start.clone()) {
                return None;
            }
        }
        for (i, &m) in order.iter().enumerate() {
            let shape = shapes.get(i).cloned()??;
            let out = self.after(places.get(m as usize)?.block, &shape);
            for s in successors(m) {
                if !arrive(&mut shapes, s, out.clone()) {
                    return None;
                }
            }
        }
        let shape = at_join?;
        let mut sinks = Slots::EMPTY;
        let mut conds = Conds::EMPTY;
        for &m in &places.get(join as usize)?.nodes {
            sinks.union_with(self.sinks.get(m as usize)?);
            for &item in self
                .conds_of(self.node_conds.get(m as usize).copied())
                .items()
            {
                conds.add(item, &mut sinks);
            }
        }
        conds.prune(sinks);
        // A slot that reaches a sink only unless others hold constants is left to the
        // engine, which sees the sides' words at the join, and so are words each side
        // moved or pushed unchanged, which may be equal there.
        let computed_sink = shape
            .top
            .iter()
            .enumerate()
            .any(|(i, origin)| match origin {
                Origin::Computed => sinks.contains(i),
                Origin::Slot(_) | Origin::Const(_) | Origin::Values => false,
            });
        Some((sinks, conds, computed_sink))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The slots among the top `height` that may reach a sink from instruction `at`, the
    /// first of its block, where no slot is known to hold a constant, with `addresses` as the
    /// words from the top down and zeros below them; `None` past the caps.
    fn sinks(code: &[u8], at: usize, addresses: &[u64], height: usize) -> Option<Vec<usize>> {
        let program = Program::decode(code);
        let mut stack = vec![Word::Concrete(U256::ZERO); height];
        for (depth, &address) in addresses.iter().enumerate() {
            stack[height - 1 - depth] = Word::Concrete(U256::from(address));
        }
        let index = program
            .instrs()
            .iter()
            .position(|instr| instr.pc.get() == at)
            .unwrap();
        let flow = Flow::new(&program);
        let b = flow.blocks.block_of(index)?;
        let mut state = flow.state.borrow_mut();
        let entry: Vec<u32> = stack
            .iter()
            .map(|word| live_slot(&program, &flow.blocks, word.concrete()))
            .collect();
        let Succ::Node(n) = state.graph.node(b, &entry) else {
            return None;
        };
        if !state.solve(&program, &flow.blocks, n) {
            return None;
        }
        let mut sinks = state.sinks[n as usize];
        let conds = state.conds_of(state.node_conds.get(n as usize).copied());
        sinks.union_with(&conds.unmet(Slots::EMPTY));
        Some(sinks.iter().filter(|&slot| slot < height).collect())
    }

    /// The instruction at `pc`.
    fn instr(program: &Program, pc: usize) -> usize {
        program
            .instrs()
            .iter()
            .position(|instr| instr.pc.get() == pc)
            .unwrap()
    }

    fn words(stack: &[u64]) -> Vec<Word> {
        stack
            .iter()
            .map(|&word| Word::Concrete(U256::from(word)))
            .collect()
    }

    /// The `pc` where the sides of the `JUMPI` at `at` meet, with `stack` (bottom first)
    /// left by the branch, if they may merge.
    fn join_pc(code: &[u8], at: usize, stack: &[u64]) -> Option<usize> {
        let program = Program::decode(code);
        let join = Flow::new(&program).join(&program, instr(&program, at), &words(stack), false)?;
        Some(program.instrs()[join.index].pc.get())
    }

    /// `PUSH1 jump JUMPI`, then `fell` and a jump to the join, then `JUMPDEST` and `jumped`
    /// falling into the join, `JUMPDEST` and `after`.
    fn diamond(fell: &[u8], jumped: &[u8], after: &[u8]) -> (Vec<u8>, usize) {
        let jump = u8::try_from(3 + fell.len() + 3).unwrap();
        let join = jump + 1 + u8::try_from(jumped.len()).unwrap();
        let mut code = vec![0x60, jump, 0x57];
        code.extend(fell);
        code.extend([0x60, join, 0x56, 0x5b]);
        code.extend(jumped);
        code.push(0x5b);
        code.extend(after);
        (code, usize::from(join))
    }

    #[test]
    fn a_diamond_joins_where_its_sides_meet() {
        // PUSH1 1 ADD on one side; the merged word is stored.
        let (code, join) = diamond(&[0x60, 0x01, 0x01], &[], &[0x5f, 0x52, 0x00]);
        assert_eq!(join_pc(&code, 2, &[0, 0]), Some(join));
        // Both sides push 1: the same constant.
        let (code, join) = diamond(&[0x60, 0x01], &[0x60, 0x01], &[0x00]);
        assert_eq!(join_pc(&code, 2, &[0]), Some(join));
        // Both push 2^32, too large to be its own id.
        let push = [0x64, 0x01, 0x00, 0x00, 0x00, 0x00];
        let (code, join) = diamond(&push, &push, &[0x00]);
        assert_eq!(join_pc(&code, 2, &[0]), Some(join));
    }

    #[test]
    fn sides_entering_the_join_knowing_different_zero_facts_meet_at_one_place() {
        // PUSH0 CALLDATALOAD DUP1 PUSH1 9 JUMPI, then PUSH1 9 JUMP; JUMPDEST STOP at 9. The
        // jumping side enters 9 knowing the copy of the condition is nonzero, the falling
        // side knowing nothing: two nodes of one place.
        let code = [
            0x5f, 0x35, 0x80, 0x60, 0x09, 0x57, 0x60, 0x09, 0x56, 0x5b, 0x00,
        ];
        assert_eq!(join_pc(&code, 5, &[0]), Some(9));
    }

    /// A word that reaches `MUL` with a slot is a sink unless that slot holds the same
    /// constant on both sides at the join; with a factor read from calldata it always is.
    #[test]
    fn a_product_is_a_sink_unless_the_other_factor_is_constant_at_the_join() {
        // The sides leave 1 or 2 above `y`, then MUL STOP multiplies it by `y`.
        let (code, join_at) = diamond(&[0x60, 0x01], &[0x60, 0x02], &[0x02, 0x00]);
        let program = Program::decode(&code);
        let flow = Flow::new(&program);
        let join = flow
            .join(&program, instr(&program, 2), &words(&[5]), false)
            .unwrap();
        assert_eq!(program.instrs()[join.index].pc.get(), join_at);
        let sinks = |stack, other| flow.sinks(join, &words(stack), &words(other)).uncovered;
        assert!(!sinks(&[5, 1], &[5, 2]).contains(0));
        assert!(sinks(&[5, 1], &[6, 2]).contains(0));
        // PUSH0 CALLDATALOAD MUL STOP: the other factor is never known to be constant.
        let (code, _) = diamond(&[0x60, 0x01], &[0x60, 0x02], &[0x5f, 0x35, 0x02, 0x00]);
        let program = Program::decode(&code);
        let flow = Flow::new(&program);
        let join = flow
            .join(&program, instr(&program, 2), &words(&[5]), false)
            .unwrap();
        let sinks = flow.sinks(join, &words(&[5, 1]), &words(&[5, 2]));
        assert!(sinks.uncovered.contains(0));
    }

    /// Two different constants have a join even where they reach a memory offset (PUSH0
    /// SWAP1 MSTORE): the engine sees the sides' words there and refuses the merge if they
    /// differ. A computed word there has no join, except for a fork that tests one bit,
    /// whose sides the engine may merge as an exponent step.
    #[test]
    fn different_constants_have_a_join_even_where_they_reach_a_sink() {
        let large = [0x64, 0x01, 0x00, 0x00, 0x00, 0x00];
        let pairs: [(&[u8], &[u8]); 4] = [
            (&[0x60, 0x01], &[0x60, 0x02]),
            // 2^32 and 2^32 + 1.
            (&large, &[0x64, 0x01, 0x00, 0x00, 0x00, 0x01]),
            // 2^32, the first large constant, and 2^31, the first value too large to be its
            // own id.
            (&large, &[0x63, 0x80, 0x00, 0x00, 0x00]),
            (&large, &[0x5f]),
        ];
        for (fell, jumped) in pairs {
            let (code, join) = diamond(fell, jumped, &[0x00]);
            assert_eq!(join_pc(&code, 2, &[0]), Some(join), "{fell:x?} {jumped:x?}");
            let (code, join) = diamond(fell, jumped, &[0x5f, 0x90, 0x52, 0x00]);
            assert_eq!(join_pc(&code, 2, &[0]), Some(join), "{fell:x?} {jumped:x?}");
        }
        // PUSH0 CALLDATALOAD on one side: a computed word.
        let (code, _) = diamond(&[0x5f, 0x35], &[0x60, 0x02], &[0x5f, 0x90, 0x52, 0x00]);
        assert_eq!(join_pc(&code, 2, &[0]), None);
        // DUP1 PUSH1 1 ADD on one side, PUSH1 2 on the other: a word computed from the
        // branch's own stack, as an exponent step's product is.
        let (code, join) = diamond(
            &[0x80, 0x60, 0x01, 0x01],
            &[0x60, 0x02],
            &[0x5f, 0x90, 0x52, 0x00],
        );
        assert_eq!(join_pc(&code, 2, &[0]), None);
        let program = Program::decode(&code);
        let flow = Flow::new(&program);
        let at = |bit_test| {
            flow.join(&program, instr(&program, 2), &words(&[0]), bit_test)
                .map(|join| program.instrs()[join.index].pc.get())
        };
        assert_eq!(at(true), Some(join));
        // The answer is kept for the node: asked again, each kind of fork gets its own.
        assert_eq!(at(false), None);
        assert_eq!(at(true), Some(join));
    }

    #[test]
    fn sides_that_cant_merge_have_no_join() {
        // (A merged word squared after the join has a join: whether its factor is constant
        // is the engine's to see, as `the_sinks_of_a_join_are_those_of_every_node_of_its_place` shows.)
        // One side leaves a word more.
        let (code, _) = diamond(&[0x60, 0x01, 0x60, 0x01], &[0x60, 0x01], &[0x00]);
        assert_eq!(join_pc(&code, 2, &[0]), None);
        // One side writes memory.
        let (code, _) = diamond(&[0x5f, 0x5f, 0x52], &[], &[0x00]);
        assert_eq!(join_pc(&code, 2, &[0]), None);
    }

    #[test]
    fn a_diamond_in_a_loop_joins_before_the_loop_comes_back_to_it() {
        // x = CALLDATALOAD(0), i = 7; at 4 the loop: DUP2 PUSH1 1 AND PUSH1 20 JUMPI, on
        // one side SWAP1 PUSH1 1 ADD SWAP1 PUSH1 21 JUMP adds 1 to x; at 20 JUMPDEST, the
        // other; the sides meet at 21: PUSH1 1 SWAP1 SUB DUP1 PUSH1 4 JUMPI STOP counts i
        // down and loops. Past the join every block is stack-only, so the search comes
        // back to the branch: that is where it stops, not a reason to find no join.
        let code = [
            0x5f, 0x35, 0x60, 0x07, 0x5b, 0x81, 0x60, 0x01, 0x16, 0x60, 0x14, 0x57, 0x90, 0x60,
            0x01, 0x01, 0x90, 0x60, 0x15, 0x56, 0x5b, 0x5b, 0x60, 0x01, 0x90, 0x03, 0x80, 0x60,
            0x04, 0x57, 0x00,
        ];
        assert_eq!(join_pc(&code, 11, &[0, 7]), Some(21));
    }

    #[test]
    fn a_branch_whose_sides_enter_one_place_has_no_join() {
        // PUSH0 CALLDATALOAD PUSH1 5 JUMPI, JUMPDEST STOP at 5: both sides go to 5.
        let code = [0x5f, 0x35, 0x60, 0x05, 0x57, 0x5b, 0x00];
        assert_eq!(join_pc(&code, 4, &[0]), None);
    }

    #[test]
    fn the_join_is_the_nearest_place_and_not_a_block_the_search_stops_at() {
        // The sides meet at a lone JUMPDEST that falls into PUSH0 MSTORE STOP, a block
        // the search stops at: the merge ends at the JUMPDEST.
        let (code, join) = diamond(&[0x60, 0x01, 0x01], &[], &[0x5b, 0x5f, 0x52, 0x00]);
        assert_eq!(join_pc(&code, 2, &[0, 0]), Some(join));
    }

    #[test]
    fn the_sinks_of_a_join_are_those_of_every_node_of_its_place() {
        // x = CALLDATALOAD(32), c = CALLDATALOAD(0); DUP1 PUSH1 12 JUMPI, PUSH1 12 JUMP:
        // the sides enter 12 knowing `c` nonzero and zero, two nodes of one place. At 12,
        // `c` (or ISZERO of it) jumps to DUP1 MUL, which squares `x`, else stops: `x`
        // reaches a sink from one node only, and must be a sink of the join.
        //  0 PUSH1 32 CALLDATALOAD PUSH0 CALLDATALOAD DUP1 PUSH1 12 JUMPI PUSH1 12 JUMP
        // 12 JUMPDEST [ISZERO] PUSH1 d JUMPI STOP, d JUMPDEST DUP1 MUL STOP
        let head = [
            0x60, 0x20, 0x35, 0x5f, 0x35, 0x80, 0x60, 0x0c, 0x57, 0x60, 0x0c, 0x56,
        ];
        for negate in [false, true] {
            let mut code = head.to_vec();
            code.push(0x5b);
            if negate {
                code.push(0x15);
            }
            let dest = u8::try_from(code.len() + 4).unwrap();
            code.extend([0x60, dest, 0x57, 0x00, 0x5b, 0x80, 0x02, 0x00]);
            let program = Program::decode(&code);
            let flow = Flow::new(&program);
            let join = flow
                .join(&program, instr(&program, 8), &words(&[0, 0]), false)
                .unwrap();
            assert_eq!(program.instrs()[join.index].pc.get(), 12);
            // `x` differs between the sides, so squaring it stays a sink.
            let sinks = flow.sinks(join, &words(&[1, 0]), &words(&[2, 0]));
            assert!(sinks.uncovered.contains(1), "negate {negate}");
        }
    }

    #[test]
    fn a_return_address_the_branch_block_takes_and_leaves_is_read_back() {
        // Calls the helper at 10 with `x`, `c` and the return address 26. The helper's
        // branch block SWAP1 PUSH1 23 JUMPI takes the return address and leaves it on top;
        // the falling side adds 1 to `x`, and both meet at 24, which returns to 26 and
        // stops: `x` reaches no sink, as only a known return tells.
        //  0 PUSH0 CALLDATALOAD PUSH1 32 CALLDATALOAD PUSH1 26 PUSH1 10 JUMP
        // 10 JUMPDEST SWAP1 PUSH1 23 JUMPI SWAP1 PUSH1 1 ADD SWAP1 PUSH1 24 JUMP
        // 23 JUMPDEST 24 JUMPDEST JUMP 26 JUMPDEST STOP
        let code = [
            0x5f, 0x35, 0x60, 0x20, 0x35, 0x60, 0x1a, 0x60, 0x0a, 0x56, 0x5b, 0x90, 0x60, 0x17,
            0x57, 0x90, 0x60, 0x01, 0x01, 0x90, 0x60, 0x18, 0x56, 0x5b, 0x5b, 0x56, 0x5b, 0x00,
        ];
        assert_eq!(join_pc(&code, 14, &[0, 26]), Some(24));
    }

    #[test]
    fn a_mask_on_the_live_stack_resolves_a_function_pointer() {
        // PUSH1 4 AND JUMP, JUMPDEST STOP: entered with a mask on top, the jump goes to 4,
        // so only the mask reaches a sink; with nothing known, the jump is unresolved.
        let code = [0x60, 0x04, 0x16, 0x56, 0x5b, 0x00];
        assert_eq!(sinks(&code, 0, &[0xffff], 2), Some(vec![0]));
        assert_eq!(sinks(&code, 0, &[0x1234], 2), Some(vec![0, 1]));
    }

    #[test]
    fn sides_that_call_one_helper_meet_after_it_returns() {
        // Each side calls the helper at 36 (PUSH1 1 ADD SWAP1 JUMP) on `a`, returning to 14
        // and 25; the jumping side then adds 2, and both meet at 29.
        let code = [
            0x60, 0x20, 0x35, 0x5f, 0x35, 0x60, 0x12, 0x57, 0x60, 0x0e, 0x81, 0x60, 0x24, 0x56,
            0x5b, 0x60, 0x1d, 0x56, 0x5b, 0x60, 0x19, 0x81, 0x60, 0x24, 0x56, 0x5b, 0x60, 0x02,
            0x01, 0x5b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x60, 0x01, 0x01, 0x90, 0x56,
        ];
        assert_eq!(join_pc(&code, 7, &[0]), Some(29));
    }

    #[test]
    fn a_word_moved_twice_is_followed_back_to_its_slot() {
        // The jumping side swaps the two words in one block and back in the next, so both
        // sides leave them as they were, and the join may multiply them.
        let (code, join) = diamond(&[], &[0x90, 0x5b, 0x90], &[0x02, 0x00]);
        assert_eq!(join_pc(&code, 2, &[0, 0]), Some(join));
    }

    #[test]
    fn a_branch_whose_block_leaves_a_word_finds_the_return_address_below_it() {
        // The helper at 7 pushes 0 and branches; its sides meet at 18, which returns to 5.
        let code = [
            0x60, 0x05, 0x60, 0x07, 0x56, 0x5b, 0x00, 0x5b, 0x60, 0x00, 0x34, 0x60, 0x11, 0x57,
            0x60, 0x12, 0x56, 0x5b, 0x5b, 0x50, 0x56,
        ];
        assert_eq!(join_pc(&code, 13, &[5, 0]), Some(18));
    }

    #[test]
    fn a_side_passing_the_join_in_another_context_has_not_reached_it() {
        // The jumping side calls the join's block, which returns to 16, before both sides
        // meet at 20 with only 22 on the stack.
        let code = [
            0x60, 0x16, 0x5f, 0x35, 0x60, 0x0a, 0x57, 0x60, 0x14, 0x56, 0x5b, 0x60, 0x10, 0x60,
            0x14, 0x56, 0x5b, 0x60, 0x14, 0x56, 0x5b, 0x56, 0x5b, 0x00,
        ];
        let program = Program::decode(&code);
        let flow = Flow::new(&program);
        let join = flow
            .join(&program, instr(&program, 6), &words(&[22]), false)
            .unwrap();
        assert_eq!(join.index, instr(&program, 20));
        assert!(!flow.reached(&program, join, join.index, &words(&[22, 16])));
        assert!(flow.reached(&program, join, join.index, &words(&[22])));
    }

    #[test]
    fn a_branch_joins_in_the_context_its_stack_holds() {
        // The helper at 11 is called with return address 5 and with one read from calldata.
        // A stack holding 5 is the first context, whose return goes back to 5; one holding 7,
        // no JUMPDEST, the second, whose return is unknown: the sides meet at 21 in both.
        let code = [
            0x60, 0x05, 0x60, 0x0b, 0x56, 0x5b, 0x5f, 0x35, 0x60, 0x0b, 0x56, 0x5b, 0x5f, 0x35,
            0x60, 0x14, 0x57, 0x60, 0x15, 0x56, 0x5b, 0x5b, 0x56,
        ];
        assert_eq!(join_pc(&code, 16, &[5]), Some(21));
        assert_eq!(join_pc(&code, 16, &[7]), Some(21));
    }

    #[test]
    fn a_side_that_may_revert_or_cannot_take_a_branch_still_joins() {
        // The falling side reverts unless the word below the branch is nonzero, then meets
        // the jumping side at 17.
        let code = [
            0x5f, 0x35, 0x60, 0x10, 0x57, 0x80, 0x60, 0x0c, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x60,
            0x11, 0x56, 0x5b, 0x5b, 0x00,
        ];
        assert_eq!(join_pc(&code, 4, &[0]), Some(17));
        // The falling side branches on 1, so never reaches its INVALID, and meets the
        // jumping side at 16.
        let code = [
            0x5f, 0x35, 0x60, 0x0f, 0x57, 0x60, 0x01, 0x60, 0x0b, 0x57, 0xfe, 0x5b, 0x60, 0x10,
            0x56, 0x5b, 0x5b, 0x00,
        ];
        assert_eq!(join_pc(&code, 4, &[]), Some(16));
    }

    #[test]
    fn entry_slots_a_block_leaves_past_the_tracked_ones_count_as_sinks() {
        // SWAP16, 113 PUSH0s, then a jump to a STOP: the block takes 17 slots and leaves 130
        // words, so slot 0, swapped to the bottom, and slots 15 and 16 end untracked.
        let mut code = vec![0x9f];
        code.extend([0x5f; 113]);
        code.extend([0x60, 0x75, 0x56, 0x5b, 0x00]);
        assert_eq!(sinks(&code, 0, &[], 17), Some(vec![0, 15, 16]));
    }

    #[test]
    fn slots_iterate_in_order_and_count_untracked_ones_in() {
        let mut slots = Slots::EMPTY;
        for slot in [0, 63, 64, TRACKED - 1, TRACKED, 5000] {
            slots.insert(slot);
        }
        assert_eq!(slots.iter().collect::<Vec<_>>(), [0, 63, 64, TRACKED - 1]);
        assert!(!slots.contains(1) && slots.contains(TRACKED) && Slots::EMPTY.contains(5000));
    }

    #[test]
    fn a_product_of_two_words_sinks_both_and_a_product_with_a_constant_neither() {
        // MUL STOP
        assert_eq!(sinks(&[0x02, 0x00], 0, &[], 3), Some(vec![0, 1]));
        // PUSH1 3 MUL STOP
        assert_eq!(sinks(&[0x60, 0x03, 0x02, 0x00], 0, &[], 3), Some(vec![]));
        // DIV STOP: a quotient by a word sinks the dividend too; PUSH1 3 SWAP1 DIV STOP
        // divides by a constant.
        assert_eq!(sinks(&[0x04, 0x00], 0, &[], 3), Some(vec![0, 1]));
        assert_eq!(
            sinks(&[0x60, 0x03, 0x90, 0x04, 0x00], 0, &[], 3),
            Some(vec![])
        );
    }

    #[test]
    fn a_copy_and_a_sum_come_from_the_slots_they_were_made_of() {
        // DUP2 DUP1 MUL STOP squares slot 1.
        assert_eq!(sinks(&[0x81, 0x80, 0x02, 0x00], 0, &[], 3), Some(vec![1]));
        // ADD DUP1 MUL STOP squares the sum of slots 0 and 1.
        assert_eq!(
            sinks(&[0x01, 0x80, 0x02, 0x00], 0, &[], 3),
            Some(vec![0, 1])
        );
    }

    #[test]
    fn slots_a_block_leaves_alone_keep_their_place_below_what_it_takes() {
        // POP PUSH1 5 JUMP STOP JUMPDEST SWAP1 DUP1 MUL STOP: the block at 5 squares its slot
        // 1, which is slot 2 before the POP.
        let code = [0x50, 0x60, 0x05, 0x56, 0x00, 0x5b, 0x90, 0x80, 0x02, 0x00];
        assert_eq!(sinks(&code, 0, &[], 4), Some(vec![2]));
    }

    #[test]
    fn a_stored_word_is_data_and_its_location_a_sink() {
        // MSTORE STOP: slot 0 is the offset, slot 1 the word.
        assert_eq!(sinks(&[0x52, 0x00], 0, &[], 3), Some(vec![0]));
        // SSTORE STOP: slot 0 is the key.
        assert_eq!(sinks(&[0x55, 0x00], 0, &[], 3), Some(vec![0]));
    }

    #[test]
    fn a_branch_condition_is_no_sink() {
        // PUSH1 4 JUMPI STOP JUMPDEST STOP: slot 0 is the condition.
        let code = [0x60, 0x04, 0x57, 0x00, 0x5b, 0x00];
        assert_eq!(sinks(&code, 0, &[], 2), Some(vec![]));
    }

    #[test]
    fn a_word_is_followed_through_swaps_and_jumps_into_the_block_that_squares_it() {
        // SWAP1 PUSH1 5 JUMP STOP JUMPDEST DUP1 MUL STOP: the jump brings slot 1 to the top,
        // which the block at 5 squares.
        let code = [0x90, 0x60, 0x05, 0x56, 0x00, 0x5b, 0x80, 0x02, 0x00];
        assert_eq!(sinks(&code, 0, &[], 3), Some(vec![1]));
        assert_eq!(sinks(&code, 5, &[], 3), Some(vec![0]));
    }

    #[test]
    fn a_helper_answers_for_the_caller_its_return_address_names() {
        // Calls the helper at 19, which returns its argument (SWAP1 JUMP), from two sites:
        // the one returning to 6 squares the result, the one returning to 16 adds it.
        //  0 PUSH1 6 DUP2 PUSH1 19 JUMP   6 JUMPDEST DUP1 MUL POP
        // 10 PUSH1 16 DUP2 PUSH1 19 JUMP 16 JUMPDEST ADD STOP
        // 19 JUMPDEST SWAP1 JUMP
        let code = [
            0x60, 0x06, 0x81, 0x60, 0x13, 0x56, 0x5b, 0x80, 0x02, 0x50, 0x60, 0x10, 0x81, 0x60,
            0x13, 0x56, 0x5b, 0x01, 0x00, 0x5b, 0x90, 0x56,
        ];
        // The argument on top, the return address below it.
        let squared = sinks(&code, 19, &[0, 6], 3).unwrap();
        assert!(squared.contains(&0), "{squared:?}");
        let added = sinks(&code, 19, &[0, 16], 3).unwrap();
        assert!(!added.contains(&0), "{added:?}");
        // 7 is no JUMPDEST: the return goes somewhere unknown, so every slot may sink.
        assert_eq!(sinks(&code, 19, &[0, 7], 3), Some(vec![0, 1, 2]));
    }

    #[test]
    fn a_loop_carries_what_a_later_block_sinks_around_its_back_edge() {
        // 0 JUMPDEST SWAP1 PUSH0 CALLDATALOAD PUSH1 0 JUMPI DUP1 MUL STOP: each turn swaps
        // the two words, so either may be the one squared on the way out.
        let code = [0x5b, 0x90, 0x5f, 0x35, 0x60, 0x00, 0x57, 0x80, 0x02, 0x00];
        assert_eq!(sinks(&code, 0, &[], 3), Some(vec![0, 1]));
    }

    #[test]
    fn a_jump_the_graph_cant_resolve_counts_every_slot() {
        // PUSH0 CALLDATALOAD JUMP
        assert_eq!(sinks(&[0x5f, 0x35, 0x56], 0, &[], 3), Some(vec![0, 1, 2]));
    }

    #[test]
    fn a_block_no_path_from_the_entry_reaches_is_answered_from_its_stack() {
        // STOP JUMPDEST STOP
        assert_eq!(sinks(&[0x00, 0x5b, 0x00], 1, &[], 1), Some(vec![]));
    }
}
