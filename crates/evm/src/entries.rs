//! Function entries: where the selector dispatch hands a call to the function its selector
//! names, found by running the dispatcher with its inputs abstract.
//!
//! The dispatcher's branches depend only on the selector (the top four bytes of calldata),
//! the calldata size and the value sent: solc checks the size against 4, may check the
//! value first when no function is payable, and compares the selector with each function's
//! by equality, splitting the range with `GT` or `LT` first when there are many. The finder
//! evaluates the code from pc 0 over a small domain: constants, the first calldata word,
//! the selector, the size and the value, and comparisons of those three with constants.
//! Anything else is unknown. At a branch on a comparison it follows both sides that the
//! path's facts allow, keeping each variable's range and the values it excludes. A side
//! where the selector becomes one value is that function's entry. A path that leaves the
//! dispatcher without fixing the selector (a branch on anything else, or a halt that isn't
//! a revert) is the fallback, or `receive` when its facts force the size to zero. A revert
//! reached first is a guard of the dispatcher: a selector no function has, short calldata,
//! or value sent to a contract that takes none.
//!
//! Nothing here depends on the compiler beyond these forms: solc's legacy and via-IR code
//! generators extract the selector with `SHR 224` (`DIV 2^224` and an `AND` mask before 0.5)
//! and dispatch by equality. Solar may jump through a table instead: the selector modulo k
//! (`MOD k`, or `AND k - 1` for a power of two), times and plus constants, is the
//! target, and each slot compares the selectors in it by equality. A jump through such a
//! table follows every slot, each with the fact that the selector is that residue. Solar also
//! tests short calldata and value in one branch (`OR` of two tests), compares by `SUB`
//! (nonzero when they differ), and reads zero from `RETURNDATASIZE` before any call.
//! Vyper's jump table reads its target from code, which ends the path as [`Stuck::Dynamic`].

use std::collections::{BTreeMap, BTreeSet};

use alloy_primitives::U256;

use crate::blocks::Blocks;
use crate::opcode::Opcode;
use crate::program::Program;

/// The most blocks one path may run before it is given up: the dispatcher has no loops,
/// so only code past it can come near this.
const PATH_BLOCKS: u32 = 4096;
/// The most blocks all paths together may run.
const TOTAL_BLOCKS: u32 = 1 << 16;

/// Which calls an entry receives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EntryKind {
    /// Calls whose selector is this one.
    Function(u32),
    /// Calls with no calldata, where the contract tells them apart.
    Receive,
    /// Calls no function matches.
    Fallback,
}

/// The block where the dispatcher hands one kind of call over.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Entry {
    pub kind: EntryKind,
    pub block: u32,
}

/// A path the finder couldn't follow to an entry or a guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stuck {
    /// A jump to a target the domain doesn't know, at the end of this block.
    Dynamic(u32),
    /// A path ran more than its share of blocks, or all of them together more than theirs,
    /// ending at this one.
    Budget(u32),
}

/// What the dispatcher does: the entries in the order of their kinds, functions by selector,
/// and the other lists in block order, `stuck` by reason first.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dispatch {
    /// One per function, then `receive` and the fallback where the contract has them.
    pub entries: Vec<Entry>,
    /// Blocks that revert before the dispatcher has picked an entry.
    pub guards: Vec<u32>,
    pub stuck: Vec<Stuck>,
    /// The jumps through a selector-indexed table, by the block that ends in each.
    pub tables: Vec<JumpTable>,
}

/// A `JUMP` through a table of slots indexed by the selector: where a control-flow graph
/// can't tell its target from the stack alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JumpTable {
    /// The block that ends in the jump.
    pub block: u32,
    /// The blocks of the slots it may jump to, in block order.
    pub slots: Vec<u32>,
}

/// The inputs the dispatcher may branch on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Var {
    Selector,
    Size,
    Value,
}

/// What a path knows of each [`Var`].
#[derive(Clone, Debug)]
struct Facts {
    selector: Range,
    size: Range,
    value: Range,
    /// The selector modulo the first, as a jump-table slot fixed it: the second.
    residue: Option<(U256, U256)>,
}

impl Facts {
    fn of(&mut self, var: Var) -> &mut Range {
        match var {
            Var::Selector => &mut self.selector,
            Var::Size => &mut self.size,
            Var::Value => &mut self.value,
        }
    }

    /// The facts once `cond` is `holds`, or `None` if they leave no value.
    fn refined(&self, cond: Cond, holds: bool) -> Option<Self> {
        let holds = holds != cond.negated;
        if cond.var == Var::Selector
            && cond.rel == Rel::Eq
            && holds
            && let Some((modulus, residue)) = self.residue
            && cond.c % modulus != residue
        {
            return None;
        }
        let mut next = self.clone();
        let range = next.of(cond.var).refined(cond.rel, cond.c, holds)?;
        *next.of(cond.var) = range;
        Some(next)
    }
}

/// `var rel c`, or its negation if `negated`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cond {
    var: Var,
    rel: Rel,
    c: U256,
    negated: bool,
}

impl Cond {
    /// Nonzero: `var != 0`.
    fn nonzero(var: Var) -> Self {
        Self {
            var,
            rel: Rel::Eq,
            c: U256::ZERO,
            negated: true,
        }
    }

    fn negated(self) -> Self {
        Self {
            negated: !self.negated,
            ..self
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rel {
    Eq,
    Lt,
    Gt,
}

/// An abstract stack value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Val {
    Const(U256),
    /// `CALLDATALOAD(0)`: the selector and the first 28 bytes of arguments.
    Word0,
    Var(Var),
    /// Nonzero exactly when the condition holds.
    Test(Cond),
    /// Nonzero when either condition holds: Solar's `OR` of short calldata and value.
    Any(Cond, Cond),
    /// Nonzero when both hold: an [`Val::Any`] under `ISZERO`, each condition negated.
    All(Cond, Cond),
    /// `(selector % modulus) * scale + offset`: a jump-table target, or with `bytes` the
    /// byte of `bytes` at that index (Solar's `BYTE` table of one-byte targets).
    Table {
        modulus: U256,
        scale: U256,
        offset: U256,
        bytes: Option<U256>,
    },
    Unknown,
}

impl Val {
    /// The condition under which this value is nonzero, for a variable or a test.
    fn cond(self) -> Option<Cond> {
        match self {
            Self::Var(var) => Some(Cond::nonzero(var)),
            Self::Test(cond) => Some(cond),
            Self::Const(_)
            | Self::Word0
            | Self::Any(..)
            | Self::All(..)
            | Self::Table { .. }
            | Self::Unknown => None,
        }
    }
}

/// What a path knows of one variable: `lo..=hi`, minus `excluded`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Range {
    lo: U256,
    hi: U256,
    excluded: Vec<U256>,
}

impl Range {
    fn up_to(hi: U256) -> Self {
        Self {
            lo: U256::ZERO,
            hi,
            excluded: Vec::new(),
        }
    }

    /// The range where `rel c` is `holds`, or `None` if no value is left.
    fn refined(&self, rel: Rel, c: U256, holds: bool) -> Option<Self> {
        let mut next = self.clone();
        match (rel, holds) {
            (Rel::Eq, true) => {
                if c < next.lo || c > next.hi {
                    return None;
                }
                next.lo = c;
                next.hi = c;
            }
            (Rel::Eq, false) => {
                if !next.excluded.contains(&c) {
                    next.excluded.push(c);
                }
            }
            (Rel::Lt, true) => next.hi = next.hi.min(c.checked_sub(U256::from(1u8))?),
            (Rel::Lt, false) => next.lo = next.lo.max(c),
            (Rel::Gt, true) => next.lo = next.lo.max(c.checked_add(U256::from(1u8))?),
            (Rel::Gt, false) => next.hi = next.hi.min(c),
        }
        next.feasible().then_some(next)
    }

    /// Whether some value in `lo..=hi` isn't excluded.
    fn feasible(&self) -> bool {
        if self.lo > self.hi {
            return false;
        }
        let span = self.hi - self.lo;
        if span >= U256::from(self.excluded.len()) {
            return true;
        }
        let mut value = self.lo;
        loop {
            if !self.excluded.contains(&value) {
                return true;
            }
            if value == self.hi {
                return false;
            }
            value += U256::from(1u8);
        }
    }

    fn single(&self) -> Option<U256> {
        (self.lo == self.hi).then_some(self.lo)
    }
}

#[derive(Clone, Debug)]
struct Path {
    block: u32,
    stack: Vec<Val>,
    facts: Facts,
    /// The block the last dispatch branch went to.
    since: u32,
    /// The blocks run since `since`, from it on.
    trail: Vec<u32>,
    blocks: u32,
    /// Whether the path made a call: `RETURNDATASIZE` reads zero until it does.
    called: bool,
}

/// How a path ended.
enum End {
    Entry(EntryKind, u32),
    /// A path that left the dispatcher without fixing the selector: its blocks from the
    /// last dispatch branch on.
    Unmatched {
        receive: bool,
        trail: Vec<u32>,
    },
    Guard(u32),
    Stuck(Stuck),
    /// A jump table at a block, and one slot it jumps to.
    Slot(u32, u32),
}

/// The dispatcher of `program`'s code, run from pc 0.
pub fn dispatch(program: &Program, blocks: &Blocks) -> Dispatch {
    let mut ends = Vec::new();
    let mut pending = vec![Path {
        block: 0,
        stack: Vec::new(),
        facts: Facts {
            selector: Range::up_to(U256::from(u32::MAX)),
            size: Range::up_to(U256::MAX),
            value: Range::up_to(U256::MAX),
            residue: None,
        },
        since: 0,
        trail: vec![0],
        blocks: 1,
        called: false,
    }];
    let mut total = 0u32;
    while let Some(path) = pending.pop() {
        total += 1;
        if total > TOTAL_BLOCKS || path.blocks > PATH_BLOCKS {
            ends.push(End::Stuck(Stuck::Budget(path.block)));
            continue;
        }
        run(program, blocks, path, &mut pending, &mut ends);
    }
    collect(ends)
}

fn collect(ends: Vec<End>) -> Dispatch {
    let mut entries = BTreeSet::new();
    let mut guards = BTreeSet::new();
    let mut stuck = BTreeSet::new();
    let mut tables: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut unmatched: BTreeMap<bool, Vec<Vec<u32>>> = BTreeMap::new();
    for end in ends {
        match end {
            End::Entry(kind, block) => {
                entries.insert(Entry { kind, block });
            }
            End::Unmatched { receive, trail } => unmatched.entry(receive).or_default().push(trail),
            End::Guard(block) => {
                guards.insert(block);
            }
            End::Stuck(reason) => {
                stuck.insert(reason);
            }
            End::Slot(block, slot) => {
                tables.entry(block).or_default().insert(slot);
            }
        }
    }
    for (receive, trails) in unmatched {
        let kind = if receive {
            EntryKind::Receive
        } else {
            EntryKind::Fallback
        };
        for block in meeting_blocks(&trails) {
            entries.insert(Entry { kind, block });
        }
    }
    let mut entries: Vec<Entry> = entries.into_iter().collect();
    entries.sort_by_key(|entry| (entry.kind, entry.block));
    Dispatch {
        entries,
        guards: guards.into_iter().collect(),
        stuck: stuck.into_iter().collect(),
        tables: tables
            .into_iter()
            .map(|(block, slots)| JumpTable {
                block,
                slots: slots.into_iter().collect(),
            })
            .collect(),
    }
}

/// The entry of unmatched calls: solc reaches the fallback both from short calldata and
/// from a selector no function has, through different blocks that jump to one. The first
/// block of the first trail that every trail runs, or each trail's first block if none is
/// shared.
fn meeting_blocks(trails: &[Vec<u32>]) -> Vec<u32> {
    let Some((first, rest)) = trails.split_first() else {
        return Vec::new();
    };
    match first
        .iter()
        .find(|block| rest.iter().all(|trail| trail.contains(block)))
    {
        Some(&block) => vec![block],
        None => trails
            .iter()
            .filter_map(|trail| trail.first().copied())
            .collect(),
    }
}

fn pop(stack: &mut Vec<Val>) -> Val {
    stack.pop().unwrap_or(Val::Unknown)
}

/// Runs `path`'s block, then queues what follows it or records how it ended.
fn run(
    program: &Program,
    blocks: &Blocks,
    mut path: Path,
    pending: &mut Vec<Path>,
    ends: &mut Vec<End>,
) {
    let instrs = program.instrs();
    let block_of = |dest: Val| match dest {
        Val::Const(target) => program.jump_dest(target).and_then(|i| blocks.block_of(i)),
        Val::Word0
        | Val::Var(_)
        | Val::Test(_)
        | Val::Any(..)
        | Val::All(..)
        | Val::Table { .. }
        | Val::Unknown => None,
    };
    for i in blocks.instrs(path.block) {
        let Some(instr) = instrs.get(i) else {
            break;
        };
        match step(&instr.op, &mut path.stack, &mut path.called) {
            Flow::Next => {}
            Flow::Leave => {
                ends.push(unmatched(&path));
                return;
            }
            Flow::Revert => {
                ends.push(End::Guard(path.block));
                return;
            }
            Flow::Jump => {
                let dest = pop(&mut path.stack);
                if let Val::Table {
                    modulus,
                    scale,
                    offset,
                    bytes,
                } = dest
                {
                    table(
                        &path,
                        (modulus, scale, offset, bytes),
                        block_of,
                        pending,
                        ends,
                    );
                    return;
                }
                match block_of(dest) {
                    Some(to) => go(path, to, false, pending),
                    None => ends.push(End::Stuck(Stuck::Dynamic(path.block))),
                }
                return;
            }
            Flow::JumpI => {
                let dest = pop(&mut path.stack);
                let cond = pop(&mut path.stack);
                let fall = blocks.block_of(i + 1);
                branch(path, cond, block_of(dest), fall, pending, ends);
                return;
            }
        }
    }
    // Off the end of the block: into the next one, or off the end of the code.
    let next = blocks.instrs(path.block).end;
    match blocks.block_of(next) {
        Some(to) => go(path, to, false, pending),
        None => ends.push(unmatched(&path)),
    }
}

/// How a path that leaves the dispatcher here ends.
fn unmatched(path: &Path) -> End {
    let Facts { selector, size, .. } = &path.facts;
    match selector.single() {
        // Unreachable in practice: a path stops where its selector is fixed.
        Some(selector) => End::Entry(EntryKind::Function(selector.saturating_to()), path.since),
        None => End::Unmatched {
            receive: size.hi.is_zero(),
            trail: path.trail.clone(),
        },
    }
}

/// Continues `path` at block `to`; `dispatched` if a dispatch branch chose it.
fn go(mut path: Path, to: u32, dispatched: bool, pending: &mut Vec<Path>) {
    path.block = to;
    path.blocks += 1;
    if dispatched {
        path.since = to;
        path.trail.clear();
    }
    path.trail.push(to);
    pending.push(path);
}

/// A `JUMPI` on `cond` to `taken` (`None` for no `JUMPDEST`), else to `fall`.
fn branch(
    path: Path,
    cond: Val,
    taken: Option<u32>,
    fall: Option<u32>,
    pending: &mut Vec<Path>,
    ends: &mut Vec<End>,
) {
    let test = match cond {
        Val::Const(c) => {
            let to = if c.is_zero() { fall } else { taken };
            match to {
                Some(to) => go(path, to, false, pending),
                // A jump to no `JUMPDEST` halts like `INVALID`; off the code is a `STOP`.
                None if c.is_zero() => ends.push(unmatched(&path)),
                None => ends.push(End::Guard(path.block)),
            }
            return;
        }
        Val::Var(var) => [vec![Cond::nonzero(var)], vec![Cond::nonzero(var).negated()]],
        Val::Test(cond) => [vec![cond], vec![cond.negated()]],
        // Either holding takes the jump, which doesn't tell which one held; neither holding
        // falls through.
        Val::Any(a, b) => [Vec::new(), vec![a.negated(), b.negated()]],
        Val::All(a, b) => [vec![a, b], Vec::new()],
        Val::Word0 | Val::Table { .. } | Val::Unknown => {
            ends.push(unmatched(&path));
            return;
        }
    };
    let [on_jump, on_fall] = test;
    for jumped in [false, true] {
        let conds = if jumped { &on_jump } else { &on_fall };
        let Some(facts) = conds
            .iter()
            .try_fold(path.facts.clone(), |facts, &cond| facts.refined(cond, true))
        else {
            continue;
        };
        let mut side = path.clone();
        side.facts = facts;
        let to = if jumped { taken } else { fall };
        let Some(to) = to else {
            ends.push(if jumped {
                End::Guard(side.block)
            } else {
                unmatched(&side)
            });
            continue;
        };
        if let Some(selector) = side.facts.selector.single() {
            ends.push(End::Entry(
                EntryKind::Function(selector.saturating_to()),
                to,
            ));
        } else {
            // A value check (non-payable functions, hoisted before dispatch or at the head of
            // the fallback) doesn't choose between entries.
            let dispatched = conds.iter().any(|cond| cond.var != Var::Value);
            go(side, to, dispatched, pending);
        }
    }
}

/// The most slots a jump table is followed through.
const MAX_SLOTS: u64 = 1024;

/// A `JUMP` to a [`Val::Table`] target: every slot, each with the selector's residue fixed.
/// A slot with no `JUMPDEST` halts as `INVALID` does.
fn table(
    path: &Path,
    (modulus, scale, offset, bytes): (U256, U256, U256, Option<U256>),
    block_of: impl Fn(Val) -> Option<u32>,
    pending: &mut Vec<Path>,
    ends: &mut Vec<End>,
) {
    if modulus.is_zero() || modulus > U256::from(MAX_SLOTS) || path.facts.residue.is_some() {
        ends.push(End::Stuck(Stuck::Dynamic(path.block)));
        return;
    }
    let mut residue = U256::ZERO;
    while residue < modulus {
        let slot = residue;
        residue += U256::from(1u8);
        let mut side = path.clone();
        side.facts.residue = Some((modulus, slot));
        let index = slot.wrapping_mul(scale).wrapping_add(offset);
        let target = bytes.map_or(index, |bytes| byte(index, bytes));
        match block_of(Val::Const(target)) {
            Some(to) => {
                ends.push(End::Slot(side.block, to));
                go(side, to, true, pending);
            }
            None => ends.push(End::Guard(side.block)),
        }
    }
}

/// What an instruction does to the path besides its stack effect.
enum Flow {
    Next,
    /// Halts without reverting.
    Leave,
    /// Reverts, or halts as if it did.
    Revert,
    /// `JUMP` or `JUMPI`, with the operands still on the stack.
    Jump,
    JumpI,
}

/// The arithmetic and comparisons the dispatcher uses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bin {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Byte,
    Eq,
    Lt,
    Gt,
    Slt,
    Sgt,
}

/// `op` on the abstract `stack`, and what it does to the path; `called` once it calls.
fn step(op: &Opcode, stack: &mut Vec<Val>, called: &mut bool) -> Flow {
    let bin = |stack: &mut Vec<Val>, op| {
        let a = pop(stack);
        let b = pop(stack);
        stack.push(binary(op, a, b));
    };
    match op {
        Opcode::Stop | Opcode::Return | Opcode::SelfDestruct => return Flow::Leave,
        Opcode::Revert | Opcode::Invalid | Opcode::Unknown(_) => return Flow::Revert,
        Opcode::Jump => return Flow::Jump,
        Opcode::JumpI => return Flow::JumpI,
        Opcode::Push { size: _, value } => stack.push(Val::Const(*value)),
        Opcode::Dup(depth) => {
            let value = stack
                .len()
                .checked_sub(depth.get())
                .and_then(|at| stack.get(at).copied())
                .unwrap_or(Val::Unknown);
            stack.push(value);
        }
        Opcode::Swap(depth) => {
            let need = depth.get() + 1;
            if stack.len() < need {
                let missing = need - stack.len();
                stack.splice(0..0, std::iter::repeat_n(Val::Unknown, missing));
            }
            let top = stack.len() - 1;
            stack.swap(top, top - depth.get());
        }
        Opcode::CallDataLoad => {
            let at = pop(stack);
            stack.push(if at == Val::Const(U256::ZERO) {
                Val::Word0
            } else {
                Val::Unknown
            });
        }
        Opcode::CallDataSize => stack.push(Val::Var(Var::Size)),
        Opcode::CallValue => stack.push(Val::Var(Var::Value)),
        Opcode::IsZero => {
            let a = pop(stack);
            stack.push(is_zero(a));
        }
        Opcode::Add => bin(stack, Bin::Add),
        Opcode::Sub => bin(stack, Bin::Sub),
        Opcode::Mul => bin(stack, Bin::Mul),
        Opcode::Div => bin(stack, Bin::Div),
        Opcode::Mod => bin(stack, Bin::Mod),
        Opcode::ReturnDataSize => stack.push(if *called {
            Val::Unknown
        } else {
            Val::Const(U256::ZERO)
        }),
        Opcode::And => bin(stack, Bin::And),
        Opcode::Or => bin(stack, Bin::Or),
        Opcode::Xor => bin(stack, Bin::Xor),
        Opcode::Shl => bin(stack, Bin::Shl),
        Opcode::Shr => bin(stack, Bin::Shr),
        Opcode::Byte => bin(stack, Bin::Byte),
        Opcode::Eq => bin(stack, Bin::Eq),
        Opcode::Lt => bin(stack, Bin::Lt),
        Opcode::Gt => bin(stack, Bin::Gt),
        Opcode::Slt => bin(stack, Bin::Slt),
        Opcode::Sgt => bin(stack, Bin::Sgt),
        Opcode::Not => {
            let a = pop(stack);
            stack.push(match a {
                Val::Const(a) => Val::Const(!a),
                Val::Word0
                | Val::Var(_)
                | Val::Test(_)
                | Val::Any(..)
                | Val::All(..)
                | Val::Table { .. }
                | Val::Unknown => Val::Unknown,
            });
        }
        Opcode::Create
        | Opcode::Call
        | Opcode::CallCode
        | Opcode::DelegateCall
        | Opcode::Create2
        | Opcode::StaticCall => {
            *called = true;
            let (pops, pushes) = op.stack_io();
            for _ in 0..pops {
                pop(stack);
            }
            stack.extend(std::iter::repeat_n(Val::Unknown, pushes));
        }
        Opcode::SDiv
        | Opcode::SMod
        | Opcode::AddMod
        | Opcode::MulMod
        | Opcode::Exp
        | Opcode::SignExtend
        | Opcode::Sar
        | Opcode::Clz
        | Opcode::Keccak256
        | Opcode::Address
        | Opcode::Balance
        | Opcode::Origin
        | Opcode::Caller
        | Opcode::CallDataCopy
        | Opcode::CodeSize
        | Opcode::CodeCopy
        | Opcode::GasPrice
        | Opcode::ExtCodeSize
        | Opcode::ExtCodeCopy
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
        | Opcode::SStore
        | Opcode::Pc
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::JumpDest
        | Opcode::TLoad
        | Opcode::TStore
        | Opcode::MCopy
        | Opcode::Log { .. } => {
            let (pops, pushes) = op.stack_io();
            for _ in 0..pops {
                pop(stack);
            }
            stack.extend(std::iter::repeat_n(Val::Unknown, pushes));
        }
    }
    Flow::Next
}

fn is_zero(a: Val) -> Val {
    match a {
        Val::Const(a) => Val::Const(U256::from(u8::from(a.is_zero()))),
        Val::Var(var) => Val::Test(Cond::nonzero(var).negated()),
        Val::Test(cond) => Val::Test(cond.negated()),
        Val::Any(a, b) => Val::All(a.negated(), b.negated()),
        Val::All(a, b) => Val::Any(a.negated(), b.negated()),
        Val::Word0 | Val::Table { .. } | Val::Unknown => Val::Unknown,
    }
}

/// The selector's mask: `AND` with a constant that keeps these bits leaves it as it is.
const SELECTOR_BITS: u64 = 0xffff_ffff;

/// `op` on `a` (the top of the stack) and `b`.
fn binary(op: Bin, a: Val, b: Val) -> Val {
    let shift = U256::from(224u16);
    match (a, b) {
        (Val::Const(a), Val::Const(b)) => fold(op, a, b),
        // `SHR 224` of the first word, and `DIV 2^224` before solc 0.5.
        (Val::Const(by), Val::Word0) if op == Bin::Shr && by == shift => Val::Var(Var::Selector),
        (Val::Word0, Val::Const(by)) if op == Bin::Div && by == U256::from(1u8) << 224 => {
            Val::Var(Var::Selector)
        }
        (Val::Const(mask), Val::Var(Var::Selector))
        | (Val::Var(Var::Selector), Val::Const(mask))
            if op == Bin::And && mask & U256::from(SELECTOR_BITS) == U256::from(SELECTOR_BITS) =>
        {
            Val::Var(Var::Selector)
        }
        // A jump-table index: the selector modulo k, as `MOD k` or `AND k - 1`.
        (Val::Var(Var::Selector), Val::Const(modulus)) if op == Bin::Mod => slots(modulus),
        (Val::Const(mask), Val::Var(Var::Selector))
        | (Val::Var(Var::Selector), Val::Const(mask))
            if op == Bin::And && mask.wrapping_add(U256::from(1u8)).is_power_of_two() =>
        {
            slots(mask.wrapping_add(U256::from(1u8)))
        }
        (
            Val::Table {
                modulus,
                scale,
                offset,
                bytes: None,
            },
            Val::Const(c),
        )
        | (
            Val::Const(c),
            Val::Table {
                modulus,
                scale,
                offset,
                bytes: None,
            },
        ) if matches!(op, Bin::Mul | Bin::Add) => {
            let (scale, offset) = if op == Bin::Mul {
                (scale.wrapping_mul(c), offset.wrapping_mul(c))
            } else {
                (scale, offset.wrapping_add(c))
            };
            Val::Table {
                modulus,
                scale,
                offset,
                bytes: None,
            }
        }
        // `BYTE index constant`: the index picks a one-byte target out of the constant.
        (
            Val::Table {
                modulus,
                scale,
                offset,
                bytes: None,
            },
            Val::Const(c),
        ) if op == Bin::Byte => Val::Table {
            modulus,
            scale,
            offset,
            bytes: Some(c),
        },
        (Val::Var(var), Val::Const(c)) => compare(op, var, c, false),
        (Val::Const(c), Val::Var(var)) => compare(op, var, c, true),
        (a, b) if op == Bin::Or => match (a.cond(), b.cond()) {
            (Some(a), Some(b)) => Val::Any(a, b),
            (Some(_) | None, _) => Val::Unknown,
        },
        (
            Val::Const(_)
            | Val::Word0
            | Val::Var(_)
            | Val::Test(_)
            | Val::Any(..)
            | Val::All(..)
            | Val::Table { .. }
            | Val::Unknown,
            _,
        ) => Val::Unknown,
    }
}

/// The selector modulo `modulus`, as a table index: unknown for a zero modulus, which
/// `MOD` folds to zero.
fn slots(modulus: U256) -> Val {
    if modulus.is_zero() {
        return Val::Unknown;
    }
    Val::Table {
        modulus,
        scale: U256::from(1u8),
        offset: U256::ZERO,
        bytes: None,
    }
}

/// `var op c`, or `c op var` if `flipped`, as a test; unknown for any other operation.
fn compare(op: Bin, var: Var, c: U256, flipped: bool) -> Val {
    let test = |rel| {
        Val::Test(Cond {
            var,
            rel,
            c,
            negated: false,
        })
    };
    // A signed comparison agrees with the unsigned one while both sides are below 2^255:
    // the selector always is, and the size and value are taken to be.
    let signed_ok = c < SIGN;
    match op {
        Bin::Eq => test(Rel::Eq),
        Bin::Lt => test(if flipped { Rel::Gt } else { Rel::Lt }),
        Bin::Gt => test(if flipped { Rel::Lt } else { Rel::Gt }),
        Bin::Slt if signed_ok => test(if flipped { Rel::Gt } else { Rel::Lt }),
        Bin::Sgt if signed_ok => test(if flipped { Rel::Lt } else { Rel::Gt }),
        // Nonzero exactly when they differ, which is all a branch on it reads.
        Bin::Sub => Val::Test(Cond {
            var,
            rel: Rel::Eq,
            c,
            negated: true,
        }),
        Bin::Slt
        | Bin::Sgt
        | Bin::Add
        | Bin::Mul
        | Bin::Div
        | Bin::Mod
        | Bin::And
        | Bin::Or
        | Bin::Xor
        | Bin::Shl
        | Bin::Shr
        | Bin::Byte => Val::Unknown,
    }
}

const SIGN: U256 = U256::from_limbs([0, 0, 0, 1 << 63]);

/// `op` on constants `a` (the top of the stack) and `b`, with EVM semantics.
fn fold(op: Bin, a: U256, b: U256) -> Val {
    let bool_val = |x: bool| Val::Const(U256::from(u8::from(x)));
    let shift = |by: U256| usize::try_from(by).ok().filter(|&by| by < 256);
    Val::Const(match op {
        Bin::Add => a.wrapping_add(b),
        Bin::Sub => a.wrapping_sub(b),
        Bin::Mul => a.wrapping_mul(b),
        Bin::Div => a.checked_div(b).unwrap_or(U256::ZERO),
        Bin::Mod => a.checked_rem(b).unwrap_or(U256::ZERO),
        Bin::And => a & b,
        Bin::Or => a | b,
        Bin::Xor => a ^ b,
        Bin::Shl => shift(a).map_or(U256::ZERO, |by| b << by),
        Bin::Shr => shift(a).map_or(U256::ZERO, |by| b >> by),
        Bin::Byte => byte(a, b),
        Bin::Eq => return bool_val(a == b),
        Bin::Lt => return bool_val(a < b),
        Bin::Gt => return bool_val(a > b),
        // Flipping the sign bit turns two's complement order into unsigned order.
        Bin::Slt => return bool_val(a ^ SIGN < b ^ SIGN),
        Bin::Sgt => return bool_val(a ^ SIGN > b ^ SIGN),
    })
}

/// `BYTE`: byte `index` of `word`, counting from the most significant; zero past the last.
fn byte(index: U256, word: U256) -> U256 {
    usize::try_from(index)
        .ok()
        .filter(|&index| index < 32)
        .map_or(U256::ZERO, |index| {
            (word >> (248 - 8 * index)) & U256::from(0xffu8)
        })
}
