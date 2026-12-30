//! Bytecode analysed once into what the loop reads: one 8-byte [`Inst`] per instruction, with
//! the byte offsets in a column of their own (read only by `PC`, recording and errors), push
//! values too wide for the argument in a constant pool, and jumps whose target is the push
//! just before them resolved to an instruction index.
//!
//! There are two instruction streams. `insts` is the code as it is, one instruction per
//! EVM instruction; `fast` is it translated by [`crate::fast`], with the stack shuffles of
//! each section resolved. The loop runs `fast` once the code is translated, and `insts`,
//! checking every instruction, until then and where a block would under- or overflow.
//!
//! Decoding matches `ouroboros_evm::Program`'s, so both interpreters run the same instruction
//! stream: instruction `i` of `insts` is instruction `i` there, and each block of
//! [`ouroboros_evm::Blocks`] starts a section. It reads each byte off a table built from the
//! engine's decoding of that byte alone ([`table`]), in one pass over the code.

use std::cell::{Cell, OnceCell};
use std::sync::LazyLock;

use alloy_primitives::{B256, U256, keccak256};
use fixedbitset::FixedBitSet;
use ouroboros_evm::{Hardfork, Opcode, Program};

/// No instruction: a jump target that isn't a `JUMPDEST`.
pub(crate) const NONE: u32 = u32::MAX;

/// In `fast`, the bits of a jump's `arg` that hold its target, and [`TARGET`] itself where it
/// has none; the bits above count the jumps it stands for: itself and those a trace folded
/// before it (see [`crate::fast`]). Fast streams are kept shorter than this.
pub(crate) const TARGET: u32 = (1 << 24) - 1;

/// The `STOP`s after the last instruction of each stream, `insts` and `fast`: as many as the
/// loop's index moves past any one instruction (a fused `JUMPI` steps over its jump too), so
/// stepping on from an instruction never leaves the stream. [`Interp::run`] reads the streams
/// unchecked on this. They have no gas or pc entries, which read as zero, as running off the end
/// of the code did before they were added.
///
/// [`Interp::run`]: crate::Interp
pub(crate) const PAD: usize = 2;

/// What the loop dispatches on. `arg` holds the rest: a push value or its constant index, a
/// resolved jump target, a `DUP`/`SWAP` depth, a `LOG`'s topic count, an invalid byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Op {
    Stop,
    Add,
    Mul,
    Sub,
    Div,
    SDiv,
    Mod,
    SMod,
    AddMod,
    MulMod,
    Exp,
    SignExtend,
    Lt,
    Gt,
    Slt,
    Sgt,
    Eq,
    IsZero,
    And,
    Or,
    Xor,
    Not,
    Byte,
    Shl,
    Shr,
    Sar,
    Clz,
    Keccak256,
    Address,
    Balance,
    Origin,
    Caller,
    CallValue,
    CallDataLoad,
    CallDataSize,
    CallDataCopy,
    CodeSize,
    CodeCopy,
    GasPrice,
    ExtCodeSize,
    ExtCodeCopy,
    ReturnDataSize,
    ReturnDataCopy,
    ExtCodeHash,
    BlockHash,
    Coinbase,
    Timestamp,
    Number,
    PrevRandao,
    GasLimit,
    ChainId,
    SelfBalance,
    BaseFee,
    BlobHash,
    BlobBaseFee,
    Pop,
    MLoad,
    MStore,
    MStore8,
    SLoad,
    SStore,
    Jump,
    JumpI,
    Pc,
    MSize,
    Gas,
    JumpDest,
    TLoad,
    TStore,
    MCopy,
    /// A push whose value fits in `arg`.
    PushSmall,
    /// A push of `consts[arg]`.
    PushWide,
    /// `PUSH target; JUMP`: jumps to instruction `arg` ([`NONE`] if it isn't a `JUMPDEST`);
    /// the `JUMP` is the next instruction.
    PushJump,
    /// `PUSH target; JUMPI`, likewise.
    PushJumpI,
    Dup,
    Swap,
    Log,
    Create,
    Call,
    CallCode,
    Return,
    DelegateCall,
    Create2,
    StaticCall,
    Revert,
    /// `INVALID`, a byte that is no instruction, or one the fork doesn't have: `arg` is it.
    Invalid,
    SelfDestruct,
    // Only in the `fast` stream, where they write a section's stack back.
    /// Slot `d` gets slot `a`'s word.
    Move,
    /// Slots `a` and `b` swap their words.
    Exchange,
    /// Slot `d` gets `arg`.
    ConstSmall,
    /// Slot `d` gets `consts[arg]`.
    ConstWide,
    /// The stack height moves by `arg` (signed).
    Height,
    /// A fused `JUMPI` whose condition was `ISZERO` of slot `a`: taken if that word is zero.
    PushJumpZ,
    /// A fused `JUMPI` whose condition was `EQ` of slots `a` and `b`: taken if they are equal.
    PushJumpEq,
    /// Where a trace stops at a fall-through: goes on at the section that starts at `arg`'s
    /// target, as if it had fallen through to it.
    Goto,
    // Only in `fast`: the instruction with its first operand `arg`, a pushed constant,
    // instead of a slot; the height doesn't move.
    AddI,
    SubI,
    MulI,
    AndI,
    OrI,
    XorI,
    EqI,
    LtI,
    GtI,
    ShlI,
    ShrI,
    MLoadI,
    MStoreI,
    CallDataLoadI,
    SLoadI,
}

/// The variant with a constant first operand that computes `op` with its operands swapped,
/// if there is one: a constant second operand then goes in `arg` too.
pub(crate) fn swapped(op: Op) -> Option<Op> {
    if matches!(op, Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor | Op::Eq) {
        immediate(op)
    } else if op == Op::Lt {
        Some(Op::GtI)
    } else if op == Op::Gt {
        Some(Op::LtI)
    } else {
        None
    }
}

/// The variant of `op` whose first operand is a constant, if it has one.
pub(crate) fn immediate(op: Op) -> Option<Op> {
    Some(match op {
        Op::Add => Op::AddI,
        Op::Sub => Op::SubI,
        Op::Mul => Op::MulI,
        Op::And => Op::AndI,
        Op::Or => Op::OrI,
        Op::Xor => Op::XorI,
        Op::Eq => Op::EqI,
        Op::Lt => Op::LtI,
        Op::Gt => Op::GtI,
        Op::Shl => Op::ShlI,
        Op::Shr => Op::ShrI,
        Op::MLoad => Op::MLoadI,
        Op::MStore => Op::MStoreI,
        Op::CallDataLoad => Op::CallDataLoadI,
        Op::SLoad => Op::SLoadI,
        Op::Stop
        | Op::Div
        | Op::SDiv
        | Op::Mod
        | Op::SMod
        | Op::AddMod
        | Op::MulMod
        | Op::Exp
        | Op::SignExtend
        | Op::Slt
        | Op::Sgt
        | Op::IsZero
        | Op::Not
        | Op::Byte
        | Op::Sar
        | Op::Clz
        | Op::Keccak256
        | Op::Address
        | Op::Balance
        | Op::Origin
        | Op::Caller
        | Op::CallValue
        | Op::CallDataSize
        | Op::CallDataCopy
        | Op::CodeSize
        | Op::CodeCopy
        | Op::GasPrice
        | Op::ExtCodeSize
        | Op::ExtCodeCopy
        | Op::ReturnDataSize
        | Op::ReturnDataCopy
        | Op::ExtCodeHash
        | Op::BlockHash
        | Op::Coinbase
        | Op::Timestamp
        | Op::Number
        | Op::PrevRandao
        | Op::GasLimit
        | Op::ChainId
        | Op::SelfBalance
        | Op::BaseFee
        | Op::BlobHash
        | Op::BlobBaseFee
        | Op::Pop
        | Op::MStore8
        | Op::SStore
        | Op::Jump
        | Op::JumpI
        | Op::Pc
        | Op::MSize
        | Op::Gas
        | Op::JumpDest
        | Op::TLoad
        | Op::TStore
        | Op::MCopy
        | Op::PushSmall
        | Op::PushWide
        | Op::PushJump
        | Op::PushJumpI
        | Op::Dup
        | Op::Swap
        | Op::Log
        | Op::Create
        | Op::Call
        | Op::CallCode
        | Op::Return
        | Op::DelegateCall
        | Op::Create2
        | Op::StaticCall
        | Op::Revert
        | Op::Invalid
        | Op::SelfDestruct
        | Op::Move
        | Op::Exchange
        | Op::ConstSmall
        | Op::ConstWide
        | Op::Height
        | Op::PushJumpZ
        | Op::PushJumpEq
        | Op::Goto
        | Op::AddI
        | Op::SubI
        | Op::MulI
        | Op::AndI
        | Op::OrI
        | Op::XorI
        | Op::EqI
        | Op::LtI
        | Op::GtI
        | Op::ShlI
        | Op::ShrI
        | Op::MLoadI
        | Op::MStoreI
        | Op::CallDataLoadI
        | Op::SLoadI => return None,
    })
}

/// The EVM's stack limit.
pub(crate) const STACK_LIMIT: usize = 1024;

/// One instruction. The instructions that [`slots`] lists read their operands from stack
/// slots `a` and `b` and write their result to slot `d`, each relative to the stack height,
/// and then move the height by `arg` (signed): as written in `insts`, that is popping and
/// pushing (`a` = -1, `b` = -2); in `fast` the slots are wherever the section's values are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Inst {
    pub(crate) op: Op,
    pub(crate) a: i8,
    pub(crate) b: i8,
    pub(crate) d: i8,
    pub(crate) arg: u32,
}

/// `delta` as an [`Inst`]'s `arg`.
pub(crate) fn signed_arg(delta: i32) -> u32 {
    u32::from_ne_bytes(delta.to_ne_bytes())
}

impl Inst {
    /// `op` on the top of the stack.
    pub(crate) fn new(op: Op, arg: u32) -> Self {
        match slots(op) {
            Some((pops, pushes)) => {
                // At most 2 and 1.
                let narrow = |n: usize| i8::try_from(n).unwrap_or(0);
                let (pops, pushes) = (narrow(pops), narrow(pushes));
                Self {
                    op,
                    a: -1,
                    b: -2,
                    d: -pops,
                    arg: signed_arg(i32::from(pushes - pops)),
                }
            }
            // `JUMP` and a fused `JUMPI` read their target or condition from slot `a`,
            // then move the height by `d`: popping it, unless the translation said otherwise.
            None if matches!(op, Op::Jump | Op::PushJumpI) => Self {
                op,
                a: -1,
                b: 0,
                d: -1,
                arg,
            },
            None => Self {
                op,
                a: 0,
                b: 0,
                d: 0,
                arg,
            },
        }
    }

    /// How far the height moves after an instruction that [`slots`] lists.
    pub(crate) fn delta(self) -> isize {
        i32::from_ne_bytes(self.arg.to_ne_bytes()) as isize
    }
}

/// For instructions that address their operands by slot, how many they read and write;
/// the others pop and push.
pub(crate) fn slots(op: Op) -> Option<(usize, usize)> {
    match op {
        Op::Add
        | Op::Mul
        | Op::Sub
        | Op::Div
        | Op::SDiv
        | Op::Mod
        | Op::SMod
        | Op::Exp
        | Op::SignExtend
        | Op::Lt
        | Op::Gt
        | Op::Slt
        | Op::Sgt
        | Op::Eq
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Byte
        | Op::Shl
        | Op::Shr
        | Op::Sar
        | Op::Keccak256 => Some((2, 1)),
        Op::IsZero
        | Op::Not
        | Op::Clz
        | Op::Balance
        | Op::CallDataLoad
        | Op::ExtCodeSize
        | Op::ExtCodeHash
        | Op::BlockHash
        | Op::BlobHash
        | Op::MLoad
        | Op::SLoad
        | Op::TLoad => Some((1, 1)),
        Op::Address
        | Op::Origin
        | Op::Caller
        | Op::CallValue
        | Op::CallDataSize
        | Op::CodeSize
        | Op::GasPrice
        | Op::ReturnDataSize
        | Op::Coinbase
        | Op::Timestamp
        | Op::Number
        | Op::PrevRandao
        | Op::GasLimit
        | Op::ChainId
        | Op::SelfBalance
        | Op::BaseFee
        | Op::BlobBaseFee
        | Op::Pc
        | Op::MSize
        | Op::Gas => Some((0, 1)),
        Op::MStore | Op::MStore8 | Op::SStore | Op::TStore => Some((2, 0)),
        Op::Stop
        | Op::AddMod
        | Op::MulMod
        | Op::CallDataCopy
        | Op::CodeCopy
        | Op::ExtCodeCopy
        | Op::ReturnDataCopy
        | Op::Pop
        | Op::Jump
        | Op::JumpI
        | Op::JumpDest
        | Op::MCopy
        | Op::PushSmall
        | Op::PushWide
        | Op::PushJump
        | Op::PushJumpI
        | Op::Dup
        | Op::Swap
        | Op::Log
        | Op::Create
        | Op::Call
        | Op::CallCode
        | Op::Return
        | Op::DelegateCall
        | Op::Create2
        | Op::StaticCall
        | Op::Revert
        | Op::Invalid
        | Op::SelfDestruct
        | Op::Move
        | Op::Exchange
        | Op::ConstSmall
        | Op::ConstWide
        | Op::Height
        | Op::PushJumpZ
        | Op::PushJumpEq
        | Op::Goto
        | Op::AddI
        | Op::SubI
        | Op::MulI
        | Op::AndI
        | Op::OrI
        | Op::XorI
        | Op::EqI
        | Op::LtI
        | Op::GtI
        | Op::ShlI
        | Op::ShrI
        | Op::MLoadI
        | Op::MStoreI
        | Op::CallDataLoadI
        | Op::SLoadI => None,
    }
}

/// The stack heights from which the rest of a basic block runs without under- or
/// overflowing: from `need` to `need + span`. The loop checks them where it enters a block,
/// and its stack accesses inside the block then go unchecked.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Heights {
    pub(crate) need: u16,
    pub(crate) span: u16,
}

impl Heights {
    /// No height: the block always under- or overflows somewhere.
    pub(crate) const NEVER: Self = Self {
        need: u16::MAX,
        span: 0,
    };

    pub(crate) fn admit(self, height: usize) -> bool {
        height.wrapping_sub(usize::from(self.need)) <= usize::from(self.span)
    }

    /// As the `arg` of a `JUMPDEST` in the `fast` stream, where a jump to it reads them.
    fn to_arg(self) -> u32 {
        u32::from(self.need) << 16 | u32::from(self.span)
    }

    pub(crate) fn of_arg(arg: u32) -> Self {
        let [n1, n0, s1, s0] = arg.to_be_bytes();
        Self {
            need: u16::from_be_bytes([n1, n0]),
            span: u16::from_be_bytes([s1, s0]),
        }
    }
}

/// Whether `run` stops after `op` and may start again at the next instruction: a call (the
/// frame resumes there), or `INVALID`, an unknown byte or an instruction the fork lacks.
pub(crate) fn leaves_run(op: Op) -> bool {
    matches!(
        op,
        Op::Invalid
            | Op::Create
            | Op::Create2
            | Op::Call
            | Op::CallCode
            | Op::DelegateCall
            | Op::StaticCall
    )
}

/// The lowest and highest height (as `need` and `need + span`) from which `inst` and then
/// what admits `next` run, from those of `next`: one at height `h` leaves `h - pops + pushes`
/// for the next.
fn step_back(inst: Inst, next: Option<(i64, i64)>) -> (i64, i64) {
    let wide = |n: usize| i64::try_from(n).unwrap_or(i64::MAX);
    let (pops, pushes) = effect(inst.op, inst.arg);
    let (pops, net) = (wide(pops), wide(pushes) - wide(pops));
    let (mut need, mut room) = (pops, wide(STACK_LIMIT) - net.max(0));
    if let Some((next_need, next_room)) = next {
        need = need.max(next_need - net);
        room = room.min(next_room - net);
    }
    (need, room)
}

fn narrow((need, room): (i64, i64)) -> Heights {
    match (u16::try_from(need), u16::try_from(room - need)) {
        (Ok(need), Ok(span)) => Heights { need, span },
        (Err(_), _) | (_, Err(_)) => Heights::NEVER,
    }
}

/// For each instruction, the heights the rest of its section runs at, from the last
/// instruction back.
fn block_heights(insts: &[Inst], starts: &FixedBitSet) -> Vec<Heights> {
    let mut out = vec![Heights::NEVER; insts.len()];
    // The next instruction's range, while it is in the same section.
    let mut next: Option<(i64, i64)> = None;
    for (k, &inst) in insts.iter().enumerate().rev() {
        if k + 1 >= starts.len() || starts.contains(k + 1) {
            next = None;
        }
        let range = step_back(inst, next);
        next = Some(range);
        if let Some(slot) = out.get_mut(k) {
            *slot = narrow(range);
        }
    }
    out
}

/// The heights a trace runs at, from the instructions of `insts` it runs, in order.
pub(crate) fn path_heights(insts: &[Inst], path: &[u32]) -> Heights {
    let mut next = None;
    for &k in path.iter().rev() {
        let Some(&inst) = insts.get(k as usize) else {
            return Heights::NEVER;
        };
        next = Some(step_back(inst, next));
    }
    next.map_or(Heights::NEVER, narrow)
}

/// The lowest and highest stack height `op` runs at on its own.
pub(crate) fn heights(op: Op, arg: u32) -> (usize, usize) {
    let (pops, pushes) = effect(op, arg);
    (pops, STACK_LIMIT - pushes.saturating_sub(pops))
}

/// How many items `op` pops, then pushes. Invalid instructions pop nothing here, so
/// they report that rather than an underflow.
fn effect(op: Op, arg: u32) -> (usize, usize) {
    match op {
        Op::Stop
        | Op::JumpDest
        | Op::Invalid
        // Not in `insts`, which is what heights are checked on.
        | Op::Move
        | Op::Exchange
        | Op::ConstSmall
        | Op::ConstWide
        | Op::Height
        | Op::PushJumpZ
        | Op::PushJumpEq
        | Op::Goto
        | Op::AddI
        | Op::SubI
        | Op::MulI
        | Op::AndI
        | Op::OrI
        | Op::XorI
        | Op::EqI
        | Op::LtI
        | Op::GtI
        | Op::ShlI
        | Op::ShrI
        | Op::MLoadI
        | Op::MStoreI
        | Op::CallDataLoadI
        | Op::SLoadI
        => (0, 0),
        Op::Address
        | Op::Origin
        | Op::Caller
        | Op::CallValue
        | Op::CallDataSize
        | Op::CodeSize
        | Op::GasPrice
        | Op::ReturnDataSize
        | Op::Coinbase
        | Op::Timestamp
        | Op::Number
        | Op::PrevRandao
        | Op::GasLimit
        | Op::ChainId
        | Op::SelfBalance
        | Op::BaseFee
        | Op::BlobBaseFee
        | Op::Pc
        | Op::MSize
        | Op::Gas
        | Op::PushSmall
        | Op::PushWide
        // The push runs before the jump pops it again, so it needs the room for one more.
        | Op::PushJump => (0, 1),
        Op::PushJumpI => (1, 2),
        Op::IsZero
        | Op::Not
        | Op::Clz
        | Op::Balance
        | Op::CallDataLoad
        | Op::ExtCodeSize
        | Op::ExtCodeHash
        | Op::BlockHash
        | Op::BlobHash
        | Op::MLoad
        | Op::SLoad
        | Op::TLoad => (1, 1),
        Op::Pop | Op::Jump | Op::SelfDestruct => (1, 0),
        Op::Add
        | Op::Mul
        | Op::Sub
        | Op::Div
        | Op::SDiv
        | Op::Mod
        | Op::SMod
        | Op::Exp
        | Op::SignExtend
        | Op::Lt
        | Op::Gt
        | Op::Slt
        | Op::Sgt
        | Op::Eq
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Byte
        | Op::Shl
        | Op::Shr
        | Op::Sar
        | Op::Keccak256 => (2, 1),
        Op::AddMod | Op::MulMod | Op::Create => (3, 1),
        Op::MStore
        | Op::MStore8
        | Op::SStore
        | Op::JumpI
        | Op::TStore
        | Op::Return
        | Op::Revert => (2, 0),
        Op::CallDataCopy | Op::CodeCopy | Op::ReturnDataCopy | Op::MCopy => (3, 0),
        Op::ExtCodeCopy => (4, 0),
        Op::Log => (2 + arg as usize, 0),
        Op::Dup => (arg as usize, arg as usize + 1),
        Op::Swap => (arg as usize + 1, arg as usize + 1),
        Op::Create2 => (4, 1),
        Op::Call | Op::CallCode => (7, 1),
        Op::DelegateCall | Op::StaticCall => (6, 1),
    }
}

/// A contract's code: its bytes, and its hash and how the loop runs it (`Analysis`), each
/// worked out the first time it is needed. Most code a fuzzer's calls deploy never runs: their states are
/// discarded first (97% on Morpho).
#[derive(Debug)]
pub struct Code {
    bytes: Vec<u8>,
    /// Read for an account's code (`EXTCODEHASH`, coverage) and for what a stepping recorder
    /// follows, so for most initcode and most code that never runs it isn't worked out.
    hash: OnceCell<B256>,
    fork: Hardfork,
    /// Whether the analysis translates it for the `fast` loop.
    translate: bool,
    /// For initcode, only the bytes up to [`reach`]: most of a constructor's code is the
    /// runtime code it returns, which it copies but never runs. A jump past them runs on in
    /// the code analysed whole ([`Code::past`]).
    analysis: OnceCell<Analysis>,
}

/// How the loop runs a [`Code`]: its instructions as they are, which the careful loop runs,
/// and their [`Translation`] once the code has run enough to pay for one.
#[derive(Debug)]
pub(crate) struct Analysis {
    /// Ends with [`PAD`] `STOP`s.
    pub(crate) insts: Vec<Inst>,
    /// Each instruction's byte offset.
    pub(crate) pcs: Vec<u32>,
    pub(crate) consts: Vec<U256>,
    /// Each instruction's static gas, charged by the careful loop before it runs. A fused push
    /// holds its jump's too, and that jump none.
    pub(crate) gas: Vec<u16>,
    /// The instructions that start a section: where `run` can enter the code.
    starts: FixedBitSet,
    /// For each byte offset, the index of the `JUMPDEST` there, or [`NONE`].
    dests: Vec<u32>,
    /// Whether the code may be translated: initcode, which runs once, never is.
    translate: bool,
    /// The jumps the careful loop has run in this code while it had no translation: what
    /// decides when translating it pays (`Config::translate_after`).
    careful_jumps: Cell<u64>,
    translation: OnceCell<Translation>,
}

/// The `fast` stream of a [`Code`] and what the fast loop reads besides `insts`. Built from the
/// [`Analysis`] the first time the code has run enough: translation costs far more than
/// decoding (about 80% of a cold Seaport call, most of it for code the call never runs), and
/// the careful loop runs the code until then.
#[derive(Debug)]
pub(crate) struct Translation {
    /// Read only where a block is entered.
    pub(crate) blocks: Vec<Heights>,
    /// For each `fast` instruction, the static gas of its segment from it on: charged where the
    /// segment is entered (see [`segment_gas`]).
    pub(crate) fast_gas: Vec<u32>,
    /// For each `fast` instruction, the static gas charged ahead for the rest of its segment:
    /// added to the remaining gas, it gives evm2's remaining gas at the instruction.
    pub(crate) fast_rest: Vec<u32>,
    /// Ends with [`PAD`] `STOP`s.
    pub(crate) fast: Vec<Inst>,
    /// Each `fast` instruction's index in `insts`.
    pub(crate) fast_orig: Vec<u32>,
    /// For each instruction of `insts` that starts a section, its index in `fast`, else
    /// [`NONE`].
    pub(crate) fast_of: Vec<u32>,
    /// For each `fast` instruction, the jumps its trace folded before it: counted when the
    /// trace is left anywhere but at a jump, which counts them itself.
    pub(crate) fast_folded: Vec<u8>,
    /// Each `PushJumpEq` of `fast`, by index in order, with the instruction of `insts` its
    /// `EQ` is: where the comparison is reported.
    fast_eqs: Vec<(u32, u32)>,
    /// Each `JUMP` and `JUMPI`, by pc in order, with when the loop reports it.
    jumps: Vec<(u32, JumpRecord)>,
}

/// What the careful loop reads of a [`Translation`]: nothing, since it reads `insts` alone.
pub(crate) static NO_TRANSLATION: Translation = Translation {
    blocks: Vec::new(),
    fast_gas: Vec::new(),
    fast_rest: Vec::new(),
    fast: Vec::new(),
    fast_orig: Vec::new(),
    fast_of: Vec::new(),
    fast_folded: Vec::new(),
    fast_eqs: Vec::new(),
    jumps: Vec::new(),
};

/// When the loop reports a `JUMP`, or a `JUMPI` that jumps, to
/// [`Recorder::jump`](crate::Recorder::jump): only when it runs the jump itself. A jump whose
/// target is known when the code is loaded runs as a jump to that instruction, unreported:
/// one whose target is pushed right before it, and one a section's translation finds pushed
/// earlier, or a trace follows (see `crate::fast`). The same jump can run either way,
/// since the careful copy of a section and each trace through it are translated apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JumpRecord {
    Never,
    Sometimes,
    Always,
}

/// Whether `op`, before a jump, runs it: the jump after it is stepped over.
fn runs_next_jump(op: Op) -> bool {
    matches!(
        op,
        Op::PushJump | Op::PushJumpI | Op::PushJumpZ | Op::PushJumpEq
    )
}

/// Each jump of `insts`, by pc, and when the loop reports it, from the instructions that run
/// it in either stream.
fn jump_records(insts: &[Inst], pcs: &[u32], fast: &crate::fast::Fast) -> Vec<(u32, JumpRecord)> {
    let words = insts.len().div_ceil(64);
    let (mut reported, mut unreported) = (vec![0u64; words], vec![0u64; words]);
    let set = |bits: &mut [u64], k: usize| {
        if let Some(word) = bits.get_mut(k / 64) {
            *word |= 1 << (k % 64);
        }
    };
    let get = |bits: &[u64], k: usize| {
        bits.get(k / 64)
            .is_some_and(|word| word >> (k % 64) & 1 == 1)
    };
    let is_jump = |k: usize| {
        insts
            .get(k)
            .is_some_and(|inst| matches!(inst.op, Op::Jump | Op::JumpI))
    };
    let mut before = Op::Stop;
    for (k, inst) in insts.iter().enumerate() {
        if is_jump(k) {
            set(
                if runs_next_jump(before) {
                    &mut unreported
                } else {
                    &mut reported
                },
                k,
            );
        }
        before = inst.op;
    }
    before = Op::Stop;
    for (inst, &orig) in fast.insts.iter().zip(&fast.orig) {
        if matches!(inst.op, Op::Jump | Op::JumpI) {
            let bits = if runs_next_jump(before) {
                &mut unreported
            } else {
                &mut reported
            };
            set(bits, orig as usize);
        }
        before = inst.op;
    }
    // A trace's path holds the instructions it ran, so a `JUMP` it goes on past is one it
    // followed; one it runs itself ends it, and it follows no `JUMPI`.
    for (_, path) in &fast.traces {
        for pair in path.windows(2) {
            if let &[k, _] = pair
                && insts
                    .get(k as usize)
                    .is_some_and(|inst| inst.op == Op::Jump)
            {
                set(&mut unreported, k as usize);
            }
        }
    }
    (0..insts.len())
        .filter(|&k| is_jump(k))
        .map(|k| {
            let record = match (get(&reported, k), get(&unreported, k)) {
                (true, true) => JumpRecord::Sometimes,
                (true, false) => JumpRecord::Always,
                (false, true | false) => JumpRecord::Never,
            };
            (pcs.get(k).copied().unwrap_or(NONE), record)
        })
        .collect()
}

pub(crate) fn index(i: usize) -> u32 {
    // Code is capped far below 4 GiB (EIP-170, and the memory limit for init code).
    u32::try_from(i).unwrap_or(NONE)
}

/// The instruction `op` is, for `fork`; pushes are lowered by the caller.
fn lower(op: &Opcode, fork: Hardfork) -> (Op, u32) {
    if let Some((added, byte)) = op.added()
        && added > fork
    {
        return (Op::Invalid, u32::from(byte));
    }
    let plain = |op| (op, 0);
    match op {
        Opcode::Stop => plain(Op::Stop),
        Opcode::Add => plain(Op::Add),
        Opcode::Mul => plain(Op::Mul),
        Opcode::Sub => plain(Op::Sub),
        Opcode::Div => plain(Op::Div),
        Opcode::SDiv => plain(Op::SDiv),
        Opcode::Mod => plain(Op::Mod),
        Opcode::SMod => plain(Op::SMod),
        Opcode::AddMod => plain(Op::AddMod),
        Opcode::MulMod => plain(Op::MulMod),
        Opcode::Exp => plain(Op::Exp),
        Opcode::SignExtend => plain(Op::SignExtend),
        Opcode::Lt => plain(Op::Lt),
        Opcode::Gt => plain(Op::Gt),
        Opcode::Slt => plain(Op::Slt),
        Opcode::Sgt => plain(Op::Sgt),
        Opcode::Eq => plain(Op::Eq),
        Opcode::IsZero => plain(Op::IsZero),
        Opcode::And => plain(Op::And),
        Opcode::Or => plain(Op::Or),
        Opcode::Xor => plain(Op::Xor),
        Opcode::Not => plain(Op::Not),
        Opcode::Byte => plain(Op::Byte),
        Opcode::Shl => plain(Op::Shl),
        Opcode::Shr => plain(Op::Shr),
        Opcode::Sar => plain(Op::Sar),
        Opcode::Clz => plain(Op::Clz),
        Opcode::Keccak256 => plain(Op::Keccak256),
        Opcode::Address => plain(Op::Address),
        Opcode::Balance => plain(Op::Balance),
        Opcode::Origin => plain(Op::Origin),
        Opcode::Caller => plain(Op::Caller),
        Opcode::CallValue => plain(Op::CallValue),
        Opcode::CallDataLoad => plain(Op::CallDataLoad),
        Opcode::CallDataSize => plain(Op::CallDataSize),
        Opcode::CallDataCopy => plain(Op::CallDataCopy),
        Opcode::CodeSize => plain(Op::CodeSize),
        Opcode::CodeCopy => plain(Op::CodeCopy),
        Opcode::GasPrice => plain(Op::GasPrice),
        Opcode::ExtCodeSize => plain(Op::ExtCodeSize),
        Opcode::ExtCodeCopy => plain(Op::ExtCodeCopy),
        Opcode::ReturnDataSize => plain(Op::ReturnDataSize),
        Opcode::ReturnDataCopy => plain(Op::ReturnDataCopy),
        Opcode::ExtCodeHash => plain(Op::ExtCodeHash),
        Opcode::BlockHash => plain(Op::BlockHash),
        Opcode::Coinbase => plain(Op::Coinbase),
        Opcode::Timestamp => plain(Op::Timestamp),
        Opcode::Number => plain(Op::Number),
        Opcode::PrevRandao => plain(Op::PrevRandao),
        Opcode::GasLimit => plain(Op::GasLimit),
        Opcode::ChainId => plain(Op::ChainId),
        Opcode::SelfBalance => plain(Op::SelfBalance),
        Opcode::BaseFee => plain(Op::BaseFee),
        Opcode::BlobHash => plain(Op::BlobHash),
        Opcode::BlobBaseFee => plain(Op::BlobBaseFee),
        Opcode::Pop => plain(Op::Pop),
        Opcode::MLoad => plain(Op::MLoad),
        Opcode::MStore => plain(Op::MStore),
        Opcode::MStore8 => plain(Op::MStore8),
        Opcode::SLoad => plain(Op::SLoad),
        Opcode::SStore => plain(Op::SStore),
        Opcode::Jump => plain(Op::Jump),
        Opcode::JumpI => plain(Op::JumpI),
        Opcode::Pc => plain(Op::Pc),
        Opcode::MSize => plain(Op::MSize),
        Opcode::Gas => plain(Op::Gas),
        Opcode::JumpDest => plain(Op::JumpDest),
        Opcode::TLoad => plain(Op::TLoad),
        Opcode::TStore => plain(Op::TStore),
        Opcode::MCopy => plain(Op::MCopy),
        // Lowered by `Analysis::build`, which owns the constant pool.
        Opcode::Push { size: _, value: _ } => plain(Op::PushWide),
        Opcode::Dup(depth) => (Op::Dup, index(depth.get())),
        Opcode::Swap(depth) => (Op::Swap, index(depth.get())),
        Opcode::Log { topics } => (Op::Log, u32::from(*topics)),
        Opcode::Create => plain(Op::Create),
        Opcode::Call => plain(Op::Call),
        Opcode::CallCode => plain(Op::CallCode),
        Opcode::Return => plain(Op::Return),
        Opcode::DelegateCall => plain(Op::DelegateCall),
        Opcode::Create2 => plain(Op::Create2),
        Opcode::StaticCall => plain(Op::StaticCall),
        Opcode::Revert => plain(Op::Revert),
        Opcode::Invalid => (Op::Invalid, 0xfe),
        Opcode::SelfDestruct => plain(Op::SelfDestruct),
        Opcode::Unknown(byte) => (Op::Invalid, u32::from(*byte)),
    }
}

/// The gas `op` costs before it runs in `fork`: evm2's static table (`OpcodeConfig::static_gas`).
/// What depends on operands or state is charged by the instruction.
fn static_gas(op: &Opcode, fork: Hardfork) -> u16 {
    match op {
        Opcode::Stop
        | Opcode::SStore
        | Opcode::Create
        | Opcode::Return
        | Opcode::Create2
        | Opcode::Revert
        | Opcode::Invalid
        | Opcode::Unknown(_) => 0,
        Opcode::JumpDest => 1,
        Opcode::Address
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
        | Opcode::BaseFee
        | Opcode::BlobBaseFee
        | Opcode::Pop
        | Opcode::Pc
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::Push { size: 0, value: _ } => 2,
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
        | Opcode::Byte
        | Opcode::Shl
        | Opcode::Shr
        | Opcode::Sar
        | Opcode::CallDataLoad
        | Opcode::CallDataCopy
        | Opcode::CodeCopy
        | Opcode::ReturnDataCopy
        | Opcode::BlobHash
        | Opcode::MLoad
        | Opcode::MStore
        | Opcode::MStore8
        | Opcode::MCopy
        | Opcode::Push { size: _, value: _ }
        | Opcode::Dup(_)
        | Opcode::Swap(_) => 3,
        Opcode::Mul
        | Opcode::Div
        | Opcode::SDiv
        | Opcode::Mod
        | Opcode::SMod
        | Opcode::SignExtend
        | Opcode::Clz
        | Opcode::SelfBalance => 5,
        Opcode::AddMod | Opcode::MulMod | Opcode::Jump => 8,
        Opcode::Exp | Opcode::JumpI => 10,
        Opcode::BlockHash => 20,
        Opcode::Keccak256 => 30,
        Opcode::Balance => access(fork, 20, 400, 700),
        Opcode::ExtCodeSize | Opcode::ExtCodeCopy => access(fork, 20, 700, 700),
        Opcode::ExtCodeHash => access(fork, 0, 400, 700),
        Opcode::SLoad => access(fork, 50, 200, 800),
        Opcode::Call | Opcode::CallCode | Opcode::DelegateCall | Opcode::StaticCall => {
            access(fork, 40, 700, 700)
        }
        Opcode::TLoad | Opcode::TStore => 100,
        Opcode::Log { topics: _ } => 375,
        Opcode::SelfDestruct => {
            if fork >= Hardfork::TangerineWhistle {
                5000
            } else {
                0
            }
        }
    }
}

/// The static gas of an instruction that reads an account or slot: from Berlin a warm read
/// (EIP-2929), the cold part charged by the instruction; before it the same each time, at
/// Frontier's price, then Tangerine Whistle's (EIP-150) and Istanbul's (EIP-1884).
fn access(fork: Hardfork, frontier: u16, tangerine: u16, istanbul: u16) -> u16 {
    if fork >= Hardfork::Berlin {
        100
    } else if fork >= Hardfork::Istanbul {
        istanbul
    } else if fork >= Hardfork::TangerineWhistle {
        tangerine
    } else {
        frontier
    }
}

/// The static gas of a fused `PUSH; JUMP` or `PUSH; JUMPI` that belongs to the jump: the push's
/// is the rest. `None` for any other instruction.
pub(crate) fn jump_gas(op: Op) -> Option<i64> {
    match op {
        Op::PushJump => Some(8),
        Op::PushJumpI => Some(10),
        Op::Stop
        | Op::Add
        | Op::Mul
        | Op::Sub
        | Op::Div
        | Op::SDiv
        | Op::Mod
        | Op::SMod
        | Op::AddMod
        | Op::MulMod
        | Op::Exp
        | Op::SignExtend
        | Op::Lt
        | Op::Gt
        | Op::Slt
        | Op::Sgt
        | Op::Eq
        | Op::IsZero
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Byte
        | Op::Shl
        | Op::Shr
        | Op::Sar
        | Op::Clz
        | Op::Keccak256
        | Op::Address
        | Op::Balance
        | Op::Origin
        | Op::Caller
        | Op::CallValue
        | Op::CallDataLoad
        | Op::CallDataSize
        | Op::CallDataCopy
        | Op::CodeSize
        | Op::CodeCopy
        | Op::GasPrice
        | Op::ExtCodeSize
        | Op::ExtCodeCopy
        | Op::ReturnDataSize
        | Op::ReturnDataCopy
        | Op::ExtCodeHash
        | Op::BlockHash
        | Op::Coinbase
        | Op::Timestamp
        | Op::Number
        | Op::PrevRandao
        | Op::GasLimit
        | Op::ChainId
        | Op::SelfBalance
        | Op::BaseFee
        | Op::BlobHash
        | Op::BlobBaseFee
        | Op::Pop
        | Op::MLoad
        | Op::MStore
        | Op::MStore8
        | Op::SLoad
        | Op::SStore
        | Op::Jump
        | Op::JumpI
        | Op::Pc
        | Op::MSize
        | Op::Gas
        | Op::JumpDest
        | Op::TLoad
        | Op::TStore
        | Op::MCopy
        | Op::PushSmall
        | Op::PushWide
        | Op::Dup
        | Op::Swap
        | Op::Log
        | Op::Create
        | Op::Call
        | Op::CallCode
        | Op::Return
        | Op::DelegateCall
        | Op::Create2
        | Op::StaticCall
        | Op::Revert
        | Op::Invalid
        | Op::SelfDestruct
        | Op::Move
        | Op::Exchange
        | Op::ConstSmall
        | Op::ConstWide
        | Op::Height
        | Op::PushJumpZ
        | Op::PushJumpEq
        | Op::Goto
        | Op::AddI
        | Op::SubI
        | Op::MulI
        | Op::AndI
        | Op::OrI
        | Op::XorI
        | Op::EqI
        | Op::LtI
        | Op::GtI
        | Op::ShlI
        | Op::ShrI
        | Op::MLoadI
        | Op::MStoreI
        | Op::CallDataLoadI
        | Op::SLoadI => None,
    }
}

/// Whether the `fast` instruction `op` ends the run of instructions its segment's gas was charged
/// for: what runs after it is charged where it goes on (a jump target, a branch's fall-through,
/// the next `run`), or nothing runs after it.
fn ends_segment(op: Op) -> bool {
    match op {
        Op::Stop
        | Op::Return
        | Op::Revert
        | Op::Invalid
        | Op::SelfDestruct
        | Op::Create
        | Op::Create2
        | Op::Call
        | Op::CallCode
        | Op::DelegateCall
        | Op::StaticCall
        | Op::Jump
        | Op::JumpI
        | Op::PushJump
        | Op::PushJumpI
        | Op::PushJumpZ
        | Op::PushJumpEq => true,
        Op::Add
        | Op::Mul
        | Op::Sub
        | Op::Div
        | Op::SDiv
        | Op::Mod
        | Op::SMod
        | Op::AddMod
        | Op::MulMod
        | Op::Exp
        | Op::SignExtend
        | Op::Lt
        | Op::Gt
        | Op::Slt
        | Op::Sgt
        | Op::Eq
        | Op::IsZero
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Byte
        | Op::Shl
        | Op::Shr
        | Op::Sar
        | Op::Clz
        | Op::Keccak256
        | Op::Address
        | Op::Balance
        | Op::Origin
        | Op::Caller
        | Op::CallValue
        | Op::CallDataLoad
        | Op::CallDataSize
        | Op::CallDataCopy
        | Op::CodeSize
        | Op::CodeCopy
        | Op::GasPrice
        | Op::ExtCodeSize
        | Op::ExtCodeCopy
        | Op::ReturnDataSize
        | Op::ReturnDataCopy
        | Op::ExtCodeHash
        | Op::BlockHash
        | Op::Coinbase
        | Op::Timestamp
        | Op::Number
        | Op::PrevRandao
        | Op::GasLimit
        | Op::ChainId
        | Op::SelfBalance
        | Op::BaseFee
        | Op::BlobHash
        | Op::BlobBaseFee
        | Op::Pop
        | Op::MLoad
        | Op::MStore
        | Op::MStore8
        | Op::SLoad
        | Op::SStore
        | Op::Pc
        | Op::MSize
        | Op::Gas
        | Op::JumpDest
        | Op::TLoad
        | Op::TStore
        | Op::MCopy
        | Op::PushSmall
        | Op::PushWide
        | Op::Dup
        | Op::Swap
        | Op::Log
        | Op::Move
        | Op::Exchange
        | Op::ConstSmall
        | Op::ConstWide
        | Op::Height
        | Op::Goto
        | Op::AddI
        | Op::SubI
        | Op::MulI
        | Op::AndI
        | Op::OrI
        | Op::XorI
        | Op::EqI
        | Op::LtI
        | Op::GtI
        | Op::ShlI
        | Op::ShrI
        | Op::MLoadI
        | Op::MStoreI
        | Op::CallDataLoadI
        | Op::SLoadI => false,
    }
}

/// For each `fast` instruction, the static gas of the segment from it on (charged where a
/// segment is entered) and of the part after it (charged ahead of it, and given back where an
/// instruction needs evm2's remaining gas). A segment runs on through `Goto`s and ends at an
/// instruction [`ends_segment`] or before a `JUMPDEST`, which charges its own. Of an
/// instruction's `attached` gas, `trailing` is for instructions after it.
fn segment_gas(fast: &[Inst], attached: &[u32], trailing: &[u32]) -> (Vec<u32>, Vec<u32>) {
    let n = fast.len();
    let (mut total, mut rest) = (vec![0u32; n], vec![0u32; n]);
    let mut done = vec![false; n];
    let next = |p: usize| -> Option<usize> {
        let inst = fast.get(p)?;
        if ends_segment(inst.op) {
            return None;
        }
        let to = if inst.op == Op::Goto {
            (inst.arg & TARGET) as usize
        } else {
            p + 1
        };
        fast.get(to)
            .filter(|next| next.op != Op::JumpDest)
            .map(|_| to)
    };
    let mut chain = Vec::new();
    for p in 0..n {
        if done.get(p).copied().unwrap_or(true) {
            continue;
        }
        chain.clear();
        let mut q = p;
        // A chain only moves to later sections (`Goto`s go to a fall-through), so it ends.
        let after = loop {
            chain.push(q);
            match next(q) {
                Some(r) if done.get(r).copied().unwrap_or(true) => {
                    break total.get(r).copied().unwrap_or(0);
                }
                Some(r) if chain.len() <= n => q = r,
                None | Some(_) => break 0,
            }
        };
        let mut acc = after;
        for &q in chain.iter().rev() {
            if let (Some(r), Some(t), Some(d)) =
                (rest.get_mut(q), total.get_mut(q), done.get_mut(q))
            {
                *r = acc.saturating_add(trailing.get(q).copied().unwrap_or(0));
                acc = acc.saturating_add(attached.get(q).copied().unwrap_or(0));
                *t = acc;
                *d = true;
            }
        }
    }
    (total, rest)
}

impl Code {
    pub fn new(bytes: &[u8], fork: Hardfork) -> Self {
        Self::unanalysed(bytes, fork, true)
    }

    /// Code that a create runs once, as initcode: left untranslated, so it runs in the
    /// careful copy alone, since translating it costs more than its one run gains.
    pub fn initcode(bytes: &[u8], fork: Hardfork) -> Self {
        Self::unanalysed(bytes, fork, false)
    }

    fn unanalysed(bytes: &[u8], fork: Hardfork, translate: bool) -> Self {
        Self {
            bytes: bytes.to_vec(),
            hash: OnceCell::new(),
            fork,
            translate,
            analysis: OnceCell::new(),
        }
    }

    /// When the loop reports the jump at `pc`; `None` if no `JUMP` or `JUMPI` is there.
    /// While the code has no translation, only the careful loop has run it.
    pub fn jump_record(&self, pc: u32) -> Option<JumpRecord> {
        let analysis = self.analysis();
        if let Some(translation) = analysis.translation.get() {
            let jumps = &translation.jumps;
            let at = jumps.binary_search_by_key(&pc, |&(at, _)| at).ok()?;
            return jumps.get(at).map(|&(_, record)| record);
        }
        let k = analysis.pcs.binary_search(&pc).ok()?;
        let inst = analysis.insts.get(k)?;
        matches!(inst.op, Op::Jump | Op::JumpI).then(|| {
            let before = k.checked_sub(1).and_then(|b| analysis.insts.get(b));
            if before.is_some_and(|before| runs_next_jump(before.op)) {
                JumpRecord::Never
            } else {
                JumpRecord::Always
            }
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn hash(&self) -> B256 {
        *self.hash.get_or_init(|| keccak256(&self.bytes))
    }

    /// The bytes its buffers hold on the heap, by capacity: what a state that keeps the code
    /// alive costs for it. Its analysis counts once it runs.
    pub fn heap_bytes(&self) -> usize {
        heap(&self.bytes) + self.analysis.get().map_or(0, Analysis::heap_bytes)
    }

    /// Whether it has run, and so holds its analysis.
    pub(crate) fn is_analysed(&self) -> bool {
        self.analysis.get().is_some()
    }

    /// The same code as it was before it ran, without its analysis.
    pub(crate) fn unrun(&self) -> Self {
        Self {
            bytes: self.bytes.clone(),
            hash: self.hash.clone(),
            fork: self.fork,
            translate: self.translate,
            analysis: OnceCell::new(),
        }
    }

    /// How the loop runs it, worked out on the first call.
    pub(crate) fn analysis(&self) -> &Analysis {
        self.analysis.get_or_init(|| self.analyse())
    }

    /// Its first analysis: initcode's up to [`reach`], other code's whole. Out of line, so the
    /// loops that call [`Code::analysis`] carry none of it.
    #[cold]
    #[inline(never)]
    fn analyse(&self) -> Analysis {
        let covered = if self.translate {
            self.bytes.len()
        } else {
            reach(&self.bytes)
        };
        Analysis::build(&self.bytes, covered, self.fork, self.translate)
    }

    /// For a jump to `target` past the part of it analysed first: the code analysed whole,
    /// whose instructions are numbered as in the first analysis, and the `JUMPDEST` there the
    /// jump continues at. `None` when the analysis covers `target`, or no `JUMPDEST` is there.
    #[cold]
    #[inline(never)]
    pub(crate) fn past(&self, target: U256) -> Option<(Self, u32)> {
        let first = self.analysis.get()?;
        let at = usize::try_from(target).ok()?;
        if at < first.dests.len() || at >= self.bytes.len() {
            return None;
        }
        let whole = Analysis::build(&self.bytes, self.bytes.len(), self.fork, self.translate);
        let to = whole.dest(target);
        (to != NONE).then(|| {
            let code = Self {
                bytes: self.bytes.clone(),
                hash: self.hash.clone(),
                fork: self.fork,
                translate: self.translate,
                analysis: OnceCell::from(whole),
            };
            (code, to)
        })
    }

    /// Its translation, built now, for a test to change what the fast loop will run.
    #[cfg(test)]
    pub(crate) fn translation_mut(&mut self) -> &mut Translation {
        self.analysis().translated_now();
        self.analysis
            .get_mut()
            .and_then(|analysis| analysis.translation.get_mut())
            .unwrap_or_else(|| unreachable!("just translated"))
    }
}

impl Analysis {
    /// The analysis of `bytes[..covered]`, cut after an instruction that ends a block, so its
    /// instructions are the first ones of the whole code's.
    fn build(bytes: &[u8], covered: usize, fork: Hardfork, translate: bool) -> Self {
        let past = |at: usize| (covered..bytes.len()).contains(&at);
        let bytes = bytes.get(..covered).unwrap_or(bytes);
        let table = table(fork);
        let mut count = 0;
        let mut pc = 0;
        while let Some(&byte) = bytes.get(pc) {
            count += 1;
            pc += 1 + usize::from(entry(table, byte).width);
        }
        let mut insts: Vec<Inst> = Vec::with_capacity(count + PAD);
        let mut pcs: Vec<u32> = Vec::with_capacity(count);
        let mut gas: Vec<u16> = Vec::with_capacity(count);
        let mut starts = FixedBitSet::with_capacity(count);
        let mut dests = vec![NONE; bytes.len()];
        let mut consts = Vec::new();
        // The fused pushes, whose `arg` holds the pushed offset until `dests` is complete.
        let mut fused = Vec::new();
        let (mut pc, mut start) = (0, true);
        while let Some(&byte) = bytes.get(pc) {
            let entry = entry(table, byte);
            let k = insts.len();
            if start || byte == JUMPDEST {
                starts.insert(k);
            }
            start = entry.ends;
            if byte == JUMPDEST
                && let Some(dest) = dests.get_mut(pc)
            {
                *dest = index(k);
            }
            let width = usize::from(entry.width);
            let inst = if entry.inst.op == Op::PushWide {
                let mut word = [0u8; 32];
                let data = bytes.get(pc + 1..).unwrap_or_default();
                let data = data.get(..width).unwrap_or(data);
                if let Some(slot) = word.get_mut(32 - width..32 - width + data.len()) {
                    slot.copy_from_slice(data);
                }
                let value = U256::from_be_bytes(word);
                if let Ok(small) = u32::try_from(value) {
                    Inst::new(Op::PushSmall, small)
                } else {
                    consts.push(value);
                    Inst::new(Op::PushWide, index(consts.len() - 1))
                }
            } else {
                entry.inst
            };
            // A push right before a jump runs it, unless it jumps past the analysed part: that
            // goes through the loop's `JUMP`, which analyses the rest.
            let fuses = if inst.op == Op::Jump {
                Some(Op::PushJump)
            } else if inst.op == Op::JumpI {
                Some(Op::PushJumpI)
            } else {
                None
            };
            if let Some(fused_op) = fuses
                && let Some(push) = k.checked_sub(1).and_then(|p| insts.get_mut(p))
                && matches!(push.op, Op::PushSmall | Op::PushWide)
            {
                // A wide push is no offset in the code.
                let target = if push.op == Op::PushSmall {
                    push.arg
                } else {
                    NONE
                };
                if !past(target as usize) {
                    if push.op == Op::PushWide {
                        consts.pop();
                    }
                    *push = Inst::new(fused_op, target);
                    fused.push(k - 1);
                    // The fused push charges its jump's gas too, since it runs the jump and
                    // steps over it.
                    if let Some(charged) = gas.last_mut() {
                        *charged += entry.gas;
                    }
                    insts.push(inst);
                    gas.push(0);
                    pcs.push(index(pc));
                    pc += 1 + width;
                    continue;
                }
            }
            insts.push(inst);
            gas.push(entry.gas);
            pcs.push(index(pc));
            pc += 1 + width;
        }
        for &k in &fused {
            if let Some(push) = insts.get_mut(k) {
                push.arg = dests.get(push.arg as usize).copied().unwrap_or(NONE);
            }
        }
        // Last, so that nothing above sees the padding.
        insts.extend(std::iter::repeat_n(Inst::new(Op::Stop, 0), PAD));
        Self {
            insts,
            pcs,
            consts,
            gas,
            starts,
            dests,
            translate,
            careful_jumps: Cell::new(0),
            translation: OnceCell::new(),
        }
    }

    /// Its translation, if it has one, or once the careful loop has run `per_inst` jumps
    /// in it for each of its instructions (0: the first time it is asked for).
    #[inline]
    pub(crate) fn translation(&self, per_inst: u32) -> Option<&Translation> {
        if let Some(translation) = self.translation.get() {
            return Some(translation);
        }
        let budget = u64::from(per_inst).saturating_mul(self.insts.len() as u64);
        (self.translate && self.careful_jumps.get() >= budget).then(|| self.translated())
    }

    /// Counts a jump the careful loop ran: whether it is the one that makes the code worth
    /// translating, after which it has its translation.
    #[inline]
    pub(crate) fn careful_jump(&self, per_inst: u32) -> bool {
        if self.translation.get().is_some() {
            return false;
        }
        let jumps = self.careful_jumps.get() + 1;
        self.careful_jumps.set(jumps);
        jumps >= u64::from(per_inst).saturating_mul(self.insts.len() as u64)
            && self.translation(per_inst).is_some()
    }

    /// Translates the code. Out of line, so the loops carry none of it.
    #[cold]
    #[inline(never)]
    fn translated(&self) -> &Translation {
        self.translation.get_or_init(|| Translation::build(self))
    }

    /// Its translation, built now if it has none, for a test to read.
    #[cfg(test)]
    pub(crate) fn translated_now(&self) -> &Translation {
        self.translated()
    }

    /// The instruction a jump to byte offset `target` continues at.
    pub(crate) fn dest(&self, target: U256) -> u32 {
        usize::try_from(target)
            .ok()
            .and_then(|at| self.dests.get(at).copied())
            .unwrap_or(NONE)
    }

    /// The bytes its buffers hold on the heap, by capacity.
    fn heap_bytes(&self) -> usize {
        heap(&self.insts)
            + heap(&self.pcs)
            + heap(&self.consts)
            + heap(&self.gas)
            + size_of_val(self.starts.as_slice())
            + heap(&self.dests)
            + self.translation.get().map_or(0, Translation::heap_bytes)
    }
}

impl Translation {
    fn build(analysis: &Analysis) -> Self {
        let Analysis {
            insts,
            gas,
            starts,
            dests,
            pcs,
            ..
        } = analysis;
        let insts = insts
            .get(..insts.len().saturating_sub(PAD))
            .unwrap_or(insts);
        let mut blocks = block_heights(insts, starts);
        let fits = |fast: &crate::fast::Fast| fast.insts.len() < TARGET as usize;
        let mut fast = crate::fast::translate(insts, gas, starts, dests, true);
        if !fits(&fast) {
            fast = crate::fast::translate(insts, gas, starts, dests, false);
        }
        if !fits(&fast) {
            // Too long to address: everything runs in the careful copy.
            fast.of.fill(NONE);
        }
        // A trace's section is entered with the heights of the whole trace.
        for (start, path) in &fast.traces {
            if let Some(heights) = blocks.get_mut(*start) {
                *heights = path_heights(insts, path);
            }
        }
        for (inst, &orig) in fast.insts.iter_mut().zip(&fast.orig) {
            if inst.op == Op::JumpDest {
                let heights = blocks.get(orig as usize).copied();
                inst.arg = heights.unwrap_or(Heights::NEVER).to_arg();
            }
        }
        debug_assert!(
            dests.iter().filter(|&&d| d != NONE).all(|&d| {
                let at = fast.of.get(d as usize).copied().unwrap_or(NONE);
                fast.insts
                    .get(at as usize)
                    .is_some_and(|inst| inst.op == Op::JumpDest)
            }),
            "a jump goes on past its target, so every target must be a JUMPDEST in `fast`"
        );
        let (fast_gas, fast_rest) = segment_gas(&fast.insts, &fast.gas, &fast.after);
        let jumps = jump_records(insts, pcs, &fast);
        let mut fast_insts = fast.insts;
        fast_insts.extend(std::iter::repeat_n(Inst::new(Op::Stop, 0), PAD));
        Self {
            blocks,
            fast_gas,
            fast_rest,
            fast: fast_insts,
            fast_orig: fast.orig,
            fast_of: fast.of,
            fast_folded: fast.folded,
            fast_eqs: fast.eqs,
            jumps,
        }
    }

    /// The instruction of `insts` the `EQ` that the `PushJumpEq` at `fast` index `i` stands
    /// for is.
    pub(crate) fn fused_eq(&self, i: usize) -> Option<usize> {
        let at = self
            .fast_eqs
            .binary_search_by_key(&index(i), |&(at, _)| at)
            .ok()?;
        self.fast_eqs.get(at).map(|&(_, eq)| eq as usize)
    }

    /// The bytes its buffers hold on the heap, by capacity.
    fn heap_bytes(&self) -> usize {
        heap(&self.blocks)
            + heap(&self.fast_gas)
            + heap(&self.fast_rest)
            + heap(&self.fast)
            + heap(&self.fast_orig)
            + heap(&self.fast_of)
            + heap(&self.fast_folded)
            + heap(&self.fast_eqs)
            + heap(&self.jumps)
    }
}

/// How many of initcode's bytes to analyse first: up to the end of the first instruction that
/// ends a block (a halt or `JUMP`) after everything a run reaches by falling through and by
/// jumping to pushed constants that are `JUMPDEST` bytes. A jump elsewhere past it makes
/// [`Code::past`] analyse the rest, so this decides only how much is analysed, never what runs.
fn reach(bytes: &[u8]) -> usize {
    const JUMPDEST: u8 = 0x5b;
    let ends = |op: u8| matches!(op, 0x00 | 0x56 | 0xf3 | 0xfd | 0xfe | 0xff);
    let width = |op: u8| match op {
        0x60..=0x7f => usize::from(op - 0x5f),
        _ => 0,
    };
    let mut walked = FixedBitSet::with_capacity(bytes.len());
    let mut todo = vec![0];
    let mut far = 0;
    while let Some(start) = todo.pop() {
        let mut pc = start;
        while let Some(&op) = bytes.get(pc) {
            if walked.put(pc) {
                break;
            }
            let next = pc + 1 + width(op);
            if let Some(pushed) = bytes.get(pc + 1..next.min(bytes.len()))
                && pushed.len() <= size_of::<usize>()
                && let Some(at) = pushed.iter().try_fold(0usize, |acc, &b| {
                    acc.checked_mul(256).map(|acc| acc | usize::from(b))
                })
                && bytes.get(at) == Some(&JUMPDEST)
                && !walked.contains(at)
            {
                todo.push(at);
            }
            far = far.max(next);
            if ends(op) {
                break;
            }
            pc = next;
        }
    }
    let mut pc = 0;
    while let Some(&op) = bytes.get(pc) {
        let next = pc + 1 + width(op);
        if ends(op) && next >= far {
            return next;
        }
        pc = next;
    }
    bytes.len()
}

const JUMPDEST: u8 = 0x5b;

/// What [`Analysis::build`] reads off an opcode byte.
#[derive(Clone, Copy)]
struct Entry {
    /// The lowered instruction; [`Op::PushWide`] for a push, lowered by the builder.
    inst: Inst,
    /// Its static gas, 0 where the fork lacks it.
    gas: u16,
    /// The push's data bytes, 0 for any other instruction.
    width: u8,
    /// Whether a section starts at the next instruction: after a halt, a jump, or one that
    /// [`leaves_run`]. A `JUMPDEST` starts one too.
    ends: bool,
}

/// The entries for `fork`, one per opcode byte, from the engine's decoding of that byte alone.
fn table(fork: Hardfork) -> &'static [Entry; 256] {
    static TABLES: LazyLock<[[Entry; 256]; Hardfork::ALL.len()]> = LazyLock::new(|| {
        Hardfork::ALL.map(|fork| {
            std::array::from_fn(|byte| {
                let byte = u8::try_from(byte).unwrap_or(0xfe);
                let program = Program::decode(&[byte]);
                let opcode = program
                    .instrs()
                    .first()
                    .map_or(Opcode::Invalid, |instr| instr.op.clone());
                let (op, arg) = lower(&opcode, fork);
                let width = if let Opcode::Push { size, value: _ } = opcode {
                    size
                } else {
                    0
                };
                let halts = matches!(
                    opcode,
                    Opcode::Stop
                        | Opcode::Return
                        | Opcode::Revert
                        | Opcode::Invalid
                        | Opcode::Unknown(_)
                        | Opcode::SelfDestruct
                        | Opcode::Jump
                        | Opcode::JumpI
                );
                Entry {
                    inst: Inst::new(op, arg),
                    gas: if op == Op::Invalid {
                        0
                    } else {
                        static_gas(&opcode, fork)
                    },
                    width,
                    ends: halts || leaves_run(op),
                }
            })
        })
    });
    TABLES
        .get(fork as usize)
        .unwrap_or_else(|| unreachable!("a table for every fork"))
}

/// The entry for `byte`; a byte always has one.
fn entry(table: &[Entry; 256], byte: u8) -> Entry {
    table
        .get(usize::from(byte))
        .copied()
        .unwrap_or_else(|| unreachable!("256 entries"))
}

/// The bytes `buffer` holds on the heap, by capacity.
pub(crate) fn heap<T>(buffer: &Vec<T>) -> usize {
    buffer.capacity() * size_of::<T>()
}

#[cfg(test)]
mod tests {
    use ouroboros_evm::Blocks;
    use proptest::prelude::*;

    use super::*;

    /// PUSH1 4 JUMP | INVALID | 4: JUMPDEST STOP | INVALID | 7: PUSH1 0x80 JUMPDEST STOP, the
    /// last part the runtime code a constructor returns.
    const CONSTRUCTOR: [u8; 11] = [
        0x60, 4, 0x56, 0xfe, 0x5b, 0x00, 0xfe, 0x60, 0x80, 0x5b, 0x00,
    ];

    #[test]
    fn reach_covers_what_falls_through_and_pushed_jumpdests_up_to_a_block_end() {
        assert_eq!(reach(&[]), 0);
        assert_eq!(reach(&CONSTRUCTOR), 6);
        // No instruction ends a block: all of it.
        assert_eq!(reach(&[0x60, 1, 0x60, 2]), 4);
        // A push cut short by the end of the code.
        assert_eq!(reach(&[0x7f, 1]), 2);
        // PUSH1 4 JUMP | 3: PUSH1 0x5b STOP: the pushed 4 is a 0x5b byte inside push data,
        // walked from there to the STOP; the cut is after the true STOP.
        assert_eq!(reach(&[0x60, 4, 0x56, 0x60, 0x5b, 0x00, 0xfe]), 6);
        // JUMPDEST PUSH1 0 JUMP: a loop back to code already walked.
        assert_eq!(reach(&[0x5b, 0x60, 0, 0x56, 0xfe]), 4);
    }

    #[test]
    fn initcode_is_analysed_up_to_its_reach_and_whole_for_a_jump_past_it() {
        let deployed = Code::new(&CONSTRUCTOR, Hardfork::Osaka);
        assert_eq!(deployed.analysis().dests.len(), CONSTRUCTOR.len());
        let init = Code::initcode(&CONSTRUCTOR, Hardfork::Osaka);
        // Before any analysis there is nothing to go past.
        assert!(init.past(U256::from(9)).is_none());
        assert_eq!(init.analysis().dests.len(), 6);
        // Covered, past the code, or past the cut at no `JUMPDEST`.
        for target in [4, CONSTRUCTOR.len(), 8] {
            assert!(init.past(U256::from(target)).is_none(), "{target}");
        }
        // The `JUMPDEST` at byte 9 is instruction 7, as in the whole code.
        let (whole, to) = init.past(U256::from(9)).unwrap();
        assert_eq!(to, 7);
        assert_eq!(to, deployed.analysis().dest(U256::from(9)));
        assert_eq!(whole.bytes(), init.bytes());
        assert_eq!(whole.hash(), keccak256(CONSTRUCTOR));
        assert_eq!(init.hash(), keccak256(CONSTRUCTOR));
        assert_eq!(whole.analysis().dests.len(), CONSTRUCTOR.len());
        let built = Analysis::build(&CONSTRUCTOR, CONSTRUCTOR.len(), Hardfork::Osaka, false);
        assert_eq!(whole.analysis().insts, built.insts);
    }

    /// The analysis's first columns as `ouroboros_evm::Program` and `Blocks` give them, the way
    /// the builder made them before it read bytes off [`table`]: instructions, constants, gas,
    /// `JUMPDEST` indices, byte offsets, and where sections start.
    struct Reference {
        insts: Vec<Inst>,
        consts: Vec<U256>,
        gas: Vec<u16>,
        dests: Vec<u32>,
        pcs: Vec<u32>,
        starts: Vec<bool>,
    }

    fn reference(bytes: &[u8], covered: usize, fork: Hardfork) -> Reference {
        let past = |at: usize| (covered..bytes.len()).contains(&at);
        let bytes = bytes.get(..covered).unwrap_or(bytes);
        let program = Program::decode(bytes);
        let instrs = program.instrs();
        let mut dests = vec![NONE; bytes.len()];
        for (i, instr) in instrs.iter().enumerate() {
            if instr.op == Opcode::JumpDest {
                dests[instr.pc.get()] = index(i);
            }
        }
        let (mut consts, mut insts) = (Vec::new(), Vec::new());
        for (i, instr) in instrs.iter().enumerate() {
            let (op, arg) = lower(&instr.op, fork);
            let inst = if let Opcode::Push { size: _, value } = &instr.op
                && op == Op::PushWide
            {
                let next = instrs
                    .get(i + 1)
                    .map(|next| &next.op)
                    .filter(|_| !usize::try_from(*value).is_ok_and(past));
                let target = || {
                    usize::try_from(*value)
                        .ok()
                        .and_then(|at| dests.get(at).copied())
                        .unwrap_or(NONE)
                };
                if next == Some(&Opcode::Jump) {
                    Inst::new(Op::PushJump, target())
                } else if next == Some(&Opcode::JumpI) {
                    Inst::new(Op::PushJumpI, target())
                } else if let Ok(small) = u32::try_from(*value) {
                    Inst::new(Op::PushSmall, small)
                } else {
                    consts.push(*value);
                    Inst::new(Op::PushWide, index(consts.len() - 1))
                }
            } else {
                Inst::new(op, arg)
            };
            insts.push(inst);
        }
        let mut gas: Vec<u16> = instrs
            .iter()
            .zip(&insts)
            .map(|(instr, inst)| {
                if inst.op == Op::Invalid {
                    0
                } else {
                    static_gas(&instr.op, fork)
                }
            })
            .collect();
        for k in 0..insts.len() {
            if jump_gas(insts[k].op).is_some() {
                let jump = gas[k + 1];
                gas[k + 1] = 0;
                gas[k] += jump;
            }
        }
        let blocks = Blocks::new(&program);
        let mut starts = vec![false; insts.len()];
        for b in 0..blocks.len() {
            if let Some(first) = blocks.instrs(index(b)).next() {
                starts[first] = true;
            }
        }
        for (k, inst) in insts.iter().enumerate() {
            if leaves_run(inst.op) && k + 1 < starts.len() {
                starts[k + 1] = true;
            }
        }
        let pcs = instrs.iter().map(|instr| index(instr.pc.get())).collect();
        Reference {
            insts,
            consts,
            gas,
            dests,
            pcs,
            starts,
        }
    }

    /// Bytes rich in what decoding and fusion turn on: pushes, jumps, `JUMPDEST`s, calls, and
    /// a push cut short at the end.
    fn code() -> impl Strategy<Value = Vec<u8>> {
        let byte = prop_oneof![
            3 => any::<u8>(),
            2 => prop::sample::select(vec![0x5b, 0x56, 0x57, 0x60, 0x61, 0x5f, 0x00, 0xf1, 0xf3, 0x5c, 0x1e]),
            1 => 0u8..12,
        ];
        prop::collection::vec(byte, 0..200)
    }

    fn fork() -> impl Strategy<Value = Hardfork> {
        prop::sample::select(vec![
            Hardfork::Berlin,
            Hardfork::London,
            Hardfork::Paris,
            Hardfork::Shanghai,
            Hardfork::Cancun,
            Hardfork::Prague,
            Hardfork::Osaka,
        ])
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]

        #[test]
        fn the_one_pass_analysis_decodes_as_the_engine_does(bytes in code(), fork in fork(), cut in any::<bool>()) {
            let covered = if cut { reach(&bytes) } else { bytes.len() };
            let built = Analysis::build(&bytes, covered, fork, false);
            let expected = reference(&bytes, covered, fork);
            let n = expected.insts.len();
            prop_assert_eq!(&built.insts[..n], &expected.insts[..]);
            prop_assert_eq!(built.insts.len(), n + PAD);
            prop_assert_eq!(&built.consts, &expected.consts);
            prop_assert_eq!(&built.gas, &expected.gas);
            prop_assert_eq!(&built.dests, &expected.dests);
            prop_assert_eq!(&built.pcs, &expected.pcs);
            let starts: Vec<usize> = (0..n).filter(|&k| expected.starts.get(k).copied().unwrap_or(false)).collect();
            prop_assert_eq!(built.starts.ones().collect::<Vec<_>>(), starts);
        }
    }
}
