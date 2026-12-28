//! Shadow exact arithmetic (experimental): beside a concrete run, each word carries the
//! exact rational error of the value the code computed, `exact - computed`, where exact is
//! the arithmetic the code writes without its rounding. A division or right shift floors,
//! and its shadow keeps the fraction it dropped; additions, subtractions and products carry
//! their operands' errors exactly, so dividing before multiplying shows as the large error
//! it is. Wraps aren't errors here: the 2^256 a wrap drops is `--unchecked-wraps`'s to judge,
//! and leaving it out keeps the shadow meaningful through code that wraps on purpose.
//!
//! Code rounds up by arithmetic the opcodes can't tell from the math it rounds, so the
//! shadow reads the common idioms as rounding: `d - 1` added before a division by `d`;
//! `(x - 1) / d + 1`, which Balancer's `divUp` writes; a 0 or 1 that a comparison computed
//! added to a value, as Solady's `mulDivUp` does. A 512-bit `mulDiv`, as Uniswap's `FullMath` and Solady's `fullMulDiv` write it, computes its
//! quotient through a modular inverse whose steps wrap, which the shadow can't follow; but
//! each takes `mulmod(a, b, d)` for its remainder and then runs straight to the quotient, so
//! the shadow keeps the exact `a * b / d` of the last such `MULMOD` for the next
//! [`QUOTIENT_STEPS`] instructions, and each result among them equal to its floor or its
//! ceiling is that quotient: the last of them is the one returned, and the others are
//! temporaries the `mulDiv` drops. The ceiling is for `if (mulmod(a, b, d) > 0) result++`,
//! which rounds up through a branch.
//!
//! Errors flow through the stack, memory words written and read at the same offset,
//! storage, a call's arguments and its return data. A word that reaches anything else (a
//! byte write, a copy from code, a hash) starts exact again.

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256};
use ouroboros_arith::Rat;
use ouroboros_concrete::{Cmp, Executing, Recorder};
use ouroboros_evm::Opcode;

/// The most bits an error's numerator and denominator keep together before it is rounded
/// to a multiple of `2^-ROUNDED_BITS`: each division of a Newton loop multiplies the
/// denominators, and their GCDs would take nearly all of the run.
const MAX_BITS: u64 = 384;

/// What an error past [`MAX_BITS`] keeps of its fraction: far below what a verdict shows,
/// 18 decimal places, which is about 60 bits.
const ROUNDED_BITS: u32 = 128;

/// The bytes of `PUSH0` and `PUSH32`, and every push between.
const PUSH0: u8 = 0x5f;
const PUSH32: u8 = 0x7f;

/// What the shadow knows of one word.
#[derive(Clone, Debug, Default)]
struct Word {
    /// `exact - computed`.
    error: Rat,
    /// Pushed by the code: a value computed from literals alone isn't one, as a test that
    /// pins its inputs computes everything from literals.
    literal: bool,
    /// The 0 or 1 of a comparison or `ISZERO`: added to a value, it rounds it up.
    flag: bool,
    /// The constants added to it, less those subtracted: `d - 1` before a division by `d`
    /// rounds the quotient up.
    added: Option<U256>,
    /// Whether 1 was subtracted from it: `(x - 1) / d + 1` rounds `x / d` up.
    less_one: bool,
    /// A quotient of a value less one by `d`: `1 / d`, which its exact value gains when a
    /// `+ 1` completes `(x - 1) / d + 1`.
    raised: Option<Rat>,
}

/// An instruction run, waiting for the step after it to show its result.
#[derive(Debug)]
struct Pending {
    op: Opcode,
    /// The operands, the stack's top first.
    values: Vec<U256>,
    shadows: Vec<Word>,
    pushes: usize,
}

/// How many instructions after a `MULMOD` its quotient can be found: a 512-bit `mulDiv`
/// computes it within about 100 from its remainder's, and a ceiling's increment, through
/// the checked-arithmetic helper Solidity calls, in fewer.
const QUOTIENT_STEPS: u32 = 256;

/// The last `mulmod(a, b, d)` of a frame: `a * b / d` exactly, its floor and its ceiling,
/// and how many more instructions may compute it.
#[derive(Debug)]
struct Quotient {
    exact: Rat,
    floor: Rat,
    ceiling: Rat,
    steps: u32,
}

/// One call frame's shadows.
#[derive(Debug, Default)]
struct Frame {
    stack: Vec<Word>,
    /// By the offset a word was written at.
    memory: BTreeMap<U256, Word>,
    /// The words of the frame's calldata, by offset: its caller's arguments.
    calldata: BTreeMap<U256, Word>,
    /// The words of the last call's return data, by offset.
    returndata: BTreeMap<U256, Word>,
    /// The words this frame returns, by offset, once it runs `RETURN`.
    returning: BTreeMap<U256, Word>,
    pending: Option<Pending>,
    quotient: Option<Quotient>,
}

/// The [`Recorder`] that keeps the shadows of a run.
#[derive(Debug, Default)]
pub(crate) struct ShadowRecorder {
    frames: Vec<Frame>,
    storage: BTreeMap<(Address, U256), Word>,
    transient: BTreeMap<(Address, U256), Word>,
    /// The arguments of the call about to start a frame, by offset.
    arguments: BTreeMap<U256, Word>,
    /// What the run's outermost frame returned, by offset.
    returned: BTreeMap<U256, Word>,
    /// How many times the shadow stack lost step with the stack and started exact again,
    /// over every run since the recorder was made.
    pub(crate) lost: usize,
}

impl ShadowRecorder {
    /// Forgets the last run, as a new transaction starts; [`ShadowRecorder::lost`] goes on
    /// counting.
    pub(crate) fn reset(&mut self) {
        *self = Self {
            lost: self.lost,
            ..Self::default()
        };
    }

    /// The error of the word at byte `offset` of what the run's transaction returned, if
    /// it returned one there.
    pub(crate) fn returned_error(&self, offset: usize) -> Option<&Rat> {
        self.returned
            .get(&U256::from(offset))
            .map(|word| &word.error)
    }
}

impl Recorder for ShadowRecorder {
    const ON: bool = true;
    const COMPARE: bool = false;
    const STEP: bool = true;

    fn branch(&mut self, _: Address, _: u32, _: bool) {}

    fn storage(&mut self, _: Address, _: U256, _: bool) {}

    fn hash(&mut self, _: Address, _: &[u8], _: U256) {}

    fn enter(&mut self, _: Address) {
        let calldata = std::mem::take(&mut self.arguments);
        self.frames.push(Frame {
            calldata,
            ..Frame::default()
        });
    }

    fn enter_init(&mut self, _: Address) {
        self.arguments.clear();
        self.frames.push(Frame::default());
    }

    fn exit(&mut self, success: bool) {
        let Some(frame) = self.frames.pop() else {
            return;
        };
        let returning = if success {
            frame.returning
        } else {
            BTreeMap::new()
        };
        match self.frames.last_mut() {
            Some(caller) => caller.returndata = returning,
            None => self.returned = returning,
        }
    }

    fn jump(&mut self, _: Address, _: u32, _: u32) {}

    fn sstore(&mut self, _: Address, _: u32, _: U256, _: U256, _: U256) {}

    fn compare(&mut self, _: Option<(Address, u32)>, _: Cmp, _: U256, _: U256) {}

    fn step(&mut self, at: &Executing<'_>) {
        let Self {
            frames,
            storage,
            transient,
            arguments,
            lost,
            ..
        } = self;
        let Some(frame) = frames.last_mut() else {
            return;
        };
        if let Some(pending) = frame.pending.take() {
            settle(frame, pending, at, storage, transient);
        }
        if let Some(quotient) = &mut frame.quotient {
            quotient.steps -= 1;
            if quotient.steps == 0 {
                frame.quotient = None;
            }
        }
        if at.fused {
            frame.stack.pop();
        }
        if frame.stack.len() != at.stack.len() {
            *lost += 1;
            frame.stack = vec![Word::default(); at.stack.len()];
        }
        let Some(&byte) = usize::try_from(at.pc).ok().and_then(|pc| at.code.get(pc)) else {
            return;
        };
        let op = Opcode::from_byte(byte);
        // `from_byte` leaves pushes to the decoder, which reads their immediates.
        if (PUSH0..=PUSH32).contains(&byte) {
            frame.stack.push(Word {
                literal: true,
                ..Word::default()
            });
        } else if let Opcode::Dup(depth) = op {
            let copy = frame
                .stack
                .len()
                .checked_sub(depth.get())
                .and_then(|at| frame.stack.get(at))
                .cloned()
                .unwrap_or_default();
            frame.stack.push(copy);
        } else if let Opcode::Swap(depth) = op {
            let top = frame.stack.len().saturating_sub(1);
            if let Some(other) = top.checked_sub(depth.get()) {
                frame.stack.swap(top, other);
            }
        } else if op == Opcode::Pop {
            frame.stack.pop();
        } else {
            let (pops, pushes) = op.stack_io();
            let pops = if at.fused {
                pops.saturating_sub(1)
            } else {
                pops
            };
            let values: Vec<U256> = at.stack.iter().rev().take(pops).copied().collect();
            let shadows: Vec<Word> = (0..pops)
                .map(|_| frame.stack.pop().unwrap_or_default())
                .collect();
            issue(
                frame, &op, &values, &shadows, at.address, storage, transient, arguments,
            );
            frame.pending = Some(Pending {
                op,
                values,
                shadows,
                pushes,
            });
        }
    }
}

/// What an instruction does to memory, storage and the next call's arguments as it runs.
#[expect(
    clippy::too_many_arguments,
    reason = "the frame's and the run's maps, borrowed apart"
)]
fn issue(
    frame: &mut Frame,
    op: &Opcode,
    values: &[U256],
    shadows: &[Word],
    address: Address,
    storage: &mut BTreeMap<(Address, U256), Word>,
    transient: &mut BTreeMap<(Address, U256), Word>,
    arguments: &mut BTreeMap<U256, Word>,
) {
    let value = |at: usize| values.get(at).copied().unwrap_or_default();
    let shadow = |at: usize| shadows.get(at).cloned().unwrap_or_default();
    match op {
        Opcode::MStore => {
            clear(&mut frame.memory, value(0), U256::from(32u8));
            frame.memory.insert(value(0), shadow(1));
        }
        Opcode::MStore8 => clear(&mut frame.memory, value(0), U256::from(1u8)),
        Opcode::CallDataCopy | Opcode::CodeCopy => {
            clear(&mut frame.memory, value(0), value(2));
        }
        Opcode::ExtCodeCopy => clear(&mut frame.memory, value(1), value(3)),
        Opcode::ReturnDataCopy => {
            let copied = within(&frame.returndata, value(1), value(2));
            clear(&mut frame.memory, value(0), value(2));
            for (offset, word) in copied {
                frame.memory.insert(value(0).wrapping_add(offset), word);
            }
        }
        Opcode::MCopy => {
            let copied = within(&frame.memory, value(1), value(2));
            clear(&mut frame.memory, value(0), value(2));
            for (offset, word) in copied {
                frame.memory.insert(value(0).wrapping_add(offset), word);
            }
        }
        Opcode::SStore => {
            storage.insert((address, value(0)), shadow(1));
        }
        Opcode::TStore => {
            transient.insert((address, value(0)), shadow(1));
        }
        Opcode::Return => frame.returning = within(&frame.memory, value(0), value(1)),
        Opcode::Call | Opcode::CallCode => {
            *arguments = within(&frame.memory, value(3), value(4));
        }
        Opcode::DelegateCall | Opcode::StaticCall => {
            *arguments = within(&frame.memory, value(2), value(3));
        }
        Opcode::Create | Opcode::Create2 => arguments.clear(),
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
        | Opcode::CodeSize
        | Opcode::GasPrice
        | Opcode::ExtCodeSize
        | Opcode::ReturnDataSize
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
        | Opcode::SLoad
        | Opcode::Jump
        | Opcode::JumpI
        | Opcode::Pc
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::JumpDest
        | Opcode::TLoad
        | Opcode::Push { .. }
        | Opcode::Dup(_)
        | Opcode::Swap(_)
        | Opcode::Log { .. }
        | Opcode::Revert
        | Opcode::Invalid
        | Opcode::SelfDestruct
        | Opcode::Unknown(_) => {}
    }
}

/// Pushes the shadow of `pending`'s result, which `at`'s stack now holds on top.
fn settle(
    frame: &mut Frame,
    pending: Pending,
    at: &Executing<'_>,
    storage: &BTreeMap<(Address, U256), Word>,
    transient: &BTreeMap<(Address, U256), Word>,
) {
    let Pending {
        op,
        values,
        shadows,
        pushes,
    } = pending;
    // A call's return data lands in the caller's memory, where the call asked for it.
    let (out, size) = if matches!(op, Opcode::Call | Opcode::CallCode) {
        (values.get(5), values.get(6))
    } else if matches!(op, Opcode::DelegateCall | Opcode::StaticCall) {
        (values.get(4), values.get(5))
    } else {
        (None, None)
    };
    if let (Some(&out), Some(&size)) = (out, size) {
        let returned = within(&frame.returndata, U256::ZERO, size);
        clear(&mut frame.memory, out, size);
        for (offset, word) in returned {
            frame.memory.insert(out.wrapping_add(offset), word);
        }
    }
    if pushes != 1 {
        return;
    }
    let result = at.stack.last().copied().unwrap_or_default();
    let mut word = result_word(
        &op, &values, &shadows, result, frame, at.address, storage, transient,
    );
    if op == Opcode::MulMod {
        frame.quotient = mulmod_quotient(&values, &shadows);
    } else if matches!(op, Opcode::Mul | Opcode::Div | Opcode::Add | Opcode::Or)
        && let Some(quotient) = &frame.quotient
        && let computed = unsigned(result)
        && (computed == quotient.floor || computed == quotient.ceiling)
    {
        word = Word {
            error: bounded(&quotient.exact - &computed),
            ..Word::default()
        };
    }
    frame.stack.push(word);
}

/// The shadow of `op`'s `result` from its operands `values` and their `shadows`.
#[expect(
    clippy::too_many_arguments,
    reason = "the operands and the maps a load reads"
)]
fn result_word(
    op: &Opcode,
    values: &[U256],
    shadows: &[Word],
    result: U256,
    frame: &Frame,
    address: Address,
    storage: &BTreeMap<(Address, U256), Word>,
    transient: &BTreeMap<(Address, U256), Word>,
) -> Word {
    let value = |at: usize| values.get(at).copied().unwrap_or_default();
    let shadow = |at: usize| shadows.get(at).cloned().unwrap_or_default();
    let error = |at: usize| error_of(shadows, at);
    let exact = |error: Rat| Word {
        error: bounded(error),
        ..Word::default()
    };
    match op {
        Opcode::Add => {
            let (a, b) = (shadow(0), shadow(1));
            // `+ 1` after `(x - 1) / d` rounds `x / d` up, and so does a comparison's 0 or
            // 1 added to a value: the sum's exact value is the other operand's. A floored
            // quotient plus a plain 1 is arithmetic, not rounding: `FullMath` computes
            // `2^256 / twos` as `-twos / twos + 1`.
            let one = |y: &Word, y_value: U256| y.literal && y_value == U256::from(1u8);
            let error = match (&a.raised, &b.raised) {
                (Some(raised), _) if one(&b, value(1)) => &(&a.error - &Rat::int(1)) + raised,
                (_, Some(raised)) if one(&a, value(0)) => &(&b.error - &Rat::int(1)) + raised,
                (Some(_) | None, Some(_) | None) if b.flag => &a.error - &unsigned(value(1)),
                (Some(_) | None, Some(_) | None) if a.flag => &b.error - &unsigned(value(0)),
                (Some(_) | None, Some(_) | None) => &a.error + &b.error,
            };
            let accumulated =
                |x: &Word, constant: U256| x.added.unwrap_or_default().checked_add(constant);
            let added = match (a.literal, b.literal) {
                (false, true) => accumulated(&a, value(1)),
                (true, false) => accumulated(&b, value(0)),
                (true, true) | (false, false) => None,
            };
            Word {
                added,
                ..exact(error)
            }
        }
        Opcode::Sub => {
            let (a, b) = (shadow(0), shadow(1));
            let subtracted = !a.literal && b.literal;
            Word {
                less_one: subtracted && value(1) == U256::from(1u8),
                added: a
                    .added
                    .filter(|_| subtracted)
                    .and_then(|added| added.checked_sub(value(1))),
                ..exact(&a.error - &b.error)
            }
        }
        Opcode::Mul => {
            let (a, b) = (signed(value(0)), signed(value(1)));
            let (ea, eb) = (error(0), error(1));
            exact(&(&(&a * &eb) + &(&b * &ea)) + &(&ea * &eb))
        }
        Opcode::Div => {
            let (n, d) = (shadow(0), shadow(1));
            let mut numerator = &unsigned(value(0)) + &n.error;
            let denominator = &unsigned(value(1)) + &d.error;
            // `(x + d - 1) / d` rounds `x / d` up: the quotient's exact value is `x / d`.
            let rounds_up =
                value(1) > U256::from(1u8) && n.added == Some(value(1) - U256::from(1u8));
            if rounds_up {
                numerator = &numerator - &unsigned(value(1) - U256::from(1u8));
            }
            let raised = (n.less_one && !rounds_up && !denominator.is_zero())
                .then(|| &Rat::int(1) / &denominator);
            Word {
                raised,
                ..exact(quotient_error(&numerator, &denominator, &unsigned(result)))
            }
        }
        Opcode::SDiv => exact(quotient_error(
            &(&signed(value(0)) + &error(0)),
            &(&signed(value(1)) + &error(1)),
            &signed(result),
        )),
        Opcode::Mod => {
            let times = if value(1).is_zero() {
                U256::ZERO
            } else {
                value(0) / value(1)
            };
            exact(&error(0) - &(&unsigned(times) * &error(1)))
        }
        Opcode::Shr | Opcode::Sar | Opcode::Shl => {
            let Ok(shift) = u32::try_from(value(0)) else {
                return exact(Rat::default());
            };
            if shift >= 256 {
                return exact(Rat::default());
            }
            let scale = Rat::pow2(shift);
            if matches!(op, Opcode::Shl) {
                exact(&error(1) * &scale)
            } else if matches!(op, Opcode::Shr) {
                exact(&(&(&unsigned(value(1)) + &error(1)) / &scale) - &unsigned(result))
            } else {
                exact(&(&(&signed(value(1)) + &error(1)) / &scale) - &signed(result))
            }
        }
        Opcode::Exp => {
            let (base, power) = (value(0), value(1));
            let base_error = error(0);
            match u32::try_from(power) {
                Ok(power) if power <= 64 && !base_error.is_zero() => {
                    let real = &signed(base) + &base_error;
                    let (mut exact_power, mut computed) = (Rat::int(1), Rat::int(1));
                    for _ in 0..power {
                        exact_power = &exact_power * &real;
                        computed = &computed * &signed(base);
                    }
                    exact(&exact_power - &computed)
                }
                Ok(_) | Err(_) => exact(Rat::default()),
            }
        }
        Opcode::Lt | Opcode::Gt | Opcode::Slt | Opcode::Sgt | Opcode::Eq | Opcode::IsZero => Word {
            flag: true,
            ..exact(Rat::default())
        },
        // A mask or extension that leaves a value as it was keeps its error.
        Opcode::And | Opcode::Or | Opcode::Xor => {
            let kept = (0..2).find(|&at| value(at) == result && !error(at).is_zero());
            exact(kept.map_or_else(Rat::default, error))
        }
        Opcode::SignExtend => exact(if value(1) == result {
            error(1)
        } else {
            Rat::default()
        }),
        Opcode::MLoad => frame.memory.get(&value(0)).cloned().unwrap_or_default(),
        Opcode::CallDataLoad => frame.calldata.get(&value(0)).cloned().unwrap_or_default(),
        Opcode::SLoad => storage
            .get(&(address, value(0)))
            .cloned()
            .unwrap_or_default(),
        Opcode::TLoad => transient
            .get(&(address, value(0)))
            .cloned()
            .unwrap_or_default(),
        Opcode::Stop
        | Opcode::SMod
        | Opcode::AddMod
        | Opcode::MulMod
        | Opcode::Not
        | Opcode::Byte
        | Opcode::Clz
        | Opcode::Keccak256
        | Opcode::Address
        | Opcode::Balance
        | Opcode::Origin
        | Opcode::Caller
        | Opcode::CallValue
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
        | Opcode::MStore
        | Opcode::MStore8
        | Opcode::SStore
        | Opcode::Jump
        | Opcode::JumpI
        | Opcode::Pc
        | Opcode::MSize
        | Opcode::Gas
        | Opcode::JumpDest
        | Opcode::TStore
        | Opcode::MCopy
        | Opcode::Push { .. }
        | Opcode::Dup(_)
        | Opcode::Swap(_)
        | Opcode::Log { .. }
        | Opcode::Create
        | Opcode::Call
        | Opcode::CallCode
        | Opcode::Return
        | Opcode::DelegateCall
        | Opcode::Create2
        | Opcode::StaticCall
        | Opcode::Revert
        | Opcode::Invalid
        | Opcode::SelfDestruct
        | Opcode::Unknown(_) => Word::default(),
    }
}

/// The quotient of a `MULMOD`'s operands, for one with a denominator other than 0 and
/// `2^256 - 1`, the modulus a 512-bit product's high word is taken with.
fn mulmod_quotient(values: &[U256], shadows: &[Word]) -> Option<Quotient> {
    let [a, b, d] = values else {
        return None;
    };
    if d.is_zero() || *d == U256::MAX {
        return None;
    }
    let error = |at: usize| error_of(shadows, at);
    let computed = &(&unsigned(*a) * &unsigned(*b)) / &unsigned(*d);
    let (floor, ceiling) = (computed.floor(), computed.ceil());
    let denominator = &unsigned(*d) + &error(2);
    if denominator.is_zero() {
        return None;
    }
    let exact = &(&(&unsigned(*a) + &error(0)) * &(&unsigned(*b) + &error(1))) / &denominator;
    Some(Quotient {
        exact,
        floor,
        ceiling,
        steps: QUOTIENT_STEPS,
    })
}

/// `numerator / denominator - computed`, or 0 for a zero denominator.
fn quotient_error(numerator: &Rat, denominator: &Rat, computed: &Rat) -> Rat {
    if denominator.is_zero() {
        return Rat::default();
    }
    &(numerator / denominator) - computed
}

/// The error of operand `at`, the stack's top first; 0 for one the shadow doesn't have.
fn error_of(shadows: &[Word], at: usize) -> Rat {
    shadows
        .get(at)
        .map_or_else(Rat::default, |word| word.error.clone())
}

/// `error`, rounded toward 0 to a multiple of `2^-ROUNDED_BITS` past [`MAX_BITS`], but
/// never to 0: an error, however small, keeps its sign, which is the verdict's "never
/// above" or "never below", and never reaches the integer past it.
fn bounded(error: Rat) -> Rat {
    if error.bits() <= MAX_BITS {
        return error;
    }
    let scale = Rat::pow2(ROUNDED_BITS);
    let scaled = &error * &scale;
    let rounded = if scaled.is_negative() {
        scaled.ceil().min(Rat::int(-1))
    } else {
        scaled.floor().max(Rat::int(1))
    };
    &rounded / &scale
}

/// `word` as an unsigned number.
fn unsigned(word: U256) -> Rat {
    Rat::from_u256(&word)
}

/// `word` as a two's complement number.
fn signed(word: U256) -> Rat {
    if word.bit(255) {
        &unsigned(word) - &Rat::pow2(256)
    } else {
        unsigned(word)
    }
}

/// The words of `map` from `offset` for `size` bytes, by their offset from `offset`.
fn within(map: &BTreeMap<U256, Word>, offset: U256, size: U256) -> BTreeMap<U256, Word> {
    let end = offset.saturating_add(size);
    map.range(offset..end)
        .filter(|&(&at, _)| at.saturating_add(U256::from(32u8)) <= end)
        .map(|(&at, word)| (at - offset, word.clone()))
        .collect()
}

/// Forgets the words of `map` that the `size` bytes from `offset` overlap.
fn clear(map: &mut BTreeMap<U256, Word>, offset: U256, size: U256) {
    if size.is_zero() {
        return;
    }
    let from = offset.saturating_sub(U256::from(31u8));
    let end = offset.saturating_add(size);
    let overlapping: Vec<U256> = map.range(from..end).map(|(&at, _)| at).collect();
    for at in overlapping {
        map.remove(&at);
    }
}
