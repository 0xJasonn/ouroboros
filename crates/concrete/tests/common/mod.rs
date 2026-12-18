//! What the comparisons with evm2 and the symbolic engine share: their results in the
//! concrete interpreter's terms, and an inspector recording what `Record` records.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256};
use evm2::interpreter::{InstrStop, Interpreter, Message, MessageResult};
use evm2::{BaseEvmTypes, Inspector, TxResult};
use ouroboros_concrete::{Event, Halt, JumpRecord, Log, Record, World, Write};
use ouroboros_evm::{Halt as E, ReturnData, Storage, StuckReason};
use ouroboros_expr::ExprPool;

/// Merges what evm2 doesn't tell apart: which invalid byte it hit.
pub(crate) fn comparable(halt: Halt) -> Halt {
    match halt {
        Halt::InvalidOpcode(_) => Halt::InvalidOpcode(0),
        other @ (Halt::Stop
        | Halt::Return(_)
        | Halt::Revert(_)
        | Halt::OutOfGas
        | Halt::InvalidJump
        | Halt::StackUnderflow
        | Halt::StackOverflow
        | Halt::MemoryLimit
        | Halt::StateChangeInStaticCall
        | Halt::ReturnDataOutOfBounds
        | Halt::PrecompileFailed
        | Halt::InitCodeSizeLimit
        | Halt::CreateCollision
        | Halt::InvalidDeployedCode) => other,
    }
}

/// What `Record` records, seen by an inspector before each instruction and dropped again if
/// the instruction runs out of gas (the interpreter records an instruction once its gas is
/// paid), plus whether a call ran out of gas.
#[derive(Default)]
pub(crate) struct Oracle {
    pub(crate) record: Record,
    /// The lengths of the record's lists before the instruction running now.
    before: (usize, usize, usize, usize),
    /// Per call in progress, innermost last: whether its frame has run an instruction, and
    /// so recorded its `Enter`.
    frames: Vec<bool>,
    /// A call ran out of the gas it was given: the gasless engine runs it further.
    pub(crate) call_out_of_gas: bool,
    /// The most memory any frame grew to: past the interpreter's cap, which evm2 isn't given,
    /// a frame halts there that evm2 runs on.
    pub(crate) largest_memory: usize,
}

impl Oracle {
    fn frame_end(&mut self, stop: InstrStop) {
        self.call_out_of_gas |= stop.is_out_of_gas();
        // Only a frame that ran code started one in the interpreter's record.
        if self.frames.pop().is_some_and(|ran| ran) {
            self.record.trace.push(Event::Exit {
                success: stop.is_success(),
            });
        }
    }
}

impl Inspector<BaseEvmTypes> for Oracle {
    fn call(
        &mut self,
        _: &mut Interpreter<'_, '_, BaseEvmTypes>,
        _: &mut Message<BaseEvmTypes>,
    ) -> Option<MessageResult<BaseEvmTypes>> {
        self.frames.push(false);
        None
    }

    fn call_end(
        &mut self,
        _: &mut Interpreter<'_, '_, BaseEvmTypes>,
        _: &Message<BaseEvmTypes>,
        result: &mut MessageResult<BaseEvmTypes>,
    ) {
        self.frame_end(result.stop);
    }

    fn create(
        &mut self,
        _: &mut Interpreter<'_, '_, BaseEvmTypes>,
        _: &mut Message<BaseEvmTypes>,
    ) -> Option<MessageResult<BaseEvmTypes>> {
        self.frames.push(false);
        None
    }

    /// After the code deposit, so a failed deposit is the create's result.
    fn create_end(
        &mut self,
        _: &mut Interpreter<'_, '_, BaseEvmTypes>,
        _: &Message<BaseEvmTypes>,
        result: &mut MessageResult<BaseEvmTypes>,
    ) {
        self.frame_end(result.stop);
    }

    fn step_end(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        self.largest_memory = self.largest_memory.max(interp.memory().len());
        if interp.result().is_err_and(InstrStop::is_out_of_gas) {
            let (storage, hashes, trace, writes) = self.before;
            self.record.storage.truncate(storage);
            self.record.hashes.truncate(hashes);
            self.record.trace.truncate(trace);
            self.record.writes.truncate(writes);
        }
    }

    fn step(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        let message = interp.message();
        let (target, code, create) = (
            message.destination,
            message.code_address,
            message.kind.is_create(),
        );
        if self.frames.is_empty() {
            self.frames.push(false);
        }
        if let Some(ran) = self.frames.last_mut()
            && !*ran
        {
            *ran = true;
            self.record.trace.push(if create {
                Event::EnterInit(target)
            } else {
                Event::Enter(code)
            });
        }
        let opcode = interp.opcode();
        self.before = (
            self.record.storage.len(),
            self.record.hashes.len(),
            self.record.trace.len(),
            self.record.writes.len(),
        );
        let pc = u32::try_from(interp.pc()).unwrap();
        let stack = interp.stack();
        let peek = |n| stack.peek(n);
        match opcode {
            // Every jump: [`same_trace`] drops those the interpreter resolves.
            0x56 => {
                if let Some(to) = peek(0) {
                    self.record.trace.push(Event::Jump {
                        pc,
                        to: to.saturating_to(),
                    });
                }
            }
            0x57 => {
                if let (Some(to), Some(cond)) = (peek(0), peek(1)) {
                    let taken = !cond.is_zero();
                    self.record.trace.push(Event::Branch { pc, taken });
                    if taken {
                        self.record.trace.push(Event::Jump {
                            pc,
                            to: to.saturating_to(),
                        });
                    }
                }
            }
            0x54 => {
                if let Some(key) = peek(0) {
                    self.record.storage.push((target, key, false));
                }
            }
            0x55 => {
                if !interp.is_static()
                    && let (Some(key), Some(new)) = (peek(0), peek(1))
                {
                    self.record.storage.push((target, key, true));
                    self.record.trace.push(Event::Store { pc });
                    // The value before isn't visible here: compared without it.
                    self.record.writes.push(Write {
                        address: target,
                        key,
                        old: U256::ZERO,
                        new,
                    });
                }
            }
            0x20 => {
                if let (Some(offset), Some(size)) = (peek(0), peek(1)) {
                    // Sizes here are small; the bytes past memory's end are the zeros it
                    // grows by.
                    let (offset, size) = (
                        offset.saturating_to::<usize>(),
                        size.saturating_to::<usize>(),
                    );
                    // Words the gas left can't pay 6 each for run out of gas, so `step_end`
                    // drops what is pushed here.
                    let affordable = usize::try_from(interp.gas().remaining() / 6).unwrap();
                    if size / 32 > affordable {
                        self.record.hashes.push(Vec::new());
                        return;
                    }
                    let mut data = vec![0; size];
                    let memory = interp.memory();
                    let available = memory.len().saturating_sub(offset).min(size);
                    if available > 0 {
                        data[..available].copy_from_slice(memory.slice(offset, available));
                    }
                    self.record.hashes.push(data);
                }
            }
            _ => {}
        }
    }
}

/// evm2's halt: from the transaction's stop and output.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "`InstrStop` is non-exhaustive; the rest never end a transaction"
)]
pub(crate) fn evm2_halt(result: &TxResult) -> Halt {
    let output = result.output.to_vec();
    match result.stop {
        // The interpreter reports a `SELFDESTRUCT` as a stop, as the engine does.
        InstrStop::Stop | InstrStop::SelfDestruct => Halt::Stop,
        InstrStop::Return => Halt::Return(output),
        InstrStop::Revert => Halt::Revert(output),
        InstrStop::OutOfGas
        | InstrStop::MemoryOOG
        | InstrStop::MemoryLimitOOG
        | InstrStop::PrecompileOOG
        | InstrStop::InvalidOperandOOG
        | InstrStop::ReentrancySentryOOG => Halt::OutOfGas,
        InstrStop::OpcodeNotFound
        | InstrStop::InvalidFEOpcode
        | InstrStop::NotActivated
        | InstrStop::InvalidImmediateEncoding => Halt::InvalidOpcode(0),
        InstrStop::InvalidJump => Halt::InvalidJump,
        InstrStop::StackUnderflow => Halt::StackUnderflow,
        InstrStop::StackOverflow => Halt::StackOverflow,
        InstrStop::OutOfOffset => Halt::ReturnDataOutOfBounds,
        InstrStop::CallNotAllowedInsideStatic | InstrStop::StateChangeDuringStaticCall => {
            Halt::StateChangeInStaticCall
        }
        InstrStop::PrecompileError => Halt::PrecompileFailed,
        InstrStop::CreateCollision => Halt::CreateCollision,
        InstrStop::CreateInitCodeSizeLimit => Halt::InitCodeSizeLimit,
        InstrStop::CreateContractSizeLimit | InstrStop::CreateContractStartingWithEF => {
            Halt::InvalidDeployedCode
        }
        other => panic!("unexpected stop {other:?}"),
    }
}

/// evm2's gas used and refunded, as [`ouroboros_concrete::Interp`] reports them.
pub(crate) const fn evm2_gas(result: &TxResult) -> (u64, u64) {
    (result.tx_gas_used(), result.final_refunded())
}

pub(crate) fn evm2_logs(result: &TxResult) -> Vec<Log> {
    result
        .logs
        .iter()
        .map(|log| Log {
            address: log.address,
            topics: log.topics().to_vec(),
            data: log.data.data.to_vec(),
        })
        .collect()
}

fn bytes_of(data: &ReturnData) -> Vec<u8> {
    data.bytes()
        .unwrap()
        .iter()
        .map(|byte| byte.concrete().unwrap())
        .collect()
}

/// The engine's halt, or `None` where it gave up at its step limit.
pub(crate) fn engine_halt(outcome: &ouroboros_evm::Outcome) -> Option<Halt> {
    Some(match outcome {
        ouroboros_evm::Outcome::Stuck(stuck) => {
            assert_eq!(
                stuck.reason,
                StuckReason::StepLimit,
                "stuck at {:?}",
                stuck.pc
            );
            return None;
        }
        ouroboros_evm::Outcome::Halted(halt) => match halt {
            E::Stop => Halt::Stop,
            E::Return(data) => Halt::Return(bytes_of(data)),
            E::Revert(data) => Halt::Revert(bytes_of(data)),
            E::InvalidOpcode(byte) => Halt::InvalidOpcode(*byte),
            E::InvalidJump => Halt::InvalidJump,
            E::StackUnderflow => Halt::StackUnderflow,
            E::StackOverflow => Halt::StackOverflow,
            E::MemoryLimit => Halt::MemoryLimit,
            E::StateChangeInStaticCall => Halt::StateChangeInStaticCall,
            E::ReturnDataOutOfBounds => Halt::ReturnDataOutOfBounds,
            E::InitCodeSizeLimit => Halt::InitCodeSizeLimit,
            E::InvalidDeployedCode => Halt::InvalidDeployedCode,
            E::CreateCollision => Halt::CreateCollision,
        },
        other @ (ouroboros_evm::Outcome::AssertionFailed { .. }
        | ouroboros_evm::Outcome::AssumedAway) => panic!("a cheat outcome {other:?}"),
    })
}

pub(crate) fn engine_logs(logs: &[ouroboros_evm::Log]) -> Vec<Log> {
    logs.iter()
        .map(|log| {
            let address = log.address.concrete().unwrap();
            Log {
                address: Address::from_word(address.into()),
                topics: log
                    .topics
                    .iter()
                    .map(|topic| topic.concrete().unwrap().into())
                    .collect(),
                data: log
                    .data
                    .iter()
                    .map(|byte| byte.concrete().unwrap())
                    .collect(),
            }
        })
        .collect()
}

/// Every slot of an account the engine wrote, with its value after, zero included.
pub(crate) fn engine_writes(
    pool: &mut ExprPool,
    storage: Option<&Storage>,
) -> BTreeMap<U256, U256> {
    let Some(storage) = storage else {
        return BTreeMap::new();
    };
    storage
        .written_keys()
        .into_iter()
        .map(|key| {
            let value = storage
                .load(pool, key, &mut ouroboros_evm::alias::NoFacts)
                .unwrap()
                .concrete()
                .unwrap();
            (key.concrete().unwrap(), value)
        })
        .collect()
}

/// `writes` without the value before, which the oracle can't see.
pub(crate) fn without_old(writes: &[Write]) -> Vec<Write> {
    writes
        .iter()
        .map(|write| Write {
            old: U256::ZERO,
            ..*write
        })
        .collect()
}

/// Whether `ours`, the interpreter's trace, is `seen`, the oracle's, with the jumps
/// [`Code::jump_record`] says the interpreter resolves left out: those it `Never` reports
/// must be missing, those it `Always` reports present, and the rest either. `world` has
/// the code of every account that ran. Both enter the code that runs: an EIP-7702
/// delegation's delegate.
pub(crate) fn same_trace(ours: &[Event], seen: &[Event], world: &World) -> Result<(), String> {
    let mut codes: Vec<Address> = Vec::new();
    let mut rest = ours.iter().peekable();
    for (at, &event) in seen.iter().enumerate() {
        let record = match event {
            Event::Jump { pc, .. } => codes
                .last()
                .and_then(|code| world.accounts.get(code))
                .and_then(|account| account.code.jump_record(pc))
                .unwrap_or(JumpRecord::Sometimes),
            Event::Enter(code) | Event::EnterInit(code) => {
                codes.push(code);
                JumpRecord::Always
            }
            Event::Exit { .. } => {
                codes.pop();
                JumpRecord::Always
            }
            Event::Branch { .. } | Event::Store { .. } => JumpRecord::Always,
        };
        let matched = rest.peek() == Some(&&event);
        match (record, matched) {
            (JumpRecord::Always | JumpRecord::Sometimes, true) => {
                rest.next();
            }
            (JumpRecord::Never, true | false) | (JumpRecord::Sometimes, false) => {}
            (JumpRecord::Always, false) => {
                return Err(format!(
                    "event {at} of the oracle's trace, {event:?}, is missing: the interpreter \
                     has {:?} there",
                    rest.peek()
                ));
            }
        }
    }
    match rest.next() {
        None => Ok(()),
        Some(extra) => Err(format!(
            "the interpreter's trace has {extra:?} past the oracle's"
        )),
    }
}
