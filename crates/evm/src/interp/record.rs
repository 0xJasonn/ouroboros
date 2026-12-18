//! forge's `recordLogs` and `record`, as forge 1.9's cheatcode inspector keeps them: the
//! logs emitted since `recordLogs` or the last `getRecordedLogs`, and the slots each
//! account's storage was read and written at since `record`, an `SSTORE` counting as both.
//! A failed frame takes back the logs it recorded, but not the accesses, which forge notes
//! before each `SLOAD` and `SSTORE` runs. Neither records what a storage hook's callback
//! does. They last from one transaction to the next, as the rest of the cheat state does.

use alloy_primitives::{Address, B256, U256};
use imbl::{OrdMap, Vector};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Width};

use super::account::{Lookup, Resolved};
use super::cheat::{Ret, arg, encode_bytes};
use super::mock::map_bytes;
use super::{Exit, Log, Machine, Next, StuckReason};
use crate::memory::Byte;
use crate::word::{self, Word, well_sorted};

/// What `recordLogs` and `record` have recorded.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Records {
    /// The logs since `recordLogs` or the last `getRecordedLogs`, once either ran.
    logs: Option<Vector<Log>>,
    /// Counts the times the log buffer was replaced, so that a failed frame can tell whether
    /// the logs it would take back are still in it.
    generation: u64,
    /// Whether `record` is recording, until `stopRecord`.
    recording: bool,
    reads: OrdMap<Address, Vector<Word>>,
    writes: OrdMap<Address, Vector<Word>>,
}

impl Records {
    pub(super) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            logs: self.logs.as_ref().map(|logs| {
                logs.iter()
                    .map(|log| Log {
                        address: log.address.map_expr(f),
                        topics: log.topics.iter().map(|topic| topic.map_expr(f)).collect(),
                        data: map_bytes(&log.data, f),
                    })
                    .collect()
            }),
            generation: self.generation,
            recording: self.recording,
            reads: map_slots(&self.reads, f),
            writes: map_slots(&self.writes, f),
        }
    }

    pub(super) fn mark(&self) -> LogMark {
        LogMark {
            len: self.logs.as_ref().map_or(0, Vector::len),
            generation: self.generation,
        }
    }

    /// Takes back the logs a failed frame recorded since `mark`: all of them if the buffer was
    /// replaced since.
    pub(super) fn fail(&mut self, mark: LogMark) {
        if let Some(logs) = &mut self.logs {
            logs.truncate(if mark.generation == self.generation {
                mark.len
            } else {
                0
            });
        }
    }

    /// Notes a log emitted, while recording logs.
    pub(super) fn log(&mut self, log: &Log) {
        if let Some(logs) = &mut self.logs {
            logs.push_back(log.clone());
        }
    }

    /// Notes an `SLOAD` or, with `write`, an `SSTORE` of `account` at `slot`, while
    /// recording.
    pub(super) fn access(&mut self, account: Address, slot: Word, write: bool) {
        if !self.recording {
            return;
        }
        self.reads.entry(account).or_default().push_back(slot);
        if write {
            self.writes.entry(account).or_default().push_back(slot);
        }
    }
}

/// Where the recorded logs stood when a frame began.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct LogMark {
    len: usize,
    generation: u64,
}

/// The cheats that read and write `Records`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordCheat {
    RecordLogs,
    GetRecordedLogs,
    GetRecordedLogsJson,
    Record,
    StopRecord,
    Accesses,
}

impl Machine {
    pub(super) fn record_cheat(
        &mut self,
        pool: &mut ExprPool,
        cheat: RecordCheat,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let returned = match cheat {
            RecordCheat::RecordLogs => {
                self.records.logs = Some(Vector::new());
                self.records.generation += 1;
                Vec::new()
            }
            RecordCheat::GetRecordedLogs => {
                self.records.generation += 1;
                let logs = self.records.logs.replace(Vector::new()).unwrap_or_default();
                let mut returned = word_bytes(U256::from(32u8));
                returned.extend(encode_logs(pool, &logs));
                returned
            }
            RecordCheat::GetRecordedLogsJson => {
                let logs = self.records.logs.clone().unwrap_or_default();
                // An emitter's checksum hashes its digits, which a symbolic one leaves open.
                let json = logs_json(pool, &logs)
                    .ok_or(Exit::Stuck(StuckReason::SymbolicCheatArgument))?;
                self.records.logs = Some(Vector::new());
                self.records.generation += 1;
                encode_bytes(&json)
            }
            RecordCheat::Record => {
                self.records.recording = true;
                self.records.reads = OrdMap::new();
                self.records.writes = OrdMap::new();
                Vec::new()
            }
            RecordCheat::StopRecord => {
                self.records.recording = false;
                Vec::new()
            }
            RecordCheat::Accesses => {
                let target = arg(pool, args, 0);
                let account = match self.resolve(pool, target, Lookup::Code)? {
                    Ok(Resolved::Account(account)) => Some(account),
                    Ok(Resolved::Fresh(_)) => None,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                let slots = |accesses: &OrdMap<Address, Vector<Word>>| {
                    account
                        .and_then(|account| accesses.get(&account))
                        .cloned()
                        .unwrap_or_default()
                };
                let (reads, writes) = (slots(&self.records.reads), slots(&self.records.writes));
                let mut returned = word_bytes(U256::from(64u8));
                returned.extend(word_bytes(U256::from(96 + 32 * reads.len())));
                for slots in [reads, writes] {
                    returned.extend(word_bytes(U256::from(slots.len())));
                    for slot in slots {
                        returned.extend(word::to_bytes(pool, slot));
                    }
                }
                returned
            }
        };
        self.cheat_return(pool, ret, returned, true)
    }
}

fn map_slots(
    accesses: &OrdMap<Address, Vector<Word>>,
    f: &mut impl FnMut(ExprId) -> ExprId,
) -> OrdMap<Address, Vector<Word>> {
    accesses
        .iter()
        .map(|(&account, slots)| {
            (
                account,
                slots
                    .iter()
                    .map(|slot| slot.map_expr(f))
                    .collect::<Vector<_>>(),
            )
        })
        .collect()
}

fn word_bytes(value: U256) -> Vec<Byte> {
    value.to_be_bytes::<32>().map(Byte::Concrete).to_vec()
}

/// `logs` as a `Vm.Log[]` is ABI-encoded after its offset: the length, each log's offset
/// past the length, then each `(bytes32[] topics, bytes data, address emitter)`.
fn encode_logs(pool: &mut ExprPool, logs: &Vector<Log>) -> Vec<Byte> {
    let mut heads = word_bytes(U256::from(logs.len()));
    let mut tails = Vec::new();
    for log in logs {
        heads.extend(word_bytes(U256::from(32 * logs.len() + tails.len())));
        let topics = 32 * (1 + log.topics.len());
        tails.extend(word_bytes(U256::from(96u8)));
        tails.extend(word_bytes(U256::from(96 + topics)));
        tails.extend(word::to_bytes(pool, log.address));
        tails.extend(word_bytes(U256::from(log.topics.len())));
        for &topic in &log.topics {
            tails.extend(word::to_bytes(pool, topic));
        }
        tails.extend(word_bytes(U256::from(log.data.len())));
        tails.extend_from_slice(&log.data);
        tails.resize(
            tails.len() + log.data.len().next_multiple_of(32) - log.data.len(),
            Byte::Concrete(0),
        );
    }
    heads.extend(tails);
    heads
}

/// `logs` as `getRecordedLogsJson` writes them, if every emitter is concrete: a symbolic
/// topic or data byte gives digits that are expressions of it.
fn logs_json(pool: &mut ExprPool, logs: &Vector<Log>) -> Option<Vec<Byte>> {
    let mut json = Json(Vec::new());
    json.text("[");
    for (index, log) in logs.iter().enumerate() {
        let emitter = Address::from_word(B256::from(log.address.concrete()?));
        if index > 0 {
            json.text(",");
        }
        json.text("{\"topics\":[");
        for (index, &topic) in log.topics.iter().enumerate() {
            if index > 0 {
                json.text(",");
            }
            json.text("\"");
            let topic = word::to_bytes(pool, topic);
            json.hex(pool, &topic);
            json.text("\"");
        }
        json.text("],\"data\":\"");
        json.hex(pool, &log.data);
        json.text(&format!("\",\"emitter\":\"{emitter}\"}}"));
    }
    json.text("]");
    Some(json.0)
}

/// JSON text as bytes, some of them expressions.
struct Json(Vec<Byte>);

impl Json {
    fn text(&mut self, text: &str) {
        self.0.extend(text.bytes().map(Byte::Concrete));
    }

    /// `bytes` as `0x` and two lowercase hex digits each.
    fn hex(&mut self, pool: &mut ExprPool, bytes: &[Byte]) {
        self.text("0x");
        for &byte in bytes {
            match byte {
                Byte::Concrete(byte) => self.text(&format!("{byte:02x}")),
                Byte::Symbolic(id) => {
                    for (hi, lo) in [(7, 4), (3, 0)] {
                        let nibble = well_sorted(pool.extract(hi, lo, id));
                        let nibble = well_sorted(pool.zero_extend(4, nibble));
                        let digit = |pool: &mut ExprPool, base: u8| {
                            let base = well_sorted(pool.bv_const(U256::from(base), Width::BYTE));
                            well_sorted(pool.bin(BinOp::Add, nibble, base))
                        };
                        let (decimal, letter) = (digit(pool, b'0'), digit(pool, b'a' - 10));
                        let ten = well_sorted(pool.bv_const(U256::from(10u8), Width::BYTE));
                        let below_ten = well_sorted(pool.ult(nibble, ten));
                        let char = well_sorted(pool.ite(below_ten, decimal, letter));
                        self.0.push(word::byte_of(pool, char));
                    }
                }
            }
        }
    }
}
