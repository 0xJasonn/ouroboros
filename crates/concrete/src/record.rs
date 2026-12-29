//! forge 1.9's `record` and `recordLogs`: the slots each account's storage was read and
//! written at since `record`, an `SSTORE` counting as both, and the logs emitted since
//! `recordLogs` or the last `getRecordedLogs`. Both last from one transaction to the next, as
//! forge's cheat state does. A failed frame takes back the logs it recorded, but not the
//! accesses, which forge notes before each `SLOAD` and `SSTORE` runs.

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256};
use ouroboros_evm::cheats::RecordCheat;

use crate::Log;

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct Records {
    /// The logs since `recordLogs` or the last `getRecordedLogs`, once either ran.
    logs: Option<Vec<Log>>,
    /// Counts the times the log buffer was replaced, so that a failed frame can tell whether
    /// the logs it would take back are still in it.
    generation: u64,
    /// Whether `record` is recording, until `stopRecord`.
    pub(crate) recording: bool,
    reads: BTreeMap<Address, Vec<U256>>,
    writes: BTreeMap<Address, Vec<U256>>,
}

/// Where the recorded logs stood when a frame began.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LogMark {
    len: usize,
    generation: u64,
}

impl Records {
    pub(crate) fn mark(&self) -> LogMark {
        LogMark {
            len: self.logs.as_ref().map_or(0, Vec::len),
            generation: self.generation,
        }
    }

    /// Takes back the logs a failed frame recorded since `mark`: all of them if the buffer was
    /// replaced since.
    pub(crate) fn fail(&mut self, mark: LogMark) {
        if let Some(logs) = &mut self.logs {
            logs.truncate(if mark.generation == self.generation {
                mark.len
            } else {
                0
            });
        }
    }

    pub(crate) fn log(&mut self, log: &Log) {
        if let Some(logs) = &mut self.logs {
            logs.push(log.clone());
        }
    }

    /// Notes an `SLOAD` or, with `write`, an `SSTORE` of `account`'s storage at `slot`. The
    /// caller checks [`Records::recording`].
    pub(crate) fn access(&mut self, account: Address, slot: U256, write: bool) {
        self.reads.entry(account).or_default().push(slot);
        if write {
            self.writes.entry(account).or_default().push(slot);
        }
    }

    /// Runs `cheat` with `target` as `accesses`'s argument: the data it returns.
    pub(crate) fn cheat(&mut self, cheat: RecordCheat, target: Address) -> Vec<u8> {
        match cheat {
            RecordCheat::RecordLogs => {
                self.logs = Some(Vec::new());
                self.generation += 1;
                Vec::new()
            }
            RecordCheat::GetRecordedLogs => {
                self.generation += 1;
                let logs = self.logs.replace(Vec::new()).unwrap_or_default();
                let mut out = word(32).to_vec();
                out.extend(encode_logs(&logs));
                out
            }
            RecordCheat::GetRecordedLogsJson => {
                self.generation += 1;
                let logs = self.logs.replace(Vec::new()).unwrap_or_default();
                let json = logs_json(&logs);
                let mut out = word(32).to_vec();
                out.extend(word(json.len()));
                out.extend(padded(json.as_bytes()));
                out
            }
            RecordCheat::Record => {
                self.recording = true;
                self.reads.clear();
                self.writes.clear();
                Vec::new()
            }
            RecordCheat::StopRecord => {
                self.recording = false;
                Vec::new()
            }
            RecordCheat::Accesses => {
                let slots = |accesses: &BTreeMap<Address, Vec<U256>>| {
                    accesses.get(&target).cloned().unwrap_or_default()
                };
                let (reads, writes) = (slots(&self.reads), slots(&self.writes));
                let mut out = word(64).to_vec();
                out.extend(word(96 + 32 * reads.len()));
                for slots in [reads, writes] {
                    out.extend(word(slots.len()));
                    for slot in slots {
                        out.extend(slot.to_be_bytes::<32>());
                    }
                }
                out
            }
        }
    }
}

fn word(value: usize) -> [u8; 32] {
    U256::from(value).to_be_bytes::<32>()
}

/// `bytes` and zeros up to a multiple of 32 bytes.
fn padded(bytes: &[u8]) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out.resize(bytes.len().next_multiple_of(32), 0);
    out
}

/// `logs` as a `Vm.Log[]` is ABI-encoded after its offset: the length, each log's offset
/// past the length, then each `(bytes32[] topics, bytes data, address emitter)`.
fn encode_logs(logs: &[Log]) -> Vec<u8> {
    let mut heads = word(logs.len()).to_vec();
    let mut tails = Vec::new();
    for log in logs {
        heads.extend(word(32 * logs.len() + tails.len()));
        let topics = 32 * (1 + log.topics.len());
        tails.extend(word(96));
        tails.extend(word(96 + topics));
        tails.extend(log.address.into_word());
        tails.extend(word(log.topics.len()));
        for topic in &log.topics {
            tails.extend(topic);
        }
        tails.extend(word(log.data.len()));
        tails.extend(padded(&log.data));
    }
    heads.extend(tails);
    heads
}

/// `logs` as forge's `getRecordedLogsJson` writes them with serde: hex in lowercase, the
/// emitter checksummed.
fn logs_json(logs: &[Log]) -> String {
    let logs: Vec<String> = logs
        .iter()
        .map(|log| {
            let topics: Vec<String> = log
                .topics
                .iter()
                .map(|topic| format!("\"{topic}\""))
                .collect();
            format!(
                "{{\"topics\":[{}],\"data\":\"0x{}\",\"emitter\":\"{}\"}}",
                topics.join(","),
                alloy_primitives::hex::encode(&log.data),
                log.address
            )
        })
        .collect();
    format!("[{}]", logs.join(","))
}
