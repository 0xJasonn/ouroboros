//! forge's `recordLogs` and `record`, as forge 1.9's cheatcode inspector keeps them: the
//! logs since `recordLogs` or the last `getRecordedLogs`, and the slots each account's
//! storage was read and written at since `record`, an `SSTORE` counting as both. A failed
//! frame takes back the logs it recorded, but no revert undoes the accesses, and a storage
//! hook's callback runs without them.

use std::collections::BTreeMap;

use alloy_dyn_abi::DynSolValue;
use alloy_primitives::{Address, B256, Log, U256, hex};

use super::{Reply, address_of, word};

/// The cheats [`Records::cheat`] answers.
pub(crate) const SIGNATURES: [&str; 6] = [
    "recordLogs()",
    "getRecordedLogs()",
    "getRecordedLogsJson()",
    "record()",
    "stopRecord()",
    "accesses(address)",
];

#[derive(Default)]
pub(crate) struct Records {
    logs: Option<Vec<Log>>,
    /// Counts the times the log buffer was replaced, so that a failed frame can tell whether
    /// the logs it would take back are still in it.
    generation: u64,
    /// For each frame running, the log count and generation when it began.
    marks: Vec<(usize, u64)>,
    recording: bool,
    reads: BTreeMap<Address, Vec<U256>>,
    writes: BTreeMap<Address, Vec<U256>>,
}

impl Records {
    /// Notes a call or create beginning.
    pub(crate) fn enter(&mut self) {
        let len = self.logs.as_ref().map_or(0, Vec::len);
        self.marks.push((len, self.generation));
    }

    /// Notes the frame [`Records::enter`] began ending: a failed one takes back the logs it
    /// recorded, all of them if the buffer was replaced in it.
    pub(crate) fn leave(&mut self, success: bool) {
        if let Some((len, generation)) = self.marks.pop()
            && !success
            && let Some(logs) = &mut self.logs
        {
            logs.truncate(if generation == self.generation {
                len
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

    /// An `SLOAD` or, with `write`, an `SSTORE` of `account` at `slot`.
    pub(crate) fn access(&mut self, account: Address, slot: U256, write: bool) {
        if !self.recording {
            return;
        }
        self.reads.entry(account).or_default().push(slot);
        if write {
            self.writes.entry(account).or_default().push(slot);
        }
    }

    /// The reply to the cheat `signature` with `args`, if it is one of these.
    pub(crate) fn cheat(&mut self, signature: &str, args: &[u8]) -> Option<Reply> {
        let returned = match signature {
            "recordLogs()" => {
                self.logs = Some(Vec::new());
                self.generation += 1;
                Vec::new()
            }
            "getRecordedLogs()" => {
                self.generation += 1;
                let logs = self.logs.replace(Vec::new()).unwrap_or_default();
                let logs = logs
                    .iter()
                    .map(|log| {
                        DynSolValue::Tuple(vec![
                            DynSolValue::Array(
                                log.topics()
                                    .iter()
                                    .map(|&topic| DynSolValue::FixedBytes(topic, 32))
                                    .collect(),
                            ),
                            DynSolValue::Bytes(log.data.data.to_vec()),
                            DynSolValue::Address(log.address),
                        ])
                    })
                    .collect();
                DynSolValue::Tuple(vec![DynSolValue::Array(logs)]).abi_encode_params()
            }
            "getRecordedLogsJson()" => {
                self.generation += 1;
                let logs = self.logs.replace(Vec::new()).unwrap_or_default();
                let entries: Vec<String> = logs
                    .iter()
                    .map(|log| {
                        let topics: Vec<String> = log
                            .topics()
                            .iter()
                            .map(|topic| format!("\"{topic}\""))
                            .collect();
                        format!(
                            "{{\"topics\":[{}],\"data\":\"{}\",\"emitter\":\"{}\"}}",
                            topics.join(","),
                            hex::encode_prefixed(&log.data.data),
                            log.address
                        )
                    })
                    .collect();
                let json = format!("[{}]", entries.join(","));
                DynSolValue::Tuple(vec![DynSolValue::String(json)]).abi_encode_params()
            }
            "record()" => {
                self.recording = true;
                self.reads.clear();
                self.writes.clear();
                Vec::new()
            }
            "stopRecord()" => {
                self.recording = false;
                Vec::new()
            }
            "accesses(address)" => {
                let target = address_of(word(args, 0));
                let slots = |accesses: &BTreeMap<Address, Vec<U256>>| {
                    DynSolValue::Array(
                        accesses
                            .get(&target)
                            .into_iter()
                            .flatten()
                            .map(|&slot| DynSolValue::FixedBytes(B256::from(slot), 32))
                            .collect(),
                    )
                };
                DynSolValue::Tuple(vec![slots(&self.reads), slots(&self.writes)])
                    .abi_encode_params()
            }
            _ => return None,
        };
        Some(Reply::Return(returned))
    }
}
