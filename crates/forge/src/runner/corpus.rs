//! `--corpus DIR`: for every state an invariant search kept and showed some input reaches, the
//! concrete call sequence that reaches it, read from the state's witness as a counterexample's
//! calls are. One witness is one sequence: the state may stand for many, and an argument the
//! path never constrained takes whatever value the witness gives it.
//!
//! A fuzz campaign writes the states it starts chains from in the same shape, each with the
//! calls that made it from setUp's state, read from its tree of states. Its parent is the
//! nearest such state, or setUp's (0), before it.
//!
//! Written once the run ends, for each contract searched:
//!
//! - `DIR/<contract>/sequences/<state>.json`: the state, its parent and depth, and its calls,
//!   each in Medusa's corpus shape (`call` with `from`, `to`, `value`, `data` and
//!   `dataAbiValues`, then `blockNumberDelay` and `blockTimestampDelay`), plus whether the
//!   call reverted, as a sequence may pass through a reverted call.
//! - `DIR/<contract>/states.json`: every kept state's id, parent, depth and file, and how many
//!   kept states have no witness, so no sequence.
//!
//! A fuzz campaign's states also say what made them (`source`: the label the campaign's
//! `coverage by source` line counts by, such as `call`, `mutated`, `repeat`, `transplant`,
//! `directed`, `symbolic`, `gap` or `domain`) and what that call added (`added`: the paths,
//! changed slots and value buckets new to the campaign; zeros for a chain's last state, kept
//! though its call added nothing). Under `--jobs N` each worker has a tree of its own: a state
//! names its `worker` too, its file is `<worker>-<state>.json`, and its parent is in the same
//! worker's tree.
//!
//! A raw call (`harness::RAW`) has `data` only, with no `dataAbiValues`.

use std::collections::BTreeMap;
use std::path::Path as FsPath;
use std::sync::{Mutex, MutexGuard, PoisonError};

use alloy_primitives::U256;
use serde_json::{Value, json};

use crate::replay;

/// A call of a corpus sequence.
pub(crate) struct Call {
    pub(crate) call: replay::Call,
    /// The function's signature and its arguments as Solidity writes them; `None` for a raw
    /// call.
    pub(crate) abi: Option<(String, Vec<String>)>,
}

/// A kept state and the sequence its witness gives.
pub(crate) struct Entry {
    pub(crate) state: usize,
    /// The fuzz worker whose tree holds it, under `--jobs N` with N above 1.
    pub(crate) worker: Option<usize>,
    pub(crate) parent: Option<usize>,
    pub(crate) depth: usize,
    pub(crate) calls: Vec<Call>,
    /// In a fuzz campaign, what made it.
    pub(crate) made: Option<Made>,
}

/// What made a fuzz campaign's state: its call's source, and the paths, slots and values new
/// to the campaign that call found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Made {
    pub(crate) source: &'static str,
    pub(crate) added: [usize; 3],
}

#[derive(Default)]
struct Searched {
    entries: Vec<Entry>,
    /// Kept states past the start with no witness.
    unwitnessed: usize,
}

static CORPUS: Mutex<Option<BTreeMap<String, Searched>>> = Mutex::new(None);

fn corpus() -> MutexGuard<'static, Option<BTreeMap<String, Searched>>> {
    CORPUS.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Starts recording the corpus for this process.
pub fn enable() {
    *corpus() = Some(BTreeMap::new());
}

/// Whether [`enable`] was called.
pub fn enabled() -> bool {
    corpus().is_some()
}

/// Records `contract`'s search: its `entries`, and how many kept states had no witness.
pub(crate) fn record(contract: &str, entries: Vec<Entry>, unwitnessed: usize) {
    if let Some(corpus) = corpus().as_mut() {
        let searched = corpus.entry(contract.to_owned()).or_default();
        searched.entries.extend(entries);
        searched.unwitnessed += unwitnessed;
    }
}

/// Writes the corpus to `dir` and returns a line summing it up. Nothing is written unless
/// [`enable`] was called.
///
/// # Errors
///
/// When a directory or file can't be written.
pub fn write(dir: &FsPath) -> Result<Option<String>, String> {
    let guard = corpus();
    let Some(corpus) = guard.as_ref() else {
        return Ok(None);
    };
    write_to(dir, corpus).map(Some)
}

/// Writes `corpus` to `dir` and returns a line summing it up.
fn write_to(dir: &FsPath, corpus: &BTreeMap<String, Searched>) -> Result<String, String> {
    let mut sequences = 0;
    for (contract, searched) in corpus {
        let at = dir.join(contract);
        let files = at.join("sequences");
        std::fs::create_dir_all(&files)
            .map_err(|error| format!("--corpus {}: {error}", files.display()))?;
        let mut states = Vec::new();
        // Workers record in the order they end.
        let mut entries: Vec<&Entry> = searched.entries.iter().collect();
        entries.sort_by_key(|entry| (entry.worker, entry.state));
        for entry in entries {
            let name = match entry.worker {
                Some(worker) => format!("{worker}-{}.json", entry.state),
                None => format!("{}.json", entry.state),
            };
            let mut sequence = json!({
                "contract": contract,
                "state": entry.state,
                "parent": entry.parent,
                "depth": entry.depth,
            });
            let mut listed = json!({
                "state": entry.state,
                "parent": entry.parent,
                "depth": entry.depth,
                "file": format!("sequences/{name}"),
            });
            for fields in [&mut sequence, &mut listed] {
                made_fields(fields, entry);
            }
            if let Some(fields) = sequence.as_object_mut() {
                fields.insert(
                    String::from("sequence"),
                    entry.calls.iter().map(element).collect(),
                );
            }
            write_json(&files.join(&name), &sequence)?;
            states.push(listed);
            sequences += 1;
        }
        write_json(
            &at.join("states.json"),
            &json!({
                "contract": contract,
                "states": states,
                "unwitnessed": searched.unwitnessed,
            }),
        )?;
    }
    Ok(format!(
        "corpus: {sequences} sequences in {}",
        dir.display()
    ))
}

fn write_json(path: &FsPath, value: &Value) -> Result<(), String> {
    let text = serde_json::to_string_pretty(value)
        .map_err(|error| format!("--corpus {}: {error}", path.display()))?;
    std::fs::write(path, text + "\n")
        .map_err(|error| format!("--corpus {}: {error}", path.display()))
}

/// Adds to `fields` the worker that holds `entry`, and what made it, where it says.
fn made_fields(fields: &mut Value, entry: &Entry) {
    let Some(fields) = fields.as_object_mut() else {
        return;
    };
    if let Some(worker) = entry.worker {
        fields.insert(String::from("worker"), Value::from(worker));
    }
    if let Some(Made {
        source,
        added: [paths, slots, values],
    }) = entry.made
    {
        fields.insert(String::from("source"), Value::from(source));
        fields.insert(
            String::from("added"),
            json!({ "paths": paths, "slots": slots, "values": values }),
        );
    }
}

/// `call` as a Medusa call sequence element.
pub(crate) fn element(call: &Call) -> Value {
    let Call { call, abi } = call;
    let mut message = json!({
        "from": call.sender.to_checksum(None),
        "to": call.to.map(|to| to.to_checksum(None)),
        "value": call.value.to_string(),
        "data": format!("0x{}", alloy_primitives::hex::encode(&call.calldata)),
    });
    if let (Some((signature, inputs)), Some(fields)) = (abi, message.as_object_mut()) {
        fields.insert(
            String::from("dataAbiValues"),
            json!({ "methodSignature": signature, "inputValues": inputs }),
        );
    }
    let (time, blocks) = call.delay;
    json!({
        "call": message,
        "blockNumberDelay": number(blocks),
        "blockTimestampDelay": number(time),
        "reverts": call.reverts,
    })
}

/// `value` as a JSON number when it fits one exactly, else as a decimal string.
fn number(value: U256) -> Value {
    u64::try_from(value).map_or_else(|_| Value::String(value.to_string()), Value::from)
}

#[cfg(test)]
mod tests {
    use alloy_primitives::{Address, address};

    use super::*;

    /// Scratch space under the system's temporary directory, removed when dropped.
    struct Scratch(std::path::PathBuf);

    impl Scratch {
        fn new(name: &str) -> Self {
            let dir = std::env::temp_dir()
                .join(format!("ouroboros-corpus-{name}-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn read(path: &FsPath) -> Value {
        serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
    }

    fn call(sender: Address, calldata: &[u8]) -> Call {
        Call {
            call: replay::Call {
                sender,
                value: U256::from(5),
                delay: (U256::from(60), U256::from(2)),
                to: Some(address!("0x000000000000000000000000000000000000c0de")),
                calldata: calldata.to_vec(),
                reverts: false,
            },
            abi: Some((String::from("set(uint256)"), vec![String::from("7")])),
        }
    }

    fn entry(state: usize, worker: Option<usize>, parent: usize, calls: Vec<Call>) -> Entry {
        Entry {
            state,
            worker,
            parent: Some(parent),
            depth: calls.len(),
            calls,
            made: Some(Made {
                source: "mutated",
                added: [2, 1, 0],
            }),
        }
    }

    /// A fuzz worker's state is filed under its worker, with what made it and what that
    /// added, beside its sequence; the symbolic search's carry neither.
    #[test]
    fn a_fuzz_state_names_its_worker_source_and_finds() {
        let scratch = Scratch::new("fuzz");
        let sender = address!("0x0000000000000000000000000000000000010000");
        let corpus = BTreeMap::from([(
            String::from("T"),
            Searched {
                entries: vec![
                    entry(4, Some(1), 0, vec![call(sender, &[1, 2, 3, 4])]),
                    entry(2, Some(0), 0, vec![call(sender, &[5])]),
                    Entry {
                        made: None,
                        ..entry(3, None, 0, Vec::new())
                    },
                ],
                unwitnessed: 0,
            },
        )]);
        let line = write_to(&scratch.0, &corpus).unwrap();
        assert!(line.starts_with("corpus: 3 sequences in "), "{line}");
        let states = read(&scratch.0.join("T/states.json"));
        let files: Vec<&str> = states["states"]
            .as_array()
            .unwrap()
            .iter()
            .map(|state| state["file"].as_str().unwrap())
            .collect();
        // Sorted by worker, then state, whatever order the workers ended in.
        assert_eq!(
            files,
            [
                "sequences/3.json",
                "sequences/0-2.json",
                "sequences/1-4.json"
            ]
        );
        let listed = &states["states"][2];
        assert_eq!(
            (&listed["worker"], &listed["source"], &listed["added"]),
            (
                &json!(1),
                &json!("mutated"),
                &json!({"paths": 2, "slots": 1, "values": 0})
            )
        );
        assert!(states["states"][0].get("source").is_none(), "{states}");
        assert!(states["states"][0].get("worker").is_none(), "{states}");
        let sequence = read(&scratch.0.join("T/sequences/1-4.json"));
        assert_eq!(
            (&sequence["state"], &sequence["worker"], &sequence["source"]),
            (&json!(4), &json!(1), &json!("mutated"))
        );
        assert_eq!(
            sequence["sequence"],
            json!([{
                "call": {
                    "from": sender.to_checksum(None),
                    "to": address!("0x000000000000000000000000000000000000c0de").to_checksum(None),
                    "value": "5",
                    "data": "0x01020304",
                    "dataAbiValues": {"methodSignature": "set(uint256)", "inputValues": ["7"]},
                },
                "blockNumberDelay": 2,
                "blockTimestampDelay": 60,
                "reverts": false,
            }])
        );
    }

    /// A contract whose search kept nothing still gets a `states.json`, with no states.
    #[test]
    fn a_search_that_kept_nothing_lists_no_states() {
        let scratch = Scratch::new("empty");
        let corpus = BTreeMap::from([(String::from("T"), Searched::default())]);
        let line = write_to(&scratch.0, &corpus).unwrap();
        assert!(line.starts_with("corpus: 0 sequences in "), "{line}");
        let states = read(&scratch.0.join("T/states.json"));
        assert_eq!(states["states"], json!([]));
        assert_eq!(
            std::fs::read_dir(scratch.0.join("T/sequences"))
                .unwrap()
                .count(),
            0
        );
    }

    /// A directory that can't be made is an error naming `--corpus` and the path.
    #[test]
    fn an_unwritable_directory_is_an_error() {
        let scratch = Scratch::new("unwritable");
        let file = scratch.0.join("file");
        std::fs::write(&file, "").unwrap();
        let corpus = BTreeMap::from([(String::from("T"), Searched::default())]);
        let error = write_to(&file, &corpus).unwrap_err();
        assert!(
            error.starts_with("--corpus ") && error.contains("file"),
            "{error}"
        );
    }
}
