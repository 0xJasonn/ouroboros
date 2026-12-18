//! Mainnet blocks replayed through the concrete interpreter, transaction by transaction, against
//! what mainnet recorded: each transaction's status, gas used and logs from its receipt, and the
//! accounts it changed from a `prestateTracer` diff. Each transaction starts from the world the
//! ones before it left, with what it reads for the first time loaded from its prestate; where the
//! world already holds a value, the prestate must agree with it.
//!
//! Ignored by default, since it needs the blocks and the hashes `BLOCKHASH` reads, which
//! aren't in the repository. With them in a directory, run
//!
//! ```text
//! OUROBOROS_MAINNET=/path/to/blocks \
//!   cargo nextest run -p ouroboros-concrete --test mainnet --run-ignored only --no-capture
//! ```
//!
//! A transaction whose outcome isn't a halt gets its recorded changes applied instead, so the ones
//! after it still start from mainnet's world.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::print_stderr,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use alloy_primitives::{Address, B256, U256, hex};
use ouroboros_concrete::{
    Account, Authorization, Block, Code, Config, Halt, Interp, Log, Outcome, To, Tx, TxLists, World,
};
use ouroboros_evm::Hardfork;
use serde_json::Value;

const FORK: Hardfork = Hardfork::Osaka;

fn read(dir: &Path, kind: &str, number: u64) -> Value {
    let path = dir.join(format!("{kind}-{number}.json"));
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    serde_json::from_str(&text).unwrap()
}

fn word(value: &Value) -> U256 {
    match value {
        Value::String(text) => text.parse().unwrap(),
        Value::Number(number) => U256::from(number.as_u64().unwrap()),
        Value::Null => U256::ZERO,
        other @ (Value::Bool(_) | Value::Array(_) | Value::Object(_)) => {
            panic!("not a word: {other}")
        }
    }
}

fn number(value: &Value) -> u64 {
    u64::try_from(word(value)).unwrap()
}

fn address(value: &Value) -> Address {
    value.as_str().unwrap().parse().unwrap()
}

fn bytes(value: &Value) -> Vec<u8> {
    value
        .as_str()
        .map_or_else(Vec::new, |text| hex::decode(text).unwrap())
}

/// An account as a trace shows it: absent fields are zero or empty.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    balance: U256,
    nonce: u64,
    code: Vec<u8>,
    storage: BTreeMap<U256, U256>,
}

fn state(value: &Value) -> State {
    State {
        balance: word(&value["balance"]),
        nonce: value.get("nonce").map_or(0, number),
        code: bytes(&value["code"]),
        storage: value
            .get("storage")
            .and_then(Value::as_object)
            .map_or_default(|slots| {
                slots
                    .iter()
                    .map(|(key, value)| (key.parse().unwrap(), word(value)))
                    .collect()
            }),
    }
}

/// What a diff-mode trace says each account it names holds after the transaction: `post`'s
/// fields over `pre`'s, a slot `pre` names that `post` doesn't is zero, and an account only in
/// `pre` is gone.
fn after(diff: &Value) -> BTreeMap<Address, State> {
    let pre = diff["pre"].as_object().unwrap();
    let post = diff["post"].as_object().unwrap();
    let mut accounts = BTreeMap::new();
    for (key, before) in pre {
        let Some(changed) = post.get(key) else {
            accounts.insert(key.parse().unwrap(), State::default());
            continue;
        };
        let mut account = state(before);
        if changed.get("balance").is_some() {
            account.balance = word(&changed["balance"]);
        }
        if let Some(nonce) = changed.get("nonce") {
            account.nonce = number(nonce);
        }
        if changed.get("code").is_some() {
            account.code = bytes(&changed["code"]);
        }
        let written = state(changed).storage;
        for value in account.storage.values_mut() {
            *value = U256::ZERO;
        }
        account.storage.extend(written);
        accounts.insert(key.parse().unwrap(), account);
    }
    for (key, changed) in post {
        let address: Address = key.parse().unwrap();
        accounts.entry(address).or_insert_with(|| state(changed));
    }
    accounts
}

/// The fields where `mine` and `theirs` differ, for a message.
fn differences(mine: &State, theirs: &State) -> String {
    let mut parts = Vec::new();
    if mine.balance != theirs.balance {
        parts.push(format!("balance {} vs {}", mine.balance, theirs.balance));
    }
    if mine.nonce != theirs.nonce {
        parts.push(format!("nonce {} vs {}", mine.nonce, theirs.nonce));
    }
    if mine.code != theirs.code {
        parts.push(format!(
            "code of {} bytes vs {}",
            mine.code.len(),
            theirs.code.len()
        ));
    }
    for (slot, theirs) in &theirs.storage {
        let mine = mine.storage.get(slot).copied().unwrap_or_default();
        if mine != *theirs {
            parts.push(format!("slot {slot:#x} {mine:#x} vs {theirs:#x}"));
        }
    }
    parts.join(", ")
}

fn ours(world: &World, address: Address, slots: impl Iterator<Item = U256>) -> State {
    let Some(account) = world.accounts.get(&address) else {
        return State {
            storage: slots.map(|key| (key, U256::ZERO)).collect(),
            ..State::default()
        };
    };
    State {
        balance: account.balance,
        nonce: account.nonce,
        code: account.code.bytes().to_vec(),
        storage: slots
            .map(|key| (key, account.storage.get(&key).copied().unwrap_or_default()))
            .collect(),
    }
}

/// The accounts and slots the replay has seen, from a prestate or a transaction, so a prestate
/// naming one again must agree with the world.
#[derive(Default)]
struct Known {
    accounts: BTreeSet<Address>,
    slots: BTreeSet<(Address, U256)>,
}

/// Loads what `prestate` names that the replay hasn't seen, and returns where it disagrees with
/// what the world holds of the rest.
fn load(world: &mut World, known: &mut Known, prestate: &Value) -> Vec<String> {
    let mut wrong = Vec::new();
    for (key, value) in prestate.as_object().unwrap() {
        let address: Address = key.parse().unwrap();
        let theirs = state(value);
        // A prestate names accounts the transaction reads that don't exist, and the world holds
        // none of them: an authorization tells those apart.
        if known.accounts.insert(address) && theirs != State::default() {
            let mut account = Account::with_code(Rc::new(Code::new(&theirs.code, FORK)));
            account.balance = theirs.balance;
            account.nonce = theirs.nonce;
            world.accounts.insert(address, account);
        } else if theirs != State::default() || world.accounts.contains_key(&address) {
            let mine = ours(world, address, std::iter::empty());
            if (mine.balance, mine.nonce, &mine.code)
                != (theirs.balance, theirs.nonce, &theirs.code)
            {
                wrong.push(format!(
                    "{address}: holds balance {} nonce {}, prestate {} {}{}",
                    mine.balance,
                    mine.nonce,
                    theirs.balance,
                    theirs.nonce,
                    if mine.code == theirs.code {
                        ""
                    } else {
                        ", code differs"
                    }
                ));
            }
        }
        let Some(account) = world.accounts.get_mut(&address) else {
            continue;
        };
        for (slot, value) in theirs.storage {
            if known.slots.insert((address, slot)) {
                if !value.is_zero() {
                    account.storage.insert(slot, value);
                }
            } else {
                let held = account.storage.get(&slot).copied().unwrap_or_default();
                if held != value {
                    wrong.push(format!(
                        "{address} slot {slot:#x}: holds {held:#x}, prestate {value:#x}"
                    ));
                }
            }
        }
    }
    wrong
}

/// Puts what a transaction the replay doesn't run left in the world.
fn apply(world: &mut World, known: &mut Known, changed: &BTreeMap<Address, State>) {
    for (&address, theirs) in changed {
        known.accounts.insert(address);
        let account = world
            .accounts
            .entry(address)
            .or_insert_with(|| Account::with_code(Rc::new(Code::new(&[], FORK))));
        account.balance = theirs.balance;
        account.nonce = theirs.nonce;
        if account.code.bytes() != theirs.code.as_slice() {
            account.code = Rc::new(Code::new(&theirs.code, FORK));
        }
        for (&slot, &value) in &theirs.storage {
            known.slots.insert((address, slot));
            account.storage.insert(slot, value);
        }
    }
}

fn logs(receipt: &Value) -> Vec<Log> {
    receipt["logs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|log| Log {
            address: address(&log["address"]),
            topics: log["topics"]
                .as_array()
                .unwrap()
                .iter()
                .map(|topic| topic.as_str().unwrap().parse::<B256>().unwrap())
                .collect(),
            data: bytes(&log["data"]),
        })
        .collect()
}

/// The access list, blobs and authorizations `tx` carries, each authority recovered from its
/// signature.
fn lists(tx: &Value) -> TxLists {
    let array = |field: &str| {
        tx.get(field)
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default()
    };
    let access_list = array("accessList")
        .iter()
        .map(|item| {
            let slots = item["storageKeys"]
                .as_array()
                .unwrap()
                .iter()
                .map(word)
                .collect();
            (address(&item["address"]), slots)
        })
        .collect();
    let blob_hashes = array("blobVersionedHashes")
        .iter()
        .map(|hash| hash.as_str().unwrap().parse().unwrap())
        .collect();
    let authorizations = array("authorizationList")
        .iter()
        .map(|auth| {
            let (chain_id, implementation, nonce) = (
                word(&auth["chainId"]),
                address(&auth["address"]),
                number(&auth["nonce"]),
            );
            let digest = ouroboros_expr::crypto::delegation_digest(chain_id, implementation, nonce);
            let parity = u8::try_from(number(&auth["yParity"])).unwrap_or(u8::MAX);
            let authority = ouroboros_expr::crypto::delegation_authority(
                digest,
                parity,
                word(&auth["r"]),
                word(&auth["s"]),
            )
            .ok()
            .map(|word| Address::from_word(B256::from(word)));
            Authorization {
                chain_id,
                address: implementation,
                nonce,
                authority,
            }
        })
        .collect();
    TxLists {
        access_list,
        blob_hashes,
        max_fee_per_blob_gas: tx.get("maxFeePerBlobGas").map_or_default(word),
        authorizations,
    }
}

#[derive(Default)]
struct Tally {
    ran: usize,
    wrong: BTreeMap<&'static str, Vec<String>>,
}

impl Tally {
    fn wrong(&mut self, what: &'static str, message: String) {
        self.wrong.entry(what).or_default().push(message);
    }
}

fn replay_block(dir: &Path, number_: u64, hashes: &BTreeMap<u64, U256>, tally: &mut Tally) {
    let block = read(dir, "block", number_);
    let receipts = read(dir, "receipts", number_);
    let pre = read(dir, "pre", number_);
    let diff = read(dir, "diff", number_);
    let receipts = receipts.as_array().unwrap();
    let blob_basefee = receipts
        .iter()
        .find_map(|receipt| receipt.get("blobGasPrice").map(word))
        .unwrap_or_default();
    let env = Block {
        coinbase: address(&block["miner"]),
        timestamp: word(&block["timestamp"]),
        number: word(&block["number"]),
        prevrandao: word(&block["mixHash"]),
        gas_limit: word(&block["gasLimit"]),
        chain_id: U256::from(1u8),
        basefee: word(&block["baseFeePerGas"]),
        blob_basefee,
    };
    let config = Config {
        hardfork: FORK,
        ..Config::default()
    };
    let mut interp = Interp::new(World::default(), env, config, ());
    for (&number, &hash) in hashes {
        interp.set_block_hash(number, hash);
    }
    let mut known = Known::default();
    for (i, tx) in block["transactions"].as_array().unwrap().iter().enumerate() {
        let hash = tx["hash"].as_str().unwrap();
        let at = format!("{number_} tx {i} {hash}");
        for message in load(&mut interp.world, &mut known, &pre[i]["result"]) {
            tally.wrong("prestate", format!("{at}: {message}"));
        }
        let changed = after(&diff[i]["result"]);
        tally.ran += 1;
        let receipt = &receipts[i];
        let sender = address(&tx["from"]);
        let outcome = interp.transact(&Tx {
            caller: sender,
            origin: sender,
            to: tx["to"]
                .as_str()
                .map_or(To::Create, |to| To::Call(to.parse().unwrap())),
            value: word(&tx["value"]),
            input: bytes(&tx["input"]),
            gas_price: word(&receipt["effectiveGasPrice"]),
            gas_limit: number(&tx["gas"]),
            lists: lists(tx),
        });
        let success = match &outcome {
            Outcome::Halted(Halt::Stop | Halt::Return(_)) => true,
            Outcome::Halted(_) => false,
            other @ (Outcome::Unsupported { .. }
            | Outcome::JumpLimit
            | Outcome::Rejected(_)
            | Outcome::AssertionFailed
            | Outcome::AssumedAway
            | Outcome::Diverged(_)
            | Outcome::Fork(_)) => {
                tally.wrong("outcome", format!("{at}: {other:?}"));
                apply(&mut interp.world, &mut known, &changed);
                continue;
            }
        };
        if success != (number(&receipt["status"]) == 1) {
            tally.wrong(
                "status",
                format!(
                    "{at}: ours {outcome:?}, mainnet status {}",
                    receipt["status"]
                ),
            );
        }
        let used = number(&receipt["gasUsed"]);
        if interp.gas_used != used {
            tally.wrong(
                "gas",
                format!("{at}: ours {}, mainnet {used}", interp.gas_used),
            );
        }
        let expected = logs(receipt);
        if interp.logs != expected {
            let first = interp
                .logs
                .iter()
                .zip(&expected)
                .position(|(mine, theirs)| mine != theirs);
            let shown = first.map(|k| {
                format!(
                    "log {k}: ours {:?}, mainnet {:?}",
                    interp.logs[k], expected[k]
                )
            });
            tally.wrong(
                "logs",
                format!(
                    "{at}: {} logs, mainnet {}; {}",
                    interp.logs.len(),
                    expected.len(),
                    shown.unwrap_or_default()
                ),
            );
        }
        for (&address, theirs) in &changed {
            let mine = ours(&interp.world, address, theirs.storage.keys().copied());
            if &mine != theirs {
                tally.wrong(
                    "state",
                    format!(
                        "{at}: {address} ours vs mainnet: {}",
                        differences(&mine, theirs)
                    ),
                );
            }
        }
        apply(&mut interp.world, &mut known, &changed);
    }
}

#[test]
#[ignore = "needs mainnet blocks: see the module docs"]
fn mainnet_blocks_replay_as_mainnet_ran_them() {
    let dir = PathBuf::from(std::env::var("OUROBOROS_MAINNET").expect("OUROBOROS_MAINNET"));
    let mut numbers: Vec<u64> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|entry| {
            let name = entry.unwrap().file_name().into_string().unwrap();
            name.strip_prefix("block-")?
                .strip_suffix(".json")?
                .parse()
                .ok()
        })
        .collect();
    numbers.sort_unstable();
    // The hashes of the 256 blocks before each block, which `BLOCKHASH` reads.
    let hashes: BTreeMap<u64, U256> = std::fs::read_to_string(dir.join("hashes.txt"))
        .unwrap()
        .lines()
        .map(|line| {
            let (number, hash) = line.split_once(' ').unwrap();
            (number.parse().unwrap(), hash.parse().unwrap())
        })
        .collect();
    let mut tally = Tally::default();
    for &number_ in &numbers {
        replay_block(&dir, number_, &hashes, &mut tally);
    }
    eprintln!("{} blocks, {} transactions run", numbers.len(), tally.ran);
    for (what, messages) in &tally.wrong {
        eprintln!("{what}: {} wrong", messages.len());
        for message in messages.iter().take(12) {
            eprintln!("  {message}");
        }
    }
    assert!(tally.wrong.is_empty(), "the replay disagrees with mainnet");
}
