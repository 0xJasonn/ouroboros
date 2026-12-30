//! A chain's state at one block, fetched over JSON-RPC as the interpreters ask for it: the
//! symbolic engine, the concrete interpreter and the fuzzers built on it all read one [`Fork`],
//! so a counterexample's replay sees the state its path saw. State at a block never changes, so
//! everything fetched is kept, in memory for the run and on disk for the next one; the answers
//! don't depend on which path asked first.

mod rpc;

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

use alloy_primitives::{Address, B256, Bytes, U256, hex};
use serde_json::{Map, Value, json};

use rpc::Client;

/// Slots per `eth_getStorageValues` call: reth's cap (`DEFAULT_MAX_STORAGE_VALUES_SLOTS`).
const STORAGE_VALUES: usize = 1024;

/// Why a fetch failed. The interpreters end the path that needed the value, never read a zero.
#[derive(Clone, Debug, PartialEq, Eq, thiserror::Error)]
pub enum FetchError {
    #[error("RPC request failed: {0}")]
    Transport(String),
    #[error("RPC error: {0}")]
    Rpc(String),
    #[error("RPC method not offered: {0}")]
    Unsupported(String),
    #[error("malformed RPC reply: {0}")]
    Malformed(String),
    #[error("fork cache {0}")]
    Cache(String),
}

/// The block the fork is at, as the interpreters' block environment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockEnv {
    pub chain_id: u64,
    pub number: u64,
    pub timestamp: U256,
    pub coinbase: Address,
    /// `mixHash`, which is `PREVRANDAO` since the merge.
    pub prevrandao: B256,
    pub gas_limit: U256,
    /// Zero before London.
    pub base_fee: U256,
}

/// An account as the chain has it at the fork's block.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Remote {
    pub code: Bytes,
    pub balance: U256,
    pub nonce: u64,
}

impl Remote {
    /// Whether EIP-161 counts the account as absent: no code, balance or nonce.
    pub fn is_empty(&self) -> bool {
        self.code.is_empty() && self.balance.is_zero() && self.nonce == 0
    }
}

/// What has been fetched so far.
#[derive(Default)]
struct Known {
    accounts: BTreeMap<Address, Remote>,
    slots: BTreeMap<(Address, U256), U256>,
    /// Whether something was fetched since the cache file was read or last written.
    fresh: bool,
}

pub struct Fork {
    /// None for [`Fork::offline`].
    client: Option<Client>,
    block: BlockEnv,
    known: Mutex<Known>,
    file: Option<PathBuf>,
    /// Whether the endpoint has `eth_getStorageValues`, until it says it doesn't.
    storage_values: AtomicBool,
    /// Likewise `eth_getAccountInfo`.
    account_info: AtomicBool,
}

impl std::fmt::Debug for Fork {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Fork")
            .field("block", &self.block)
            .finish_non_exhaustive()
    }
}

impl Fork {
    /// The state of the chain at `url` at block `number`, or at its latest block, pinned once
    /// here. With `cache_dir`, what earlier runs fetched at that block is read from
    /// `<cache_dir>/<chain id>/<block>.json`, and [`Fork::save`] writes it back there.
    pub fn open(
        url: &str,
        number: Option<u64>,
        cache_dir: Option<&Path>,
    ) -> Result<Self, FetchError> {
        let client = Client::new(url);
        let tag = number.map_or_else(|| "latest".to_owned(), quantity);
        let replies = client.batch(&[
            ("eth_chainId", json!([])),
            ("eth_getBlockByNumber", json!([tag, false])),
        ])?;
        let [chain_id, block] =
            <[Value; 2]>::try_from(replies).map_err(|_| malformed("block reply"))?;
        let block = block_env(u64_of(&chain_id)?, &block)?;
        let file = cache_dir.map(|dir| {
            dir.join(block.chain_id.to_string())
                .join(format!("{}.json", block.number))
        });
        let known = match &file {
            Some(file) => load(file, &block)?,
            None => Known::default(),
        };
        Ok(Self {
            client: Some(client),
            block,
            known: Mutex::new(known),
            file,
            storage_values: AtomicBool::new(true),
            account_info: AtomicBool::new(true),
        })
    }

    /// A fork that holds `accounts` and `slots` at `block` and fetches nothing: a read of
    /// anything else fails as an unreachable endpoint would. For tests, and for runs that must
    /// not touch the network.
    pub fn offline(
        block: BlockEnv,
        accounts: impl IntoIterator<Item = (Address, Remote)>,
        slots: impl IntoIterator<Item = ((Address, U256), U256)>,
    ) -> Self {
        let known = Known {
            accounts: accounts.into_iter().collect(),
            slots: slots.into_iter().collect(),
            fresh: false,
        };
        Self {
            client: None,
            block,
            known: Mutex::new(known),
            file: None,
            storage_values: AtomicBool::new(false),
            account_info: AtomicBool::new(false),
        }
    }

    pub fn block(&self) -> &BlockEnv {
        &self.block
    }

    /// What the fork has fetched. A panic while it was held left it whole: each write is one
    /// insert or flag.
    fn known(&self) -> MutexGuard<'_, Known> {
        self.known.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The account at `address`, fetched with one request on first use.
    pub fn account(&self, address: Address) -> Result<Remote, FetchError> {
        if let Some(account) = self.known().accounts.get(&address) {
            return Ok(account.clone());
        }
        let at = [address.to_string(), quantity(self.block.number)];
        let account = match self.account_info(&at) {
            Err(FetchError::Unsupported(_)) => {
                self.account_info.store(false, Ordering::Relaxed);
                self.account_info(&at)?
            }
            other => other?,
        };
        let mut known = self.known();
        known.accounts.insert(address, account.clone());
        known.fresh = true;
        Ok(account)
    }

    /// The account at `at` (address, block) with one `eth_getAccountInfo` call, reth's (and
    /// what foundry-fork-db asks first), or with three calls on endpoints without it.
    fn account_info(&self, at: &[String; 2]) -> Result<Remote, FetchError> {
        if self.account_info.load(Ordering::Relaxed) {
            let replies = self.batch(&[("eth_getAccountInfo", json!(at))])?;
            let [info] = <[Value; 1]>::try_from(replies).map_err(|_| malformed("account reply"))?;
            let field = |name: &str| {
                info.get(name)
                    .ok_or_else(|| malformed(&format!("account info without {name}")))
            };
            return Ok(Remote {
                code: bytes_of(field("code")?)?,
                balance: u256_of(field("balance")?)?,
                nonce: u64_of(field("nonce")?)?,
            });
        }
        let replies = self.batch(&[
            ("eth_getCode", json!(at)),
            ("eth_getBalance", json!(at)),
            ("eth_getTransactionCount", json!(at)),
        ])?;
        let [code, balance, nonce] =
            <[Value; 3]>::try_from(replies).map_err(|_| malformed("account reply"))?;
        Ok(Remote {
            code: bytes_of(&code)?,
            balance: u256_of(&balance)?,
            nonce: u64_of(&nonce)?,
        })
    }

    /// Slot `key` of `address`.
    pub fn slot(&self, address: Address, key: U256) -> Result<U256, FetchError> {
        let [value] = <[U256; 1]>::try_from(self.slots(address, &[key])?)
            .map_err(|_| malformed("slot reply"))?;
        Ok(value)
    }

    /// Slots `keys` of `address`, in their order; the ones not yet known are fetched
    /// together, in as few requests as the endpoint allows.
    pub fn slots(&self, address: Address, keys: &[U256]) -> Result<Vec<U256>, FetchError> {
        let missing: Vec<U256> = {
            let known = self.known();
            let mut missing: Vec<U256> = keys
                .iter()
                .copied()
                .filter(|&key| !known.slots.contains_key(&(address, key)))
                .collect();
            missing.sort_unstable();
            missing.dedup();
            missing
        };
        let mut rest = missing.as_slice();
        while self.storage_values.load(Ordering::Relaxed) && !rest.is_empty() {
            let (chunk, after) = rest.split_at(rest.len().min(STORAGE_VALUES));
            match self.storage_values(address, chunk) {
                Ok(values) => self.learn(address, chunk, &values),
                Err(FetchError::Unsupported(_)) => {
                    self.storage_values.store(false, Ordering::Relaxed);
                    break;
                }
                Err(e) => return Err(e),
            }
            rest = after;
        }
        if !rest.is_empty() {
            let number = quantity(self.block.number);
            let calls: Vec<(&str, Value)> = rest
                .iter()
                .map(|key| {
                    (
                        "eth_getStorageAt",
                        json!([address.to_string(), word(*key), number]),
                    )
                })
                .collect();
            let values = self
                .batch(&calls)?
                .iter()
                .map(u256_of)
                .collect::<Result<Vec<U256>, FetchError>>()?;
            self.learn(address, rest, &values);
        }
        let known = self.known();
        keys.iter()
            .map(|key| {
                known
                    .slots
                    .get(&(address, *key))
                    .copied()
                    .ok_or_else(|| malformed("a slot not fetched"))
            })
            .collect()
    }

    /// Slots `keys` of `address` with one `eth_getStorageValues` call (reth's, after
    /// execution-apis#752), which public endpoints charge far less for than a batch of
    /// `eth_getStorageAt`.
    fn storage_values(&self, address: Address, keys: &[U256]) -> Result<Vec<U256>, FetchError> {
        let keys: Vec<String> = keys.iter().map(|key| word(*key)).collect();
        let request = Value::Object(Map::from_iter([(address.to_string(), json!(keys))]));
        let replies = self.batch(&[(
            "eth_getStorageValues",
            json!([request, quantity(self.block.number)]),
        )])?;
        let [reply] =
            <[Value; 1]>::try_from(replies).map_err(|_| malformed("storage values reply"))?;
        let Value::Object(reply) = reply else {
            return Err(malformed("a storage values reply that is not an object"));
        };
        let values = reply
            .iter()
            .find(|(key, _)| key.parse::<Address>().ok() == Some(address))
            .and_then(|(_, values)| values.as_array())
            .ok_or_else(|| malformed("a storage values reply without the address"))?;
        if values.len() != keys.len() {
            return Err(malformed(&format!(
                "{} storage values for {} slots",
                values.len(),
                keys.len()
            )));
        }
        values.iter().map(u256_of).collect()
    }

    fn learn(&self, address: Address, keys: &[U256], values: &[U256]) {
        let mut known = self.known();
        for (key, value) in keys.iter().zip(values) {
            known.slots.insert((address, *key), *value);
        }
        known.fresh = true;
    }

    /// The HTTP requests made so far, opening included.
    pub fn requests(&self) -> usize {
        self.client.as_ref().map_or(0, Client::requests)
    }

    /// Writes what was fetched to the cache file, if there is one and something is new.
    pub fn save(&self) -> Result<(), FetchError> {
        let Some(file) = &self.file else {
            return Ok(());
        };
        let known = self.known();
        if !known.fresh {
            return Ok(());
        }
        let text = to_json(&self.block, &known).to_string();
        drop(known);
        let write = || -> io::Result<()> {
            if let Some(dir) = file.parent() {
                fs::create_dir_all(dir)?;
            }
            // Written whole and renamed, so a run that dies midway leaves the old file.
            let partial = file.with_extension("json.partial");
            fs::write(&partial, text)?;
            fs::rename(&partial, file)
        };
        write().map_err(|e| FetchError::Cache(format!("{}: {e}", file.display())))?;
        self.known().fresh = false;
        Ok(())
    }

    fn batch(&self, calls: &[(&str, Value)]) -> Result<Vec<Value>, FetchError> {
        let Some(client) = &self.client else {
            let asked: Vec<String> = calls
                .iter()
                .map(|(method, params)| format!("{method} {params}"))
                .collect();
            return Err(FetchError::Transport(format!(
                "an offline fork has no endpoint for {}",
                asked.join(", ")
            )));
        };
        client.batch(calls)
    }
}

fn block_env(chain_id: u64, block: &Value) -> Result<BlockEnv, FetchError> {
    if block.is_null() {
        return Err(FetchError::Rpc("no such block".into()));
    }
    let field = |name: &str| {
        block
            .get(name)
            .ok_or_else(|| malformed(&format!("block without {name}")))
    };
    Ok(BlockEnv {
        chain_id,
        number: u64_of(field("number")?)?,
        timestamp: u256_of(field("timestamp")?)?,
        coinbase: address_of(field("miner")?)?,
        prevrandao: b256_of(field("mixHash")?)?,
        gas_limit: u256_of(field("gasLimit")?)?,
        base_fee: block.get("baseFeePerGas").map_or(Ok(U256::ZERO), u256_of)?,
    })
}

/// The cache file's contents: the block it is for, then accounts and slots by address.
fn to_json(block: &BlockEnv, known: &Known) -> Value {
    let accounts: Map<String, Value> = known
        .accounts
        .iter()
        .map(|(address, account)| {
            let entry = json!({"code": account.code.to_string(), "balance": hex_of(account.balance), "nonce": account.nonce});
            (address.to_string(), entry)
        })
        .collect();
    let mut slots: BTreeMap<Address, Map<String, Value>> = BTreeMap::new();
    for ((address, key), value) in &known.slots {
        slots
            .entry(*address)
            .or_default()
            .insert(word(*key), json!(word(*value)));
    }
    let slots: Map<String, Value> = slots
        .into_iter()
        .map(|(address, slots)| (address.to_string(), Value::Object(slots)))
        .collect();
    json!({"number": block.number, "header": header(block),
           "accounts": accounts, "slots": slots})
}

/// What the cache file at `file` holds for `block`; nothing when there is no file. A file for
/// another block (same chain and number, different header) is an error.
fn load(file: &Path, block: &BlockEnv) -> Result<Known, FetchError> {
    let text = match fs::read_to_string(file) {
        Ok(text) => text,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Known::default()),
        Err(e) => return Err(FetchError::Cache(format!("{}: {e}", file.display()))),
    };
    let bad = |what: &str| FetchError::Cache(format!("{}: {what}", file.display()));
    let value: Value = serde_json::from_str(&text).map_err(|e| bad(&e.to_string()))?;
    if value.get("number").and_then(Value::as_u64) != Some(block.number)
        || value.get("header") != Some(&header(block))
    {
        return Err(bad("is for another block"));
    }
    let mut known = Known::default();
    let object = |v: Option<&Value>| {
        v.and_then(Value::as_object)
            .cloned()
            .ok_or_else(|| bad("missing a section"))
    };
    for (address, account) in object(value.get("accounts"))? {
        let address = address.parse().map_err(|_| bad("bad address"))?;
        let field = |name: &str| {
            account
                .get(name)
                .ok_or_else(|| bad("account without a field"))
        };
        let account = Remote {
            code: bytes_of(field("code")?).map_err(|_| bad("bad code"))?,
            balance: u256_of(field("balance")?).map_err(|_| bad("bad balance"))?,
            nonce: field("nonce")?.as_u64().ok_or_else(|| bad("bad nonce"))?,
        };
        known.accounts.insert(address, account);
    }
    for (address, slots) in object(value.get("slots"))? {
        let address: Address = address.parse().map_err(|_| bad("bad address"))?;
        for (key, value) in slots.as_object().ok_or_else(|| bad("bad slots"))? {
            let key = u256_of(&json!(key)).map_err(|_| bad("bad slot key"))?;
            known.slots.insert(
                (address, key),
                u256_of(value).map_err(|_| bad("bad slot value"))?,
            );
        }
    }
    Ok(known)
}

/// What identifies the block in the cache file beside its number: a reorged block differs here.
fn header(block: &BlockEnv) -> Value {
    json!({"timestamp": hex_of(block.timestamp), "miner": block.coinbase.to_string(), "mix_hash": block.prevrandao.to_string()})
}

fn hex_of(n: U256) -> String {
    format!("{n:#x}")
}

fn malformed(what: &str) -> FetchError {
    FetchError::Malformed(what.to_owned())
}

fn quantity(n: u64) -> String {
    format!("{n:#x}")
}

/// A 32-byte word as `eth_getStorageAt` takes and gives it.
fn word(n: U256) -> String {
    B256::from(n).to_string()
}

fn str_of(value: &Value) -> Result<&str, FetchError> {
    value
        .as_str()
        .ok_or_else(|| malformed(&format!("expected a hex string, got {value}")))
}

fn u256_of(value: &Value) -> Result<U256, FetchError> {
    let text = str_of(value)?;
    let digits = text
        .strip_prefix("0x")
        .ok_or_else(|| malformed(&format!("no 0x prefix: {text}")))?;
    U256::from_str_radix(if digits.is_empty() { "0" } else { digits }, 16)
        .map_err(|e| malformed(&format!("{text}: {e}")))
}

fn u64_of(value: &Value) -> Result<u64, FetchError> {
    let n = u256_of(value)?;
    u64::try_from(n).map_err(|_| malformed(&format!("{n} does not fit 64 bits")))
}

fn bytes_of(value: &Value) -> Result<Bytes, FetchError> {
    let text = str_of(value)?;
    hex::decode(text)
        .map(Bytes::from)
        .map_err(|e| malformed(&format!("{e}")))
}

fn b256_of(value: &Value) -> Result<B256, FetchError> {
    let text = str_of(value)?;
    text.parse()
        .map_err(|_| malformed(&format!("not 32 bytes: {text}")))
}

fn address_of(value: &Value) -> Result<Address, FetchError> {
    let text = str_of(value)?;
    text.parse()
        .map_err(|_| malformed(&format!("not an address: {text}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quantities_parse_with_and_without_digits() {
        assert_eq!(u256_of(&json!("0x0")).unwrap(), U256::ZERO);
        assert_eq!(u256_of(&json!("0x")).unwrap(), U256::ZERO);
        assert_eq!(u64_of(&json!("0x1a")).unwrap(), 26);
        assert!(u256_of(&json!("1a")).is_err());
        assert!(u256_of(&json!(26)).is_err());
        assert!(u64_of(&json!("0x10000000000000000")).is_err());
    }

    #[test]
    fn a_word_is_32_bytes_of_hex() {
        assert_eq!(word(U256::from(1)), format!("0x{}1", "0".repeat(63)));
    }

    #[test]
    fn an_account_with_nothing_is_empty() {
        assert!(Remote::default().is_empty());
        assert!(
            !Remote {
                nonce: 1,
                ..Remote::default()
            }
            .is_empty()
        );
    }

    #[test]
    fn a_null_block_does_not_exist() {
        assert!(matches!(
            block_env(1, &Value::Null),
            Err(FetchError::Rpc(_))
        ));
    }

    #[test]
    fn a_block_before_london_has_no_base_fee() {
        let block = json!({"number": "0x1", "timestamp": "0x2", "miner": format!("{}", Address::ZERO),
                           "mixHash": format!("{}", B256::ZERO), "gasLimit": "0x3"});
        assert_eq!(block_env(1, &block).unwrap().base_fee, U256::ZERO);
    }
}
