//! The concrete interpreter against the Ethereum execution-spec tests: the pre-filled
//! `state_tests` and `blockchain_tests` of an `ethereum/execution-specs` `tests@v*` release.
//!
//! A state test runs one transaction on its pre-state ([`state`]); a blockchain test runs its
//! blocks in order on one world, so what a transaction leaves (storage, balances, nonces,
//! destroyed accounts) is what the next one starts from ([`blockchain`]). Each passes when the
//! state it ends in, every account's balance, nonce, code and storage and no other account,
//! matches the fixture's, with what each kind adds besides.
//!
//! The interpreter takes one gas price, so an EIP-1559 transaction runs at its effective price;
//! it checks neither the transaction's nonce, chain id nor signature, as forge doesn't, and
//! checks the sender's funds against that effective price rather than the fee cap.
//!
//! `cargo run --release --example eest -- <fixtures dir> [--filter text] [--fork Cancun]
//! [--jobs N] [--translate-after N] [--failures path]`: the directory holds either kind, and
//! `--fork` names a state test's fork or a blockchain test's network.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::print_stdout,
    clippy::print_stderr,
    clippy::indexing_slicing,
    reason = "a test runner: bad input should stop it loudly, and it reports to the terminal"
)]

mod blockchain;
mod state;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use alloy_primitives::{Address, B256, Bytes, LogData, U256, keccak256};
use ouroboros_concrete::{Account, Authorization, Code, World};
use ouroboros_evm::Hardfork;

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

/// Half the order of secp256k1: an authorization's `s` above it is invalid (EIP-2).
const HALF_N: U256 = U256::from_be_slice(&[
    0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0x5d, 0x57, 0x6e, 0x73, 0x57, 0xa4, 0x50, 0x1d, 0xdf, 0xe9, 0x2f, 0x46, 0x68, 0x1b, 0x20, 0xa0,
]);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Pass,
    /// Expected invalid, and rejected.
    PassRejected,
    /// The interpreter stopped on something it doesn't run, or the fixture holds what the
    /// runner doesn't read.
    Unsupported,
    /// Expected invalid, but the interpreter ran it.
    AcceptedInvalid,
    /// Expected valid, but the interpreter rejected it.
    RejectedValid,
    Status,
    Gas,
    Logs,
    State,
}

struct Result {
    file: PathBuf,
    name: String,
    fork: &'static str,
    index: usize,
    /// The transactions it ran.
    transactions: usize,
    verdict: Verdict,
    detail: String,
}

struct Options {
    filter: Option<String>,
    forks: Vec<String>,
    translate_after: u32,
}

impl Options {
    /// Whether to run `name`, a test in `path`, under `fork`.
    fn runs(&self, path: &Path, name: &str, fork: &str) -> bool {
        self.filter
            .as_ref()
            .is_none_or(|filter| format!("{}::{name}", path.display()).contains(filter.as_str()))
            && (self.forks.is_empty() || self.forks.iter().any(|f| f == fork))
    }
}

/// An account as a fixture expects it.
struct Expected {
    balance: U256,
    nonce: u64,
    code: Bytes,
    storage: BTreeMap<U256, U256>,
}

/// `fake_exponential(1, excess, fraction)` (EIP-4844).
fn blob_basefee(excess: U256, fraction: U256) -> U256 {
    let mut i = U256::from(1);
    let mut output = U256::ZERO;
    let mut accumulator = fraction;
    while !accumulator.is_zero() {
        output += accumulator;
        accumulator = accumulator * excess / (fraction * i);
        i += U256::from(1);
    }
    output / fraction
}

/// The blob base fee's update fraction before a fixture names one: Cancun's, or Prague's
/// (EIP-7691) from Prague on.
fn default_fraction(hardfork: Hardfork) -> U256 {
    U256::from(if hardfork >= Hardfork::Prague {
        5_007_716
    } else {
        3_338_477
    })
}

fn authorization(value: &serde_json::Value) -> Authorization {
    let word = |key: &str| -> U256 {
        let text = value[key]
            .as_str()
            .unwrap_or_else(|| panic!("authorization {key}"));
        text.parse().unwrap()
    };
    let chain_id = word("chainId");
    let address: Address = value["address"].as_str().unwrap().parse().unwrap();
    let nonce = word("nonce");
    let parity = if value.get("yParity").is_some() {
        word("yParity")
    } else {
        word("v")
    };
    let (r, s) = (word("r"), word("s"));
    let nonce_fits = u64::try_from(nonce).ok();
    let authority = nonce_fits.and_then(|nonce| {
        if parity > U256::from(1) || s > HALF_N || r.is_zero() || s.is_zero() {
            return None;
        }
        let digest = ouroboros_expr::crypto::delegation_digest(chain_id, address, nonce);
        let signer = ouroboros_expr::crypto::recover(digest, parity + U256::from(27), r, s);
        (!signer.is_zero()).then(|| Address::from_word(B256::from(signer)))
    });
    Authorization {
        chain_id,
        address,
        // A nonce past 2^64 makes the transaction invalid; the fixture expects that.
        nonce: nonce_fits.unwrap_or(u64::MAX),
        authority,
    }
}

/// An account of a pre-state, its code decoded for `hardfork`.
fn account(
    code: &[u8],
    balance: U256,
    nonce: u64,
    storage: &BTreeMap<U256, U256>,
    hardfork: Hardfork,
) -> Account {
    let mut ours = Account::with_code(Rc::new(Code::new(code, hardfork)));
    ours.balance = balance;
    ours.nonce = nonce;
    ours.storage = storage
        .iter()
        .filter(|(_, v)| !v.is_zero())
        .map(|(&k, &v)| (k, v))
        .collect();
    ours
}

/// The Keccak hash of a list of logs' RLP: the receipt's logs hash.
fn logs_hash(logs: &[ouroboros_concrete::Log]) -> B256 {
    let logs: Vec<alloy_primitives::Log> = logs
        .iter()
        .map(|log| alloy_primitives::Log {
            address: log.address,
            data: LogData::new_unchecked(log.topics.clone(), Bytes::from(log.data.clone())),
        })
        .collect();
    keccak256(alloy_rlp::encode(&logs))
}

/// Whether the post-state `world` is `want`. With `exists`, before EIP-161, an empty account
/// must be there or not as in `want`.
fn compare_state(
    world: &World,
    want: &BTreeMap<Address, Expected>,
    exists: bool,
) -> Option<String> {
    for (address, want) in want {
        let got = world
            .accounts
            .get(address)
            .filter(|_| world.exists(*address));
        let Some(got) = got else {
            if !exists
                && want.balance.is_zero()
                && want.nonce == 0
                && want.code.is_empty()
                && want.storage.values().all(U256::is_zero)
            {
                continue;
            }
            return Some(format!("{address}: missing"));
        };
        if got.balance != want.balance {
            return Some(format!(
                "{address}: balance {}, want {}",
                got.balance, want.balance
            ));
        }
        if got.nonce != want.nonce {
            return Some(format!(
                "{address}: nonce {}, want {}",
                got.nonce, want.nonce
            ));
        }
        if got.code.bytes() != want.code.as_ref() {
            return Some(format!(
                "{address}: code {} bytes, want {}",
                got.code.bytes().len(),
                want.code.len()
            ));
        }
        for (key, value) in &want.storage {
            let have = got.storage.get(key).copied().unwrap_or(U256::ZERO);
            if have != *value {
                return Some(format!(
                    "{address} slot {key:#x}: {have:#x}, want {value:#x}"
                ));
            }
        }
        if let Some((key, value)) = got
            .storage
            .iter()
            .find(|(k, v)| !v.is_zero() && !want.storage.contains_key(k))
        {
            return Some(format!("{address} slot {key:#x}: {value:#x}, want none"));
        }
    }
    // From EIP-161 an empty account the world keeps (one an access list names, or one created
    // and destroyed in the transaction) is one the state trie drops: no instruction tells the
    // two apart, and the interpreter keeps no state root.
    let extra = world.accounts.iter().find(|(address, account)| {
        let empty = account.code.bytes().is_empty()
            && account.nonce == 0
            && account.balance.is_zero()
            && account.storage.iter().all(|(_, v)| v.is_zero());
        (exists || !empty) && world.exists(**address) && !want.contains_key(*address)
    });
    if let Some((address, _)) = extra {
        return Some(format!("{address}: present, want absent"));
    }
    None
}

fn json_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            json_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "json") {
            out.push(path);
        }
    }
}

/// Runs the tests of the fixture at `path`, of either kind.
fn run_file(path: &Path, options: &Options, results: &mut Vec<Result>) {
    let text = std::fs::read_to_string(path).unwrap();
    let raw: serde_json::Value = match serde_json::from_str(&text) {
        Ok(raw) => raw,
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            return;
        }
    };
    let blocks = raw
        .as_object()
        .and_then(|tests| tests.values().next())
        .is_some_and(|test| test.get("blocks").is_some());
    if blocks {
        blockchain::run_file(path, &raw, options, results);
    } else {
        state::run_file(path, &text, &raw, options, results);
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let dir = PathBuf::from(args.next().expect("a fixtures directory"));
    let mut options = Options {
        filter: None,
        forks: Vec::new(),
        translate_after: 0,
    };
    let mut jobs = std::thread::available_parallelism().map_or(1, usize::from);
    let mut failures = None;
    while let Some(flag) = args.next() {
        let mut value = || args.next().expect("a value after the flag");
        match flag.as_str() {
            "--filter" => options.filter = Some(value()),
            "--fork" => options.forks.extend(value().split(',').map(String::from)),
            "--jobs" => jobs = value().parse().unwrap(),
            "--translate-after" => options.translate_after = value().parse().unwrap(),
            "--failures" => failures = Some(PathBuf::from(value())),
            other => panic!("unknown flag {other}"),
        }
    }
    let mut files = Vec::new();
    json_files(&dir, &mut files);
    let next = AtomicUsize::new(0);
    let all = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                let mut mine = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = files.get(i) else { break };
                    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let mut out = Vec::new();
                        run_file(path, &options, &mut out);
                        out
                    }));
                    match caught {
                        Ok(out) => mine.extend(out),
                        Err(_) => eprintln!("panicked in {}", path.display()),
                    }
                }
                all.lock().unwrap().extend(mine);
            });
        }
    });
    let mut results = all.into_inner().unwrap();
    results.sort_by(|a, b| {
        (&a.file, &a.name, a.fork, a.index).cmp(&(&b.file, &b.name, b.fork, b.index))
    });

    let passed = |r: &Result| matches!(r.verdict, Verdict::Pass | Verdict::PassRejected);
    let mut by_verdict: BTreeMap<Verdict, usize> = BTreeMap::new();
    let mut by_fork: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    let mut several = (0, 0);
    for result in &results {
        *by_verdict.entry(result.verdict).or_default() += 1;
        let entry = by_fork.entry(result.fork).or_default();
        entry.0 += 1;
        entry.1 += usize::from(passed(result));
        if result.transactions > 1 {
            several.0 += 1;
            several.1 += usize::from(passed(result));
        }
    }
    println!("{} cases from {} files", results.len(), files.len());
    for (verdict, count) in &by_verdict {
        println!("  {verdict:?}: {count}");
    }
    for (fork, (total, passed)) in &by_fork {
        println!("  {fork}: {passed}/{total}");
    }
    println!("  more than one transaction: {}/{}", several.1, several.0);
    if let Some(path) = failures {
        let mut text = String::new();
        for result in results.iter().filter(|r| !passed(r)) {
            let file = result.file.strip_prefix(&dir).unwrap_or(&result.file);
            let _ = writeln!(
                text,
                "{:?}\t{}\t{}\t{}[{}]\t{}",
                result.verdict,
                result.fork,
                file.display(),
                result.name,
                result.index,
                result.detail
            );
        }
        std::fs::write(path, text).unwrap();
    }
}
