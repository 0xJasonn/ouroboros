//! The concrete interpreter against geth and evmone, each run as its t8n tool (the state
//! transition protocol both implement: a pre-state, a block environment and transactions in,
//! receipts and a post-state out), on the programs of the evm2 differential
//! (`differential.rs`). Compared: whether
//! the transaction is accepted, whether it succeeds, gas used, logs, and afterwards the
//! storage and balances of the accounts involved.
//!
//! Ignored by default, since it needs the two tools:
//!
//! ```text
//! OUROBOROS_GETH_EVM=/path/to/geth-1.17.10/evm \
//! OUROBOROS_EVMONE=/path/to/evmone-0.25.0/bin/evmone \
//!   cargo nextest run -p ouroboros-concrete --test t8n --run-ignored only
//! ```
//!
//! evmone loads `libevmone` from `../lib` next to its binary, as its release archive lays them
//! out. Blocks from Prague on call system contracts, so the pre-state holds them
//! (`SYSTEM_CONTRACTS`, the code geth 1.17.10 ships in `params/protocol_params.go`).

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use alloy_primitives::{Address, B256, U256, address, hex};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Log, Outcome, Semantics, Tx as ConcreteTx, TxLists,
    World,
};
use ouroboros_evm::Hardfork;
use proptest::prelude::*;
use serde_json::{Value, json};

#[expect(dead_code, reason = "the evm2 differential uses more of it")]
mod programs;
use programs::{
    CALLEE, CALLER_BALANCE, EMPTY, TARGET, Tx, assemble, branch_condition, call_site, caller_code,
    constant_operand, item, raw_code, tx, word,
};

/// The t8n tools sign with this key; the transaction comes from its address.
const SECRET_KEY: &str = "0x45a915e4d060149eb4365960e6a7a45f334393093061116b197e3240065ff2d8";
const SENDER: Address = address!("0xa94f5374fce5edbc8e2a8697c15331677e6ebf0b");
const CHAIN_ID: u64 = 1;
const MEMORY_LIMIT: usize = 1 << 20;
const JUMP_LIMIT: u64 = 10_000;

/// Beacon roots (EIP-4788), history storage (EIP-2935), withdrawal and consolidation
/// requests (EIP-7002, EIP-7251): address and runtime code.
const SYSTEM_CONTRACTS: &[(&str, &str)] = &[
    (
        "0x000f3df6d732807ef1319fb7b8bb8522d0beac02",
        "0x3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500",
    ),
    (
        "0x0000f90827f1c53a10cb7a02335b175320002935",
        "0x3373fffffffffffffffffffffffffffffffffffffffe14604657602036036042575f35600143038111604257611fff81430311604257611fff9006545f5260205ff35b5f5ffd5b5f35611fff60014303065500",
    ),
    (
        "0x00000961ef480eb55e80d19ad83579a64c007002",
        "0x3373fffffffffffffffffffffffffffffffffffffffe1460cb5760115f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff146101f457600182026001905f5b5f82111560685781019083028483029004916001019190604d565b909390049250505036603814608857366101f457346101f4575f5260205ff35b34106101f457600154600101600155600354806003026004013381556001015f35815560010160203590553360601b5f5260385f601437604c5fa0600101600355005b6003546002548082038060101160df575060105b5f5b8181146101835782810160030260040181604c02815460601b8152601401816001015481526020019060020154807fffffffffffffffffffffffffffffffff00000000000000000000000000000000168252906010019060401c908160381c81600701538160301c81600601538160281c81600501538160201c81600401538160181c81600301538160101c81600201538160081c81600101535360010160e1565b910180921461019557906002556101a0565b90505f6002555f6003555b5f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff14156101cd57505f5b6001546002828201116101e25750505f6101e8565b01600290035b5f555f600155604c025ff35b5f5ffd",
    ),
    (
        "0x0000bbddc7ce488642fb579f8b00f3a590007251",
        "0x3373fffffffffffffffffffffffffffffffffffffffe1460d35760115f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1461019a57600182026001905f5b5f82111560685781019083028483029004916001019190604d565b9093900492505050366060146088573661019a573461019a575f5260205ff35b341061019a57600154600101600155600354806004026004013381556001015f358155600101602035815560010160403590553360601b5f5260605f60143760745fa0600101600355005b6003546002548082038060021160e7575060025b5f5b8181146101295782810160040260040181607402815460601b815260140181600101548152602001816002015481526020019060030154905260010160e9565b910180921461013b5790600255610146565b90505f6002555f6003555b5f54807fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff141561017357505f5b6001546001828201116101885750505f61018e565b01600190035b5f555f6001556074025ff35b5f5ffd",
    ),
];

/// A t8n tool: geth's `evm` or `evmone`, from the environment variable that names it.
struct Tool {
    name: &'static str,
    path: PathBuf,
}

impl Tool {
    fn from_env(name: &'static str, var: &str) -> Self {
        let path = std::env::var_os(var)
            .unwrap_or_else(|| panic!("set {var} to {name}'s binary (see the module docs)"));
        Self {
            name,
            path: PathBuf::from(path),
        }
    }

    fn command(&self) -> Command {
        let mut command = Command::new(&self.path);
        if self.name == "evmone"
            && let Some(lib) = self.path.parent().and_then(Path::parent)
        {
            command.env("LD_LIBRARY_PATH", lib.join("lib"));
        }
        command
    }
}

/// How a transaction ended, in what the t8n receipts and post-state tell.
#[derive(Debug, PartialEq, Eq)]
enum Ended {
    Rejected,
    Ran(Box<Ran>),
}

#[derive(Debug, PartialEq, Eq)]
struct Ran {
    success: bool,
    gas_used: u64,
    logs: Vec<Log>,
    /// Nonzero storage of the target and the callee.
    storage: [BTreeMap<U256, U256>; 2],
    /// The sender's, the coinbase's, the target's and the callee's balances.
    balances: [U256; 4],
}

/// The block the tools and the interpreter share: the generated one, with its number and
/// timestamp brought into `u64` (t8n's range), the number at least 1, as a block after
/// genesis, and its gas limit at most `i64::MAX`: evmone 0.25 reads the limit as signed and
/// rejects every transaction under a larger one (`GAS_ALLOWANCE_EXCEEDED`).
fn block_of(tx: &Tx) -> (u64, u64, u64) {
    let number = tx.number.as_limbs()[0] % (1 << 32) + 1;
    let timestamp = tx.timestamp.as_limbs()[0] % (1 << 40);
    let gas_limit = tx.gas_limit.min(i64::MAX.cast_unsigned());
    (number, timestamp, gas_limit)
}

fn ours(code: &[u8], callee: &[u8], tx: &Tx) -> Option<Ended> {
    let code_of = |bytes: &[u8]| Rc::new(Code::new(bytes, Hardfork::Osaka));
    let mut world = World::default();
    world
        .accounts
        .insert(TARGET, Account::with_code(code_of(code)));
    if !callee.is_empty() {
        world
            .accounts
            .insert(CALLEE, Account::with_code(code_of(callee)));
    }
    world
        .accounts
        .insert(EMPTY, Account::with_code(code_of(&[])));
    let mut sender = Account::with_code(code_of(&[]));
    sender.balance = CALLER_BALANCE;
    world.accounts.insert(SENDER, sender);
    for &(address, runtime) in SYSTEM_CONTRACTS {
        world.accounts.insert(
            address.parse().unwrap(),
            Account::with_code(code_of(&hex::decode(runtime).unwrap())),
        );
    }
    let (number, timestamp, gas_limit) = block_of(tx);
    let block = Block {
        coinbase: tx.coinbase,
        timestamp: U256::from(timestamp),
        number: U256::from(number),
        prevrandao: tx.prevrandao.into(),
        gas_limit: U256::from(gas_limit),
        chain_id: U256::from(CHAIN_ID),
        basefee: U256::from(tx.basefee),
        blob_basefee: U256::from(1u8),
    };
    let config = Config {
        memory_limit: MEMORY_LIMIT,
        jump_limit: JUMP_LIMIT,
        hardfork: Hardfork::Osaka,
        code_size_limit: 0x6000,
        cheatcodes: false,
        tx_gas_cap: true,
        isolate: false,
        one_test: false,
        semantics: Semantics::Forge,
        // The fast loop from the first run, so these compare its translation.
        translate_after: 0,
    };
    let mut interp = Interp::new(world, block, config, ());
    let outcome = interp.transact(&ConcreteTx {
        caller: SENDER,
        origin: SENDER,
        to: ouroboros_concrete::To::Call(TARGET),
        value: tx.value,
        input: tx.calldata.clone(),
        gas_price: U256::from(tx.gas_price),
        gas_limit: tx.gas,
        lists: TxLists::default(),
    });
    let success = match outcome {
        Outcome::Halted(Halt::MemoryLimit)
        | Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::AssertionFailed
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_) => {
            return None;
        }
        Outcome::Rejected(_) => return Some(Ended::Rejected),
        Outcome::Halted(halt) => matches!(halt, Halt::Stop | Halt::Return(_)),
    };
    let accounts = &interp.world.accounts;
    let storage = [TARGET, CALLEE].map(|address| {
        accounts.get(&address).map_or_default(|account| {
            account
                .storage
                .iter()
                .filter(|(_, v)| !v.is_zero())
                .map(|(&k, &v)| (k, v))
                .collect()
        })
    });
    let balances = [SENDER, tx.coinbase, TARGET, CALLEE].map(|address| {
        accounts
            .get(&address)
            .map_or(U256::ZERO, |account| account.balance)
    });
    Some(Ended::Ran(Box::new(Ran {
        success,
        gas_used: interp.gas_used,
        logs: interp.logs.clone(),
        storage,
        balances,
    })))
}

fn hex_word(value: U256) -> String {
    format!("{value:#x}")
}

fn account_json(code: &[u8], balance: U256, nonce: u64) -> Value {
    json!({
        "balance": hex_word(balance),
        "nonce": format!("{nonce:#x}"),
        "code": format!("0x{}", hex::encode(code)),
        "storage": {},
    })
}

/// A directory of its own for each run, under the system's temporary directory.
fn run_dir(tool: &str) -> PathBuf {
    static RUNS: AtomicU64 = AtomicU64::new(0);
    let n = RUNS.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("ouroboros-t8n-{}-{tool}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn word_of(value: &Value) -> U256 {
    value.as_str().map_or(U256::ZERO, |s| s.parse().unwrap())
}

fn theirs(tool: &Tool, code: &[u8], callee: &[u8], tx: &Tx) -> Ended {
    let mut alloc = serde_json::Map::new();
    let mut put = |address: Address, account: Value| {
        alloc.insert(format!("{address:#x}"), account);
    };
    put(TARGET, account_json(code, U256::ZERO, 0));
    if !callee.is_empty() {
        put(CALLEE, account_json(callee, U256::ZERO, 0));
    }
    put(EMPTY, account_json(&[], U256::ZERO, 0));
    put(SENDER, account_json(&[], CALLER_BALANCE, 0));
    for &(address, runtime) in SYSTEM_CONTRACTS {
        put(
            address.parse().unwrap(),
            account_json(&hex::decode(runtime).unwrap(), U256::ZERO, 1),
        );
    }
    let (number, timestamp, gas_limit) = block_of(tx);
    let env = json!({
        "currentCoinbase": format!("{:#x}", tx.coinbase),
        "currentGasLimit": format!("{gas_limit:#x}"),
        "currentNumber": format!("{number:#x}"),
        "currentTimestamp": format!("{timestamp:#x}"),
        "currentRandom": format!("{:#x}", tx.prevrandao),
        "currentDifficulty": "0x0",
        "currentBaseFee": format!("{:#x}", tx.basefee),
        "currentExcessBlobGas": "0x0",
        "withdrawals": [],
        "parentBeaconBlockRoot": format!("{:#x}", B256::ZERO),
    });
    let txs = json!([{
        "type": "0x0",
        "chainId": format!("{CHAIN_ID:#x}"),
        "nonce": "0x0",
        "gasPrice": format!("{:#x}", tx.gas_price),
        "gas": format!("{:#x}", tx.gas),
        "to": format!("{TARGET:#x}"),
        "value": hex_word(tx.value),
        "input": format!("0x{}", hex::encode(&tx.calldata)),
        "v": "0x0",
        "r": "0x0",
        "s": "0x0",
        "secretKey": SECRET_KEY,
        "sender": format!("{SENDER:#x}"),
        "protected": true,
    }]);
    let dir = run_dir(tool.name);
    for (file, value) in [
        ("alloc.json", &Value::Object(alloc)),
        ("env.json", &env),
        ("txs.json", &txs),
    ] {
        std::fs::write(dir.join(file), value.to_string()).unwrap();
    }
    let output = tool
        .command()
        .current_dir(&dir)
        .args([
            "t8n",
            "--state.fork",
            "Osaka",
            "--state.chainid",
            &CHAIN_ID.to_string(),
            "--input.alloc",
            "alloc.json",
            "--input.env",
            "env.json",
            "--input.txs",
            "txs.json",
            "--output.basedir",
            "out",
            "--output.result",
            "result.json",
            "--output.alloc",
            "alloc.json",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{} failed: {}",
        tool.name,
        String::from_utf8_lossy(&output.stderr)
    );
    let read = |file: &str| -> Value {
        serde_json::from_slice(&std::fs::read(dir.join("out").join(file)).unwrap()).unwrap()
    };
    let (result, post) = (read("result.json"), read("alloc.json"));
    std::fs::remove_dir_all(&dir).unwrap();
    if result["rejected"].as_array().is_some_and(|r| !r.is_empty()) {
        return Ended::Rejected;
    }
    let receipt = &result["receipts"][0];
    let logs = receipt["logs"].as_array().map_or_default(|logs| {
        logs.iter()
            .map(|log| Log {
                address: log["address"].as_str().unwrap().parse().unwrap(),
                topics: log["topics"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|t| t.as_str().unwrap().parse().unwrap())
                    .collect(),
                data: hex::decode(log["data"].as_str().unwrap()).unwrap(),
            })
            .collect()
    });
    // Accounts whose keys are any spelling of an address: geth lowercases, evmone too, but
    // compare by parsed address to be sure.
    let account = |address: Address| -> Option<&Value> {
        post.as_object()
            .unwrap()
            .iter()
            .find(|(key, _)| key.parse::<Address>().ok() == Some(address))
            .map(|(_, account)| account)
    };
    let storage = [TARGET, CALLEE].map(|address| {
        account(address)
            .and_then(|account| account["storage"].as_object())
            .map_or_default(|slots| {
                slots
                    .iter()
                    .map(|(k, v)| (k.parse::<U256>().unwrap(), word_of(v)))
                    .filter(|(_, v)| !v.is_zero())
                    .collect()
            })
    });
    let balances = [SENDER, tx.coinbase, TARGET, CALLEE]
        .map(|address| account(address).map_or(U256::ZERO, |account| word_of(&account["balance"])));
    Ended::Ran(Box::new(Ran {
        success: receipt["status"].as_str() == Some("0x1"),
        gas_used: u64::try_from(word_of(&receipt["gasUsed"])).unwrap(),
        logs,
        storage,
        balances,
    }))
}

fn check(code: &[u8], callee: &[u8], tx: &Tx) -> Result<(), TestCaseError> {
    // Code starting with 0xEF can't be deployed (EIP-3541), and evmone refuses it in a
    // pre-state.
    prop_assume!(code.first() != Some(&0xef) && callee.first() != Some(&0xef));
    let Some(ours) = ours(code, callee, tx) else {
        return Err(TestCaseError::reject("a limit, or not run yet"));
    };
    let context = format!("code {} callee {}", hex::encode(code), hex::encode(callee));
    for tool in [
        Tool::from_env("geth", "OUROBOROS_GETH_EVM"),
        Tool::from_env("evmone", "OUROBOROS_EVMONE"),
    ] {
        let theirs = theirs(&tool, code, callee, tx);
        prop_assert_eq!(&ours, &theirs, "{}, {}", tool.name, &context);
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    #[ignore = "runs geth's and evmone's t8n tools; see the module docs"]
    fn programs_match_geth_and_evmone(
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(item(), 1..60),
        tx in tx(),
    ) {
        check(&assemble(&prelude, &items), &[], &tx)?;
    }

    #[test]
    #[ignore = "runs geth's and evmone's t8n tools; see the module docs"]
    fn calls_match_geth_and_evmone(
        sites in prop::collection::vec(call_site(), 1..=3),
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(item(), 1..60),
        tx in tx(),
    ) {
        check(&caller_code(&sites), &assemble(&prelude, &items), &tx)?;
    }

    #[test]
    #[ignore = "runs geth's and evmone's t8n tools; see the module docs"]
    fn constant_operands_match_geth_and_evmone(
        groups in prop::collection::vec(constant_operand(), 1..24),
        tx in tx(),
    ) {
        let items: Vec<_> = groups.into_iter().flatten().collect();
        check(&assemble(&[], &items), &[], &tx)?;
    }

    #[test]
    #[ignore = "runs geth's and evmone's t8n tools; see the module docs"]
    fn fused_branch_conditions_match_geth_and_evmone(
        groups in prop::collection::vec(branch_condition(), 1..24),
        tx in tx(),
    ) {
        let items: Vec<_> = groups.into_iter().flatten().collect();
        check(&assemble(&[], &items), &[], &tx)?;
    }

    #[test]
    #[ignore = "runs geth's and evmone's t8n tools; see the module docs"]
    fn raw_bytecode_matches_geth_and_evmone(code in raw_code(), tx in tx()) {
        check(&code, &[], &tx)?;
    }
}
