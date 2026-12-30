//! Blockchain tests: a test's blocks run in order on one world, each transaction on what the
//! one before it left, so a block carries state between transactions as a chain does: warm
//! accounts and slots reset, transient storage emptied, and an account a transaction created
//! is no longer one `SELFDESTRUCT` deletes (EIP-6780). Between transactions the runner does what
//! a block does besides: the EIP-4788 and EIP-2935 system calls before them, the block and
//! ommer rewards before the merge, withdrawals, and the EIP-7002 and EIP-7251 system calls
//! after them; and `BLOCKHASH` reads the hashes of the test's own blocks.
//!
//! A case passes when each block's gas used is its header's and the state after the last
//! block is the fixture's. A block the fixture expects to be invalid is left out, as a chain
//! leaves it: checking why a block is invalid (its header, its roots, a transaction in it) is
//! a client's work. A fixture that gives a block only as RLP, or the post-state only as a hash,
//! is unsupported, and one for a network not in [`NETWORKS`] is skipped.

use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

use alloy_primitives::{Address, B256, Bytes, U256, address};
use ouroboros_concrete::{Block, Code, Config, Interp, Outcome, To, Tx, TxLists, World};
use ouroboros_evm::Hardfork;
use serde_json::Value;

use crate::{
    Expected, Options, Result, Verdict, account, authorization, blob_basefee, compare_state,
    default_fraction,
};

/// The caller of a system call (EIP-4788).
const SYSTEM: Address = address!("0xfffffffffffffffffffffffffffffffffffffffe");
const BEACON_ROOTS: Address = address!("0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02");
const HISTORY_STORAGE: Address = address!("0x0000F90827F1C53a10cb7A02335B175320002935");
const WITHDRAWAL_REQUESTS: Address = address!("0x00000961Ef480Eb55e80D19ad83579A64c007002");
const CONSOLIDATION_REQUESTS: Address = address!("0x0000BBdDc7CE488642fb579F8B00f3a590007251");
/// The gas a system call has to run in.
const SYSTEM_GAS: u64 = 30_000_000;

/// The timestamp a network that moves to a second fork moves at.
const SWITCH: u64 = 15_000;

/// A network: its fork, the fork it moves to at [`SWITCH`], and the name of the blob schedule
/// entry each runs under (BPO1 and BPO2 are Osaka with other blob parameters).
struct Network {
    name: &'static str,
    first: (Hardfork, &'static str),
    then: Option<(Hardfork, &'static str)>,
}

const fn plain(name: &'static str, hardfork: Hardfork) -> Network {
    Network {
        name,
        first: (hardfork, name),
        then: None,
    }
}

const fn at_15k(
    name: &'static str,
    first: (Hardfork, &'static str),
    then: (Hardfork, &'static str),
) -> Network {
    Network {
        name,
        first,
        then: Some(then),
    }
}

/// The networks the interpreter runs, as the fixtures name them.
const NETWORKS: &[Network] = &[
    plain("Frontier", Hardfork::Frontier),
    plain("Homestead", Hardfork::Homestead),
    plain("TangerineWhistle", Hardfork::TangerineWhistle),
    plain("SpuriousDragon", Hardfork::SpuriousDragon),
    plain("Byzantium", Hardfork::Byzantium),
    plain("ConstantinopleFix", Hardfork::Petersburg),
    plain("Istanbul", Hardfork::Istanbul),
    plain("Berlin", Hardfork::Berlin),
    plain("London", Hardfork::London),
    plain("Paris", Hardfork::Paris),
    plain("Shanghai", Hardfork::Shanghai),
    plain("Cancun", Hardfork::Cancun),
    plain("Prague", Hardfork::Prague),
    plain("Osaka", Hardfork::Osaka),
    plain("BPO1", Hardfork::Osaka),
    plain("BPO2", Hardfork::Osaka),
    at_15k(
        "ParisToShanghaiAtTime15k",
        (Hardfork::Paris, "Paris"),
        (Hardfork::Shanghai, "Shanghai"),
    ),
    at_15k(
        "ShanghaiToCancunAtTime15k",
        (Hardfork::Shanghai, "Shanghai"),
        (Hardfork::Cancun, "Cancun"),
    ),
    at_15k(
        "CancunToPragueAtTime15k",
        (Hardfork::Cancun, "Cancun"),
        (Hardfork::Prague, "Prague"),
    ),
    at_15k(
        "PragueToOsakaAtTime15k",
        (Hardfork::Prague, "Prague"),
        (Hardfork::Osaka, "Osaka"),
    ),
    at_15k(
        "OsakaToBPO1AtTime15k",
        (Hardfork::Osaka, "Osaka"),
        (Hardfork::Osaka, "BPO1"),
    ),
    at_15k(
        "BPO1ToBPO2AtTime15k",
        (Hardfork::Osaka, "BPO1"),
        (Hardfork::Osaka, "BPO2"),
    ),
];

impl Network {
    /// The fork a block at `timestamp` runs under, and its blob schedule entry.
    fn at(&self, timestamp: u64) -> (Hardfork, &'static str) {
        match self.then {
            Some(then) if timestamp >= SWITCH => then,
            Some(_) | None => self.first,
        }
    }
}

fn word(value: &Value) -> U256 {
    let text = value.as_str().expect("a hex number");
    let digits = text.trim_start_matches("0x");
    if digits.is_empty() {
        U256::ZERO
    } else {
        U256::from_str_radix(digits, 16).unwrap()
    }
}

fn small(value: &Value) -> u64 {
    u64::try_from(word(value)).unwrap_or(u64::MAX)
}

fn bytes(value: &Value) -> Bytes {
    value.as_str().expect("hex bytes").parse().unwrap()
}

fn address(value: &Value) -> Address {
    value.as_str().expect("an address").parse().unwrap()
}

fn hash(value: &Value) -> B256 {
    value.as_str().expect("a hash").parse().unwrap()
}

fn list(value: Option<&Value>) -> &[Value] {
    value.and_then(Value::as_array).map_or(&[], Vec::as_slice)
}

fn storage(value: &Value) -> BTreeMap<U256, U256> {
    value
        .as_object()
        .into_iter()
        .flatten()
        .map(|(key, value)| (word(&Value::from(key.as_str())), word(value)))
        .collect()
}

fn world(pre: &Value, hardfork: Hardfork) -> World {
    let mut world = World::default();
    for (key, pre) in pre.as_object().expect("a pre-state") {
        let ours = account(
            &bytes(&pre["code"]),
            word(&pre["balance"]),
            small(&pre["nonce"]),
            &storage(&pre["storage"]),
            hardfork,
        );
        world
            .accounts
            .insert(address(&Value::from(key.as_str())), ours);
    }
    world
}

fn tx(raw: &Value, basefee: U256) -> Tx {
    let gas_price = if let Some(price) = raw.get("gasPrice") {
        word(price)
    } else if let Some(cap) = raw.get("maxFeePerGas") {
        let tip = raw.get("maxPriorityFeePerGas").map_or(U256::ZERO, word);
        word(cap).min(basefee.saturating_add(tip))
    } else {
        U256::ZERO
    };
    let access_list = list(raw.get("accessList"))
        .iter()
        .map(|item| {
            let keys = list(item.get("storageKeys")).iter().map(word).collect();
            (address(&item["address"]), keys)
        })
        .collect();
    let to = raw["to"].as_str().filter(|to| !to.is_empty());
    let sender = address(&raw["sender"]);
    Tx {
        caller: sender,
        origin: sender,
        to: to.map_or(To::Create, |to| To::Call(to.parse().unwrap())),
        value: word(&raw["value"]),
        input: bytes(&raw["data"]).to_vec(),
        gas_price,
        gas_limit: small(&raw["gasLimit"]),
        lists: TxLists {
            access_list,
            blob_hashes: list(raw.get("blobVersionedHashes"))
                .iter()
                .map(hash)
                .collect(),
            max_fee_per_blob_gas: raw.get("maxFeePerBlobGas").map_or(U256::ZERO, word),
            authorizations: list(raw.get("authorizationList"))
                .iter()
                .map(authorization)
                .collect(),
        },
    }
}

/// A system call to `to` with `input`, as evm2's: from [`SYSTEM`], with [`SYSTEM_GAS`], at no
/// price and outside the block's gas, and leaving [`SYSTEM`] as it was. A system contract with
/// no code is no call at all.
fn system_call(interp: &mut Interp<'_, ()>, to: Address, input: &[u8]) -> Outcome {
    if interp
        .world
        .accounts
        .get(&to)
        .is_none_or(|account| account.code.bytes().is_empty())
    {
        return Outcome::Halted(ouroboros_concrete::Halt::Stop);
    }
    let saved = (
        interp.block.basefee,
        interp.block.gas_limit,
        interp.config.tx_gas_cap,
    );
    interp.block.basefee = U256::ZERO;
    interp.block.gas_limit = U256::MAX;
    interp.config.tx_gas_cap = false;
    let nonce = interp
        .world
        .accounts
        .get(&SYSTEM)
        .map(|account| account.nonce);
    // The transaction's intrinsic gas on top: a system call pays none.
    let intrinsic = 21_000 + 16 * input.len() as u64;
    let outcome = interp.transact(&Tx {
        caller: SYSTEM,
        origin: SYSTEM,
        to: To::Call(to),
        value: U256::ZERO,
        input: input.to_vec(),
        gas_price: U256::ZERO,
        gas_limit: SYSTEM_GAS + intrinsic,
        lists: TxLists::default(),
    });
    match nonce {
        Some(nonce) => {
            if let Some(account) = interp.world.accounts.get_mut(&SYSTEM) {
                account.nonce = nonce;
            }
        }
        // The transaction made the account, with nothing in it but the nonce bump.
        None => {
            interp.world.accounts.shift_remove(&SYSTEM);
        }
    }
    (
        interp.block.basefee,
        interp.block.gas_limit,
        interp.config.tx_gas_cap,
    ) = saved;
    outcome
}

/// Adds `amount` to `address`'s balance between transactions.
fn credit(interp: &mut Interp<'_, ()>, address: Address, amount: U256) {
    let balance = interp
        .world
        .accounts
        .get(&address)
        .filter(|_| interp.world.exists(address))
        .map_or(U256::ZERO, |account| account.balance);
    interp.set_balance(address, balance + amount);
}

/// The base block reward before the merge, in wei.
fn block_reward(hardfork: Hardfork) -> U256 {
    let ether = U256::from(10u64).pow(U256::from(18u64));
    ether
        * U256::from(if hardfork >= Hardfork::Petersburg {
            2u8
        } else if hardfork >= Hardfork::Byzantium {
            3
        } else {
            5
        })
}

pub(crate) fn run_file(path: &Path, raw: &Value, options: &Options, results: &mut Vec<Result>) {
    for (name, test) in raw.as_object().expect("tests by name") {
        let network_name = test["network"].as_str().expect("a network");
        let Some(network) = NETWORKS.iter().find(|n| n.name == network_name) else {
            continue;
        };
        if !options.runs(path, name, network.name) {
            continue;
        }
        let (verdict, transactions, detail) = run_case(test, network, options);
        results.push(Result {
            file: path.to_path_buf(),
            name: name.clone(),
            fork: network.name,
            index: 0,
            transactions,
            verdict,
            detail,
        });
    }
}

fn run_case(test: &Value, network: &Network, options: &Options) -> (Verdict, usize, String) {
    let Some(post) = test.get("postState").and_then(Value::as_object) else {
        return (
            Verdict::Unsupported,
            0,
            "no post-state, only its hash".into(),
        );
    };
    let chain_id = test
        .get("config")
        .and_then(|config| config.get("chainid"))
        .map_or(U256::ONE, word);
    let fraction = |blobs: &str, hardfork: Hardfork| {
        test.get("config")
            .and_then(|config| config.get("blobSchedule"))
            .and_then(|schedule| schedule.get(blobs))
            .and_then(|entry| entry.get("baseFeeUpdateFraction"))
            .map_or_else(|| default_fraction(hardfork), word)
    };
    let genesis = &test["genesisBlockHeader"];
    let mut hardfork = network.at(small(&genesis["timestamp"])).0;
    let mut world = world(&test["pre"], hardfork);
    let mut hashes: Vec<(u64, U256)> = list(test.get("blockHashes"))
        .iter()
        .map(|entry| (small(&entry["number"]), word(&entry["hash"])))
        .collect();
    hashes.push((small(&genesis["number"]), word(&genesis["hash"])));
    let mut transactions = 0;
    let mut invalid = 0;
    for (index, block) in list(test.get("blocks")).iter().enumerate() {
        if block.get("expectException").is_some() {
            invalid += 1;
            continue;
        }
        let Some(header) = block.get("blockHeader") else {
            return (
                Verdict::Unsupported,
                transactions,
                format!("block {index} given only as RLP"),
            );
        };
        let number = word(&header["number"]);
        let (fork, blobs) = network.at(small(&header["timestamp"]));
        if fork != hardfork {
            // Code is decoded for a fork: what the fork before deployed runs as this one's.
            for account in world.accounts.values_mut() {
                account.code = Rc::new(Code::new(account.code.bytes(), fork));
            }
            hardfork = fork;
        }
        let env = Block {
            coinbase: address(&header["coinbase"]),
            timestamp: word(&header["timestamp"]),
            number,
            prevrandao: if hardfork >= Hardfork::Paris {
                word(&header["mixHash"])
            } else {
                word(&header["difficulty"])
            },
            gas_limit: word(&header["gasLimit"]),
            chain_id,
            basefee: header.get("baseFeePerGas").map_or(U256::ZERO, word),
            blob_basefee: blob_basefee(
                header.get("excessBlobGas").map_or(U256::ZERO, word),
                fraction(blobs, hardfork),
            ),
        };
        let config = Config {
            hardfork,
            jump_limit: u64::MAX,
            memory_limit: usize::MAX,
            tx_gas_cap: hardfork >= Hardfork::Osaka,
            translate_after: options.translate_after,
            ..Config::default()
        };
        let mut interp = Interp::new(std::mem::take(&mut world), env, config, ());
        for &(number, hash) in &hashes {
            interp.set_block_hash(number, hash);
        }
        let mut system = Vec::new();
        if !number.is_zero() {
            if hardfork >= Hardfork::Cancun {
                let root = header.get("parentBeaconBlockRoot").map_or(B256::ZERO, hash);
                system.push((BEACON_ROOTS, root.to_vec()));
            }
            if hardfork >= Hardfork::Prague {
                system.push((HISTORY_STORAGE, hash(&header["parentHash"]).to_vec()));
            }
        }
        for (to, input) in system {
            let outcome = system_call(&mut interp, to, &input);
            if !matches!(outcome, Outcome::Halted(_)) {
                return (
                    Verdict::Unsupported,
                    transactions,
                    format!("block {index}: system call to {to}: {outcome:?}"),
                );
            }
        }
        let mut used = 0;
        let basefee = interp.block.basefee;
        for (at, raw) in list(block.get("transactions")).iter().enumerate() {
            transactions += 1;
            let tx = tx(raw, basefee);
            match interp.transact(&tx) {
                Outcome::Halted(_) => used += interp.gas_used,
                Outcome::Rejected(why) => {
                    let detail = format!("block {index} transaction {at}: {why:?}");
                    return (Verdict::RejectedValid, transactions, detail);
                }
                other @ (Outcome::Unsupported { .. }
                | Outcome::JumpLimit
                | Outcome::AssertionFailed
                | Outcome::AssumedAway
                | Outcome::Diverged(_)
                | Outcome::Fork(_)) => {
                    let detail = format!("block {index} transaction {at}: {other:?}");
                    return (Verdict::Unsupported, transactions, detail);
                }
            }
        }
        let want = small(&header["gasUsed"]);
        if used != want {
            let detail = format!("block {index}: gas used {used}, want {want}");
            return (Verdict::Gas, transactions, detail);
        }
        if hardfork < Hardfork::Paris {
            let reward = block_reward(hardfork);
            let ommers = list(block.get("uncleHeaders"));
            for ommer in ommers {
                let distance = U256::from(8u8) + word(&ommer["number"]) - number;
                credit(
                    &mut interp,
                    address(&ommer["coinbase"]),
                    distance * reward / U256::from(8u8),
                );
            }
            let bonus = reward / U256::from(32u8) * U256::from(ommers.len());
            let coinbase = interp.block.coinbase;
            credit(&mut interp, coinbase, reward + bonus);
        }
        // An amount in gwei. A zero amount only touches the account, which EIP-161 removes
        // when it's empty: withdrawals come after it, where the comparison takes an empty
        // account for none.
        let gwei = U256::from(1_000_000_000u64);
        for withdrawal in list(block.get("withdrawals")) {
            let amount = word(&withdrawal["amount"]);
            if !amount.is_zero() {
                credit(&mut interp, address(&withdrawal["address"]), amount * gwei);
            }
        }
        if hardfork >= Hardfork::Prague {
            for to in [WITHDRAWAL_REQUESTS, CONSOLIDATION_REQUESTS] {
                let outcome = system_call(&mut interp, to, &[]);
                if !matches!(outcome, Outcome::Halted(_)) {
                    return (
                        Verdict::Unsupported,
                        transactions,
                        format!("block {index}: system call to {to}: {outcome:?}"),
                    );
                }
            }
        }
        hashes.push((
            u64::try_from(number).unwrap_or(u64::MAX),
            word(&header["hash"]),
        ));
        world = std::mem::take(&mut interp.world);
    }
    let want = post
        .iter()
        .map(|(key, account)| {
            let expected = Expected {
                balance: word(&account["balance"]),
                nonce: small(&account["nonce"]),
                code: bytes(&account["code"]),
                storage: storage(&account["storage"]),
            };
            (address(&Value::from(key.as_str())), expected)
        })
        .collect();
    let exists = hardfork < Hardfork::SpuriousDragon;
    if let Some(problem) = compare_state(&world, &want, exists) {
        let detail = format!("{problem} ({invalid} invalid blocks left out)");
        return (Verdict::State, transactions, detail);
    }
    (Verdict::Pass, transactions, String::new())
}
