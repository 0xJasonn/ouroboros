//! State tests: each post entry for a fork the interpreter runs is one case. The pre-state loads
//! into a fresh world, the transaction runs once, and the case passes when the receipt's status
//! and gas used, the logs hash and the post-state match the fixture. A case whose fixture
//! expects the transaction to be invalid passes when the interpreter rejects it.

use std::collections::BTreeMap;
use std::path::Path;

use alloy_primitives::U256;
use evm2_eest::{StateTestPost, StateTestSuite, StateTestUnit};
use ouroboros_concrete::{Block, Config, Halt, Interp, Outcome, To, Tx, TxLists, World};
use ouroboros_evm::Hardfork;

use crate::{
    Expected, Options, Result, Verdict, account, authorization, blob_basefee, compare_state,
    default_fraction, logs_hash,
};

/// The forks the interpreter runs, by the name `evm2-eest`'s `ForkSpec` gives them.
const FORKS: &[(&str, Hardfork)] = &[
    ("Frontier", Hardfork::Frontier),
    ("Homestead", Hardfork::Homestead),
    ("EIP150", Hardfork::TangerineWhistle),
    ("EIP158", Hardfork::SpuriousDragon),
    ("Byzantium", Hardfork::Byzantium),
    ("ConstantinopleFix", Hardfork::Petersburg),
    ("Istanbul", Hardfork::Istanbul),
    ("Berlin", Hardfork::Berlin),
    ("London", Hardfork::London),
    ("Paris", Hardfork::Paris),
    ("Shanghai", Hardfork::Shanghai),
    ("Cancun", Hardfork::Cancun),
    ("Prague", Hardfork::Prague),
    ("Osaka", Hardfork::Osaka),
];

fn world(unit: &StateTestUnit, hardfork: Hardfork) -> World {
    let mut world = World::default();
    for (&address, pre) in &unit.pre {
        let ours = account(&pre.code, pre.balance, pre.nonce, &pre.storage, hardfork);
        world.accounts.insert(address, ours);
    }
    world
}

fn block(unit: &StateTestUnit, hardfork: Hardfork, chain_id: U256) -> Block {
    let env = &unit.env;
    Block {
        coinbase: env.current_coinbase,
        timestamp: env.current_timestamp,
        number: env.current_number,
        prevrandao: env
            .current_random
            .map_or(env.current_difficulty, |r| U256::from_be_bytes(r.0)),
        gas_limit: env.current_gas_limit,
        chain_id,
        basefee: env.current_base_fee.unwrap_or_default(),
        blob_basefee: blob_basefee(
            env.current_excess_blob_gas.unwrap_or_default(),
            default_fraction(hardfork),
        ),
    }
}

fn tx(unit: &StateTestUnit, post: &StateTestPost, basefee: U256) -> Tx {
    let raw = &unit.transaction;
    let at = post.indexes;
    let gas_price = match (raw.gas_price, raw.max_fee_per_gas) {
        (Some(price), _) => price,
        (None, Some(cap)) => {
            let tip = raw.max_priority_fee_per_gas.unwrap_or_default();
            cap.min(basefee.saturating_add(tip))
        }
        (None, None) => U256::ZERO,
    };
    let access_list = raw
        .access_lists
        .get(at.data)
        .cloned()
        .flatten()
        .unwrap_or_default()
        .into_iter()
        .map(|item| {
            let keys = item
                .storage_keys
                .iter()
                .map(|k| U256::from_be_bytes(k.0))
                .collect();
            (item.address, keys)
        })
        .collect();
    let authorizations = raw
        .authorization_list
        .iter()
        .flatten()
        .map(|a| authorization(&a.value))
        .collect();
    let sender = raw.sender.expect("a sender");
    Tx {
        caller: sender,
        origin: sender,
        to: raw.to.map_or(To::Create, To::Call),
        value: raw.value[at.value],
        input: raw.data[at.data].to_vec(),
        gas_price,
        gas_limit: u64::try_from(raw.gas_limit[at.gas]).unwrap_or(u64::MAX),
        lists: TxLists {
            access_list,
            blob_hashes: raw.blob_versioned_hashes.clone(),
            max_fee_per_blob_gas: raw.max_fee_per_blob_gas.unwrap_or_default(),
            authorizations,
        },
    }
}

/// The receipt's status and gas used for each post entry, by fork, which `evm2-eest` doesn't
/// read.
fn receipts(raw: &serde_json::Value, name: &str) -> BTreeMap<String, Vec<Option<(bool, u64)>>> {
    let mut out = BTreeMap::new();
    let Some(post) = raw[name]["post"].as_object() else {
        return out;
    };
    for (fork, entries) in post {
        let list = entries
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                let receipt = entry.get("receipt")?.as_object()?;
                let status = receipt.get("status")?.as_bool()?;
                let gas = receipt.get("cumulativeGasUsed")?.as_str()?;
                Some((
                    status,
                    u64::from_str_radix(gas.trim_start_matches("0x"), 16).ok()?,
                ))
            })
            .collect();
        out.insert(fork.clone(), list);
    }
    out
}

pub(crate) fn run_file(
    path: &Path,
    text: &str,
    raw: &serde_json::Value,
    options: &Options,
    results: &mut Vec<Result>,
) {
    let suite: StateTestSuite = match serde_json::from_str(text) {
        Ok(suite) => suite,
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            return;
        }
    };
    for (name, unit) in &suite.0 {
        let receipts = receipts(raw, name);
        for (fork, posts) in &unit.post {
            let fork_name = format!("{fork:?}");
            let Some(&(fork_name, hardfork)) = FORKS.iter().find(|(f, _)| *f == fork_name) else {
                continue;
            };
            if !options.runs(path, name, fork_name) {
                continue;
            }
            for (index, post) in posts.iter().enumerate() {
                let receipt = receipts.get(fork_name).and_then(|r| r[index]);
                let (verdict, detail) = run_case(unit, post, receipt, hardfork, options);
                results.push(Result {
                    file: path.to_path_buf(),
                    name: name.clone(),
                    fork: fork_name,
                    index,
                    transactions: 1,
                    verdict,
                    detail,
                });
            }
        }
    }
}

fn run_case(
    unit: &StateTestUnit,
    post: &StateTestPost,
    receipt: Option<(bool, u64)>,
    hardfork: Hardfork,
    options: &Options,
) -> (Verdict, String) {
    let chain_id = unit
        .env
        .current_chain_id
        .or_else(|| unit.config.as_ref().map(|c| c.chainid))
        .unwrap_or(U256::ONE);
    let block = block(unit, hardfork, chain_id);
    let tx = tx(unit, post, block.basefee);
    let config = Config {
        hardfork,
        jump_limit: u64::MAX,
        memory_limit: usize::MAX,
        tx_gas_cap: hardfork >= Hardfork::Osaka,
        translate_after: options.translate_after,
        ..Config::default()
    };
    let mut interp = Interp::new(world(unit, hardfork), block, config, ());
    let outcome = interp.transact(&tx);
    if let Some(exception) = &post.expect_exception {
        return if let Outcome::Rejected(why) = outcome {
            (Verdict::PassRejected, format!("{exception} / {why:?}"))
        } else {
            let detail = format!("{exception}: ran, {outcome:?}");
            (Verdict::AcceptedInvalid, detail)
        };
    }
    let halt = match &outcome {
        Outcome::Halted(halt) => halt,
        Outcome::Rejected(why) => return (Verdict::RejectedValid, format!("{why:?}")),
        other @ (Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::AssertionFailed
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_)) => return (Verdict::Unsupported, format!("{other:?}")),
    };
    let ok = matches!(halt, Halt::Stop | Halt::Return(_));
    if let Some((status, gas)) = receipt {
        if ok != status {
            return (
                Verdict::Status,
                format!("ours {ok} ({halt:?}), want {status}"),
            );
        }
        if interp.gas_used != gas {
            return (
                Verdict::Gas,
                format!("ours {}, want {gas} ({halt:?})", interp.gas_used),
            );
        }
    }
    let logs = logs_hash(&interp.logs);
    if logs != post.logs {
        return (
            Verdict::Logs,
            format!(
                "{} logs, hash {logs}, want {}",
                interp.logs.len(),
                post.logs
            ),
        );
    }
    let want = if post.post_state.is_empty() {
        &post.state
    } else {
        &post.post_state
    };
    let want = want
        .iter()
        .map(|(&address, info)| {
            let expected = Expected {
                balance: info.balance,
                nonce: info.nonce,
                code: info.code.clone(),
                storage: info.storage.clone(),
            };
            (address, expected)
        })
        .collect();
    let exists = hardfork < Hardfork::SpuriousDragon;
    if let Some(problem) = compare_state(&interp.world, &want, exists) {
        return (Verdict::State, problem);
    }
    (Verdict::Pass, String::new())
}
