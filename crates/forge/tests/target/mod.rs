//! The `--target <addr>` run path over an offline fork: a contract's real deployed code at an
//! address, its ABI supplied directly (as Etherscan would return it), and the profit search
//! run against it with no project. Only the live Etherscan fetch is left out, unit-tested in
//! `ouroboros_forge::etherscan`.

use super::*;

use alloy_json_abi::JsonAbi;
use alloy_primitives::{B256, b256};
use ouroboros_evm::forge_env::{LIBRARY_DEPLOYER, SENDER, TEST_CONTRACT};
use ouroboros_fork::{BlockEnv, Fork, Remote};

/// The deployed code of `contract` in the `basic` fixture build, built for the calling test
/// alone: tests building into one directory at once read each other's half-written artifacts.
pub(super) fn deployed_code(contract: &str) -> Vec<u8> {
    let test = std::thread::current()
        .name()
        .unwrap_or("main")
        .replace("::", "_");
    let index = build("basic", &format!("target_offline/{test}"));
    index
        .artifacts()
        .iter()
        .find(|artifact| artifact.name == contract)
        .unwrap_or_else(|| panic!("no {contract} artifact"))
        .deployed
        .clone()
        .unwrap()
}

const TARGET: Address = address!("0x00000000000000000000000000000000000Dec0D");

/// `options` with an offline fork holding `code` at the target, `balance` wei and `slots`.
fn offline_options(code: Vec<u8>, balance: u64, slots: &[(u64, u64)], options: Options) -> Options {
    let slots: Vec<(U256, U256)> = slots
        .iter()
        .map(|&(key, value)| (U256::from(key), U256::from(value)))
        .collect();
    offline_options_with(code, balance, &slots, &[], options)
}

/// [`offline_options`] with 256-bit slot keys and `others`, contracts (address, code) the fork
/// also holds.
fn offline_options_with(
    code: Vec<u8>,
    balance: u64,
    slots: &[(U256, U256)],
    others: &[(Address, Vec<u8>)],
    options: Options,
) -> Options {
    let block = BlockEnv {
        chain_id: 1,
        number: 100,
        timestamp: U256::from(1000),
        coinbase: Address::ZERO,
        prevrandao: B256::ZERO,
        gas_limit: U256::from(30_000_000u32),
        base_fee: U256::ZERO,
    };
    let target = Remote {
        code: code.into(),
        balance: U256::from(balance),
        nonce: 1,
    };
    let empties = [
        SENDER,
        TEST_CONTRACT,
        LIBRARY_DEPLOYER,
        Address::ZERO,
        address!("0x0000000000000000000000000000000000010000"),
        address!("0x0000000000000000000000000000000000020000"),
        address!("0x0000000000000000000000000000000000030000"),
    ];
    let others = others.iter().map(|(address, code)| {
        (
            *address,
            Remote {
                code: code.clone().into(),
                balance: U256::ZERO,
                nonce: 1,
            },
        )
    });
    let accounts = std::iter::once((TARGET, target)).chain(others).chain(
        empties
            .into_iter()
            .map(|address| (address, Remote::default())),
    );
    let slots = slots.iter().map(|&(key, value)| ((TARGET, key), value));
    Options {
        fork: Some(std::sync::Arc::new(Fork::offline(block, accounts, slots))),
        ..options
    }
}

/// Runs `--target` against an offline fork holding `code` at the target, with `balance` wei
/// and the given storage, under `abi` and `options`.
fn run_target(
    code: Vec<u8>,
    balance: u64,
    slots: &[(u64, u64)],
    abi: JsonAbi,
    options: Options,
) -> Vec<TestResult> {
    let options = offline_options(code, balance, slots, options);
    let mut pool = ExprPool::new();
    let mut results = Vec::new();
    runner::run_target_with_abi(&mut pool, TARGET, abi, &options, &mut |result, _| {
        results.push(result);
    })
    .unwrap();
    results
}

/// Runs the whole `--target` entry (`runner::run_target`) against an offline fork: with no
/// `ETHERSCAN_API_KEY` in `options.env`, the verified-ABI fetch returns `Err` before any HTTP
/// call, so the ABI is recovered from the fork's bytecode with evmole.
fn run_target_entry(
    code: Vec<u8>,
    balance: u64,
    slots: &[(u64, u64)],
    options: Options,
) -> Vec<TestResult> {
    let options = offline_options(code, balance, slots, options);
    let mut pool = ExprPool::new();
    let mut results = Vec::new();
    runner::run_target(&mut pool, TARGET, &options, &mut |result, _| {
        results.push(result);
    })
    .unwrap();
    results
}

/// A `Drip` (from `ProfitNative.t.sol`) pays its 1 wei to the first caller; `--target`
/// against its deployed code finds the profit, with no project and the ABI handed in.
#[test]
fn a_fork_address_drip_is_found_as_a_profit() {
    let abi = JsonAbi::parse(["function drip()"]).unwrap();
    let results = run_target(
        deployed_code("Drip"),
        1,
        &[(0, 0)],
        abi,
        Options {
            profit: true,
            ..Options::default()
        },
    );
    let shown = sequence(verdict(&results, "profit()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    // The target is named by its address, as no project names it.
    assert!(shown[0].ends_with(".drip()"), "{shown:?}");
    assert!(shown[0].starts_with("0x"), "{shown:?}");
    assert_eq!(
        shown[1], "then profit(): the senders gain 1 wei, the most these calls can gain",
        "{shown:?}"
    );
}

/// The evmole fallback: recover the ABI from the fork's bytecode, as `--target` does for an
/// unverified contract, and find the same profit. The recovered function is named by its
/// selector (`fn@<selector>`), and the profit replay still calls through to it — proving
/// `real_selector` threads the real dispatcher selector past the synthetic name.
#[test]
fn a_recovered_abi_finds_the_same_profit() {
    let code = deployed_code("Drip");
    let abi = ouroboros_forge::bytecode::recover(&code);
    let names: Vec<String> = abi
        .functions()
        .map(|function| function.name.clone())
        .collect();
    assert!(
        names.iter().any(|name| name.starts_with("fn@")),
        "recovered names: {names:?}"
    );
    let results = run_target(
        code,
        1,
        &[(0, 0)],
        abi,
        Options {
            profit: true,
            ..Options::default()
        },
    );
    let shown = sequence(verdict(&results, "profit()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    assert!(shown[0].starts_with("0x"), "{shown:?}");
    assert!(
        shown[0].contains(".fn@") && shown[0].ends_with("()"),
        "{shown:?}"
    );
    assert_eq!(
        shown[1], "then profit(): the senders gain 1 wei, the most these calls can gain",
        "{shown:?}"
    );
}

/// The whole `--target` entry with no Etherscan key: the ABI is recovered from the fork's
/// bytecode and the profit is found, as it would be for an unverified contract live.
#[test]
fn an_unverified_target_recovers_its_abi_and_finds_the_profit() {
    let results = run_target_entry(
        deployed_code("Drip"),
        1,
        &[(0, 0)],
        Options {
            profit: true,
            env: Default::default(),
            ..Options::default()
        },
    );
    let shown = sequence(verdict(&results, "profit()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    assert!(
        shown[0].contains(".fn@") && shown[0].ends_with("()"),
        "{shown:?}"
    );
    assert_eq!(
        shown[1], "then profit(): the senders gain 1 wei, the most these calls can gain",
        "{shown:?}"
    );
}

/// The entry over code evmole recovers no function from, with no dispatcher: it sends its
/// balance to whoever calls it with exactly 69 bytes of calldata (`CALLDATASIZE PUSH1 0x45 EQ
/// PUSH1 8 JUMPI STOP JUMPDEST PUSH0 PUSH0 PUSH0 PUSH0 SELFBALANCE CALLER GAS CALL STOP`). A raw
/// call of free length finds it.
#[test]
fn a_target_whose_bytecode_recovers_nothing_gets_a_raw_call() {
    let results = run_target_entry(
        alloy_primitives::hex::decode("36604514600857005b5f5f5f5f47335af100").unwrap(),
        1,
        &[(0, 0)],
        Options {
            profit: true,
            env: Default::default(),
            ..Options::default()
        },
    );
    let shown = sequence(verdict(&results, "profit()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    let data = shown[0]
        .split_once(".fallback(0x")
        .and_then(|(_, rest)| rest.split_once(')'))
        .map(|(hex, _)| hex);
    assert_eq!(data.map(str::len), Some(2 * 69), "{shown:?}");
}

/// An empty ABI tells nothing about the code, as a recovered one with no functions doesn't: the
/// raw call reaches `Drip`'s function through its selector, which nothing rules out.
#[test]
fn a_target_with_an_empty_abi_gets_a_raw_call() {
    let results = run_target(
        deployed_code("Drip"),
        1,
        &[(0, 0)],
        JsonAbi::new(),
        Options {
            profit: true,
            ..Options::default()
        },
    );
    let shown = sequence(verdict(&results, "profit()"));
    assert!(shown[0].contains(".fallback(0x"), "{shown:?}");
}

/// A `Drip` behind an EIP-1967 proxy: evmole finds the proxy's implementation slot, the ABI
/// is recovered from the implementation's code (the proxy itself has only a fallback), and
/// the profit is found by calling the proxy, which holds the wei and the state.
#[test]
fn a_proxys_functions_come_from_its_implementation() {
    let implementation = address!("0x00000000000000000000000000000000000d71b0");
    let slot = U256::from_be_bytes(
        b256!("0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc").0,
    );
    let options = offline_options_with(
        deployed_code("Erc1967Proxy"),
        1,
        // `Drip`'s `dripped` (slot 0) lives in the proxy's storage, beside the implementation.
        &[
            (U256::ZERO, U256::ZERO),
            (slot, U256::from_be_slice(implementation.as_slice())),
        ],
        &[(implementation, deployed_code("Drip"))],
        Options {
            profit: true,
            env: Default::default(),
            ..Options::default()
        },
    );
    let mut pool = ExprPool::new();
    let mut results = Vec::new();
    runner::run_target(&mut pool, TARGET, &options, &mut |result, _| {
        results.push(result);
    })
    .unwrap();
    let shown = sequence(verdict(&results, "profit()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    // Called at the proxy, by the implementation's recovered selector.
    assert!(
        shown[0].starts_with(&format!("{TARGET}.fn@")) && shown[0].ends_with("()"),
        "{shown:?}"
    );
    assert_eq!(
        shown[1], "then profit(): the senders gain 1 wei, the most these calls can gain",
        "{shown:?}"
    );
}

/// A function with a dynamic input also gets a raw call that keeps its selector: `PayerCheck`
/// pays only when the payer its decode reads differs from calldata word 164, which takes an
/// offset Solidity's encoder never writes, so only that raw call finds the profit.
#[test]
fn a_raw_call_with_a_functions_selector_sends_an_offset_past_a_gap() {
    let abi = JsonAbi::parse(["function swap(bytes data, uint256 deadline)"]).unwrap();
    let results = run_target(
        deployed_code("PayerCheck"),
        1,
        &[],
        abi,
        Options {
            profit: true,
            ..Options::default()
        },
    );
    let shown = sequence(verdict(&results, "profit()"));
    assert_eq!(shown.len(), 2, "{shown:?}");
    let tail = shown[0]
        .split_once(".swap(raw 0x")
        .and_then(|(_, rest)| rest.split_once(')'))
        .map_or_else(
            || panic!("{shown:?}"),
            |(hex, _)| alloy_primitives::hex::decode(hex).unwrap(),
        );
    // `data`'s offset isn't the 0x40 `abi.encode` writes for `(bytes, uint256)`.
    let offset = U256::from_be_slice(&tail[..32]);
    assert_ne!(offset, U256::from(0x40), "{shown:?}");
    assert_eq!(
        shown[1], "then profit(): the senders gain 1 wei, the most these calls can gain",
        "{shown:?}"
    );
}
