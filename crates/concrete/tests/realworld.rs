//! Real contracts (Solmate, Solady and OpenZeppelin 5.2 tokens, vaults, WETH and NFTs, Uniswap
//! V2 core, halmos's invariant examples), deployed and set up in evm2, then random ABI-typed
//! call sequences from three actors run through the concrete interpreter and evm2. Each
//! transaction must halt, return and log alike and leave the contracts' storage and balances
//! alike, and `Record` must see what an evm2 inspector sees. Actors' balances aren't compared:
//! a transaction's value is credited to the callee without being taken from the sender, as in
//! the symbolic engine.
//!
//! The corpus isn't in the repository. With one in a directory, run
//! `REAL_CORPUS=<dir> cargo nextest run -p ouroboros-concrete --run-ignored only -E 'test(real_contracts)'`.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::print_stderr,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use alloy_primitives::{Address, TxKind, U256, hex};
use ouroboros_concrete::{Config, Halt, Interp, Log, Outcome, Record, Tx, TxLists, World};

#[expect(
    dead_code,
    reason = "the engine helpers serve the tests that also run the symbolic engine"
)]
mod common;
#[expect(dead_code, reason = "the differential tests' helpers")]
mod evm2state;
mod realcorpus;
use common::{Oracle, comparable, evm2_gas, evm2_halt, evm2_logs};
use evm2state::{State, evm, transact};
use realcorpus::{Scenario, TX_GAS, block, deployed, parse, scenarios, world_of};

/// Each contract's balance and nonzero storage.
type Contracts = BTreeMap<Address, (U256, BTreeMap<U256, U256>)>;

fn our_state(world: &World, contracts: &BTreeSet<Address>) -> Contracts {
    contracts
        .iter()
        .map(|&a| {
            let account = world.accounts.get(&a);
            let storage =
                account.map_or_default(|x| x.storage.iter().map(|(&k, &v)| (k, v)).collect());
            (a, (account.map_or(U256::ZERO, |x| x.balance), storage))
        })
        .collect()
}

fn their_state(state: &State, contracts: &BTreeSet<Address>) -> Contracts {
    contracts
        .iter()
        .map(|&a| {
            let account = state.get(&a);
            (
                a,
                (
                    account.map_or(U256::ZERO, |x| x.0),
                    account.map_or_default(|x| x.3.clone()),
                ),
            )
        })
        .collect()
}

#[derive(Debug, PartialEq, Eq)]
struct TxRun {
    halt: Halt,
    /// Gas used and refunded.
    gas: (u64, u64),
    logs: Vec<Log>,
    state: Contracts,
}

/// Runs every sequence of `s`, counting how the transactions compared ended.
fn check(s: &Scenario, context: &str, ended: &mut BTreeMap<String, usize>) {
    let (start, contracts) = deployed(s, context);
    let world = world_of(&start);
    for (n, sequence) in s.sequences.iter().enumerate() {
        let mut ours = Interp::new(world.clone(), block(), Config::default(), Record::default());
        let mut state = start.clone();
        let mut evm = evm(&state);
        for (index, call) in sequence.iter().enumerate() {
            let context = format!(
                "{context}, sequence {n}, tx {index}, from {}, to {}, value {}, calldata {}",
                call.from,
                call.to,
                call.value,
                hex::encode(&call.data)
            );
            ours.rec.clear();
            let outcome = ours.transact(&Tx {
                caller: call.from,
                origin: call.from,
                to: ouroboros_concrete::To::Call(call.to),
                value: call.value,
                input: call.data.clone(),
                gas_price: U256::ZERO,
                gas_limit: TX_GAS,
                lists: TxLists::default(),
            });
            let halt = match outcome {
                Outcome::Halted(halt) => halt,
                Outcome::Unsupported { what, .. } => {
                    // The states part from here on.
                    *ended.entry(format!("unsupported {what:?}")).or_default() += 1;
                    break;
                }
                Outcome::JumpLimit => panic!("jump limit, {context}"),
                other @ (Outcome::AssertionFailed
                | Outcome::AssumedAway
                | Outcome::Diverged(_)
                | Outcome::Fork(_)) => {
                    panic!("{other:?} without the engine's semantics, {context}")
                }
                Outcome::Rejected(why) => panic!("rejected: {why:?}, {context}"),
            };
            let mine = TxRun {
                halt: comparable(halt),
                gas: (ours.gas_used, ours.gas_refunded),
                logs: ours.logs.clone(),
                state: our_state(&ours.world, &contracts),
            };
            let mut oracle = Oracle::default();
            let result = transact(
                &mut evm,
                &mut state,
                call.from,
                TxKind::Call(call.to),
                call.value,
                &call.data,
                TX_GAS,
                &mut oracle,
            );
            let theirs = TxRun {
                halt: evm2_halt(&result),
                gas: evm2_gas(&result),
                logs: evm2_logs(&result),
                state: their_state(&state, &contracts),
            };
            assert_eq!(mine, theirs, "evm2, {context}");
            let seen = &oracle.record;
            assert_eq!(ours.rec.storage, seen.storage, "storage keys, {context}");
            if let Err(why) = common::same_trace(&ours.rec.trace, &seen.trace, &ours.world) {
                panic!("trace: {why}, {context}");
            }
            assert_eq!(
                common::without_old(&ours.rec.writes),
                seen.writes,
                "writes, {context}"
            );
            assert_eq!(ours.rec.hashes, seen.hashes, "hash inputs, {context}");
            let kind = match theirs.halt {
                Halt::Return(_) => "returned",
                Halt::Stop => "stopped",
                Halt::Revert(_) => "reverted",
                Halt::OutOfGas
                | Halt::InvalidOpcode(_)
                | Halt::InvalidJump
                | Halt::StackUnderflow
                | Halt::StackOverflow
                | Halt::MemoryLimit
                | Halt::StateChangeInStaticCall
                | Halt::ReturnDataOutOfBounds
                | Halt::PrecompileFailed
                | Halt::InitCodeSizeLimit
                | Halt::CreateCollision
                | Halt::InvalidDeployedCode => "failed",
            };
            *ended.entry(kind.to_owned()).or_default() += 1;
        }
    }
}

#[test]
#[ignore = "needs a real-contract corpus in REAL_CORPUS; see the module docs"]
fn real_contracts_match_evm2() {
    let corpus = PathBuf::from(std::env::var("REAL_CORPUS").expect("REAL_CORPUS"));
    let dirs = scenarios(&corpus);
    assert!(!dirs.is_empty(), "no scenarios in {}", corpus.display());
    let mut ended = BTreeMap::new();
    for dir in &dirs {
        let s = parse(&dir.join("txs.txt"));
        let mut mine = BTreeMap::new();
        check(&s, &dir.display().to_string(), &mut mine);
        eprintln!("{}: {mine:?}", dir.file_name().unwrap().to_string_lossy());
        for (k, v) in mine {
            *ended.entry(k).or_default() += v;
        }
    }
    let compared: usize = ended
        .iter()
        .filter(|(k, _)| !k.starts_with("unsupported"))
        .map(|(_, v)| v)
        .sum();
    eprintln!(
        "{} scenarios: {compared} transactions compared, ended {ended:?}",
        dirs.len()
    );
}
