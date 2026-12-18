//! Runs one benchmark case of the concrete interpreter by name and exits, so `perf stat`
//! measures that case alone (`scripts/bench.py`).
//!
//! `bench_case --list` prints the cases. Each runs a fixed number of batches, every batch from
//! its own copy of the deployed state, built before measuring starts (each code analysed by a run
//! on a copy first), and counts only the batches (`plan::Counters`). Every contract call must
//! return; a case that halts measures nothing, so it panics instead.
//!
//! Cases:
//! - `concrete/<workload>`: the contracts of `crates/evm/benches/contracts` (`plan.rs`, which
//!   evm2's runner shares), deployed by the interpreter itself.
//! - `real/<scenario>`: every call sequence of a real-corpus scenario (`tests/realcorpus`) from
//!   `$REAL_CORPUS`, as the `real_exec` bench runs them.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::print_stdout,
    clippy::indexing_slicing,
    reason = "a benchmark: bad input should stop it loudly, and it reports to the terminal"
)]

#[expect(dead_code, reason = "the differential tests' helpers")]
#[path = "../../tests/evm2state/mod.rs"]
mod evm2state;
mod plan;
#[path = "../../tests/realcorpus/mod.rs"]
mod realcorpus;

use std::path::{Path, PathBuf};
use std::rc::Rc;

use alloy_primitives::{Address, U256};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Outcome, To, Tx, TxLists, World,
};
use ouroboros_evm::forge_env::SENDER;
use plan::{Counters, Plan, SENDER_NONCE, WORKLOADS};

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

const GAS: u64 = 1 << 24;

/// How many times a `real/` case runs its scenario's sequences.
const REAL_REPEATS: usize = 20;

fn block() -> Block {
    Block {
        gas_limit: U256::from(u64::MAX),
        chain_id: U256::from(1u8),
        ..Block::default()
    }
}

fn tx(caller: Address, to: To, input: Vec<u8>, value: U256, gas_limit: u64) -> Tx {
    Tx {
        caller,
        origin: caller,
        to,
        value,
        input,
        gas_price: U256::ZERO,
        gas_limit,
        lists: TxLists::default(),
    }
}

/// Runs `tx`, which must return or stop.
fn run(interp: &mut Interp<'_, ()>, tx: &Tx) {
    match interp.transact(tx) {
        Outcome::Halted(Halt::Return(_) | Halt::Stop) => {}
        other @ (Outcome::Halted(_)
        | Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::Rejected(_)
        | Outcome::AssertionFailed
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_)) => panic!("{other:?}"),
    }
}

/// The world after the plan's creates and setup.
fn deployed(plan: &Plan, config: Config) -> World {
    let mut world = World::default();
    let mut sender = Account::with_code(Rc::new(Code::new(&[], config.hardfork)));
    sender.nonce = SENDER_NONCE;
    world.accounts.insert(SENDER, sender);
    let mut interp = Interp::new(world, block(), config, ());
    for init in &plan.creates {
        run(
            &mut interp,
            &tx(SENDER, To::Create, init.clone(), U256::ZERO, GAS),
        );
    }
    for (to, input) in &plan.setup {
        run(
            &mut interp,
            &tx(SENDER, To::Call(*to), input.clone(), U256::ZERO, GAS),
        );
    }
    for address in plan.contracts {
        assert!(
            interp
                .world
                .accounts
                .get(&address)
                .is_some_and(|account| !account.code.bytes().is_empty()),
            "{address} wasn't deployed"
        );
    }
    interp.world
}

fn contract_case(workload: &str, config: Config) {
    let plan = Plan::new(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../evm/benches/contracts"));
    let world = deployed(&plan, config);
    let (batch, repeats) = plan.workload(workload);
    let batch: Vec<Tx> = batch
        .iter()
        .map(|(to, input)| tx(SENDER, To::Call(*to), input.clone(), U256::ZERO, GAS))
        .collect();
    // Code is analysed the first time it runs, and copies of the world share it: one run on a
    // copy first leaves the window counting the calls alone.
    let mut warm = Interp::new(world.clone(), block(), config, ());
    for step in &batch {
        run(&mut warm, step);
    }
    let mut interps: Vec<Interp<'_, ()>> = (0..repeats)
        .map(|_| Interp::new(world.clone(), block(), config, ()))
        .collect();
    let mut counters = Counters::from_env();
    counters.send("enable");
    for interp in &mut interps {
        for step in &batch {
            run(interp, step);
        }
    }
    counters.send("disable");
    std::hint::black_box(&interps);
}

fn real_scenarios() -> Vec<PathBuf> {
    std::env::var_os("REAL_CORPUS")
        .map_or_default(|corpus| realcorpus::scenarios(&PathBuf::from(corpus)))
}

fn real_case(dir: &Path, config: Config) {
    let name = dir.file_name().unwrap().to_string_lossy().into_owned();
    let scenario = realcorpus::parse(&dir.join("txs.txt"));
    let (state, _) = realcorpus::deployed(&scenario, &name);
    let world = realcorpus::world_of(&state);
    let sequences: Vec<Vec<Tx>> = scenario
        .sequences
        .iter()
        .map(|sequence| {
            sequence
                .iter()
                .map(|call| {
                    tx(
                        call.from,
                        To::Call(call.to),
                        call.data.clone(),
                        call.value,
                        realcorpus::TX_GAS,
                    )
                })
                .collect()
        })
        .collect();
    let batches: Vec<&[Tx]> = (0..REAL_REPEATS)
        .flat_map(|_| sequences.iter().map(Vec::as_slice))
        .collect();
    // As in `contract_case`: each sequence once on a copy, so its code is analysed before the
    // window.
    for sequence in &sequences {
        let mut warm = Interp::new(world.clone(), realcorpus::block(), config, ());
        for step in sequence {
            std::hint::black_box(warm.transact(step));
        }
    }
    let mut interps: Vec<Interp<'_, ()>> = batches
        .iter()
        .map(|_| Interp::new(world.clone(), realcorpus::block(), config, ()))
        .collect();
    let mut counters = Counters::from_env();
    counters.send("enable");
    // Real sequences may revert; the case counts them as they run, so it doesn't use `run`.
    for (interp, batch) in interps.iter_mut().zip(&batches) {
        for step in *batch {
            std::hint::black_box(interp.transact(step));
        }
    }
    counters.send("disable");
    std::hint::black_box(&interps);
}

fn main() {
    let config = Config::default();
    let case = std::env::args()
        .nth(1)
        .expect("usage: bench_case <case> | --list");
    if case == "--list" {
        for (name, _) in WORKLOADS {
            println!("concrete/{name}");
        }
        for dir in real_scenarios() {
            println!("real/{}", dir.file_name().unwrap().to_string_lossy());
        }
    } else if let Some(workload) = case.strip_prefix("concrete/") {
        contract_case(workload, config);
    } else if let Some(scenario) = case.strip_prefix("real/") {
        let Some(dir) = real_scenarios()
            .into_iter()
            .find(|dir| dir.file_name().is_some_and(|name| name == scenario))
        else {
            panic!("no scenario {scenario} in $REAL_CORPUS");
        };
        real_case(&dir, config);
    } else {
        panic!("unknown case {case}");
    }
}
