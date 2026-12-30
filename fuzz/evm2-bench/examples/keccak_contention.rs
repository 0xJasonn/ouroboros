//! Whether alloy's process-wide Keccak cache (`keccak-cache-global`) slows down when several
//! fuzz workers share it. `crates/expr/Cargo.toml` turns the cache on in every build with
//! `ouroboros-expr`, this one included, so take the feature out there before the first run.
//!
//!     cargo run --release --example keccak_contention -- "(no cache)"
//!     cargo run --release --example keccak_contention --features alloy-primitives/keccak-cache-global -- "(cache)"
//!
//! Each thread is a worker with its own world and interpreter, running ERC-20 transfer batches
//! (16 transfers, the benchmark's batch) from the deployed state. Two input mixes: every worker
//! sends to the same 16 recipients (the slots they hash are shared), or each worker has its own
//! 16 (16 distinct recipients per worker, so more inserts and evictions). It reports the time
//! per batch per worker: without contention it stays flat as workers are added, up to the
//! cores the machine has.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::print_stdout,
    clippy::indexing_slicing,
    clippy::cast_precision_loss,
    reason = "a one-off measurement"
)]

use std::rc::Rc;
use std::sync::Barrier;
use std::time::Instant;

use alloy_primitives::{Address, Bytes, U256, address};
use ouroboros_concrete::{Account, Block, Code, Config, Interp, Outcome, Tx, TxLists, World};
use revm::context::{BlockEnv, CfgEnv, Context, Journal, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::primitives::TxKind;
use revm::state::AccountInfo;
use revm::{ExecuteCommitEvm, MainBuilder, MainContext};

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

const SENDER: Address = address!("0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38");
const BATCHES: u32 = 20_000;

type Db = CacheDB<EmptyDB>;
type Ctx = Context<BlockEnv, TxEnv, CfgEnv, Db, Journal<Db>, ()>;

fn bytecode(name: &str) -> Vec<u8> {
    let path = format!(
        "{}/../../crates/evm/benches/contracts/{name}.bin",
        env!("CARGO_MANIFEST_DIR")
    );
    alloy_primitives::hex::decode(std::fs::read_to_string(path).unwrap().trim()).unwrap()
}

fn addr_word(a: Address) -> [u8; 32] {
    a.into_word().0
}

fn calldata(selector: u32, words: &[[u8; 32]]) -> Vec<u8> {
    let mut d = selector.to_be_bytes().to_vec();
    for w in words {
        d.extend_from_slice(w);
    }
    d
}

fn revm_ctx(db: Db) -> Ctx {
    Context::mainnet()
        .with_db(db)
        .modify_block_chained(|b: &mut BlockEnv| {
            b.gas_limit = u64::MAX;
            b.basefee = 0;
        })
        .modify_cfg_chained(|c: &mut CfgEnv| {
            c.disable_nonce_check = true;
            c.tx_gas_limit_cap = Some(u64::MAX);
        })
}

fn revm_tx(kind: TxKind, data: &[u8]) -> TxEnv {
    TxEnv {
        kind,
        caller: SENDER,
        data: Bytes::copy_from_slice(data),
        gas_limit: 1_000_000_000,
        gas_price: 0,
        chain_id: Some(1),
        ..TxEnv::default()
    }
}

/// The token deployed and minted to the sender, as a world for the concrete interpreter. Built
/// per thread: a world holds `Rc`s.
fn world(token: Address, config: Config) -> World {
    let mut evm = revm_ctx(CacheDB::new(EmptyDB::default())).build_mainnet();
    evm.ctx.journaled_state.database.insert_account_info(
        SENDER,
        AccountInfo {
            nonce: 1,
            ..AccountInfo::default()
        },
    );
    evm.transact_commit(revm_tx(TxKind::Create, &bytecode("Token")))
        .unwrap();
    let mint = calldata(
        0x40c1_0f19,
        &[
            addr_word(SENDER),
            U256::from(10u64).pow(U256::from(30u64)).to_be_bytes(),
        ],
    );
    evm.transact_commit(revm_tx(TxKind::Call(token), &mint))
        .unwrap();
    let db = &evm.ctx.journaled_state.database;
    let account = &db.cache.accounts[&token];
    let code = account.info.code.as_ref().unwrap().original_bytes();
    let mut deployed = Account::with_code(Rc::new(Code::new(&code, config.hardfork)));
    deployed.nonce = account.info.nonce;
    deployed.storage = account
        .storage
        .iter()
        .filter(|(_, v)| !v.is_zero())
        .map(|(k, v)| (*k, *v))
        .collect();
    let mut world = World::default();
    world.accounts.insert(token, deployed);
    world
}

fn tx(to: Address, input: &[u8]) -> Tx {
    Tx {
        caller: SENDER,
        origin: SENDER,
        to: ouroboros_concrete::To::Call(to),
        value: U256::ZERO,
        input: input.to_vec(),
        gas_price: U256::ZERO,
        gas_limit: 16_777_216,
        lists: TxLists::default(),
    }
}

fn block() -> Block {
    Block {
        gas_limit: U256::from(u64::MAX),
        chain_id: U256::from(1u8),
        ..Block::default()
    }
}

/// µs per batch on each of `workers` threads, all started together.
fn run(workers: usize, shared: bool) -> Vec<f64> {
    let token = SENDER.create(1);
    let config = Config::default();
    let start = Barrier::new(workers);
    std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|w| {
                let start = &start;
                s.spawn(move || {
                    let world = world(token, config);
                    let base = if shared { 0 } else { 16 * w };
                    let batch: Vec<Vec<u8>> = (0..16)
                        .map(|i| {
                            let to = Address::from_word(U256::from(0x1000 + base + i).into());
                            calldata(0xa905_9cbb, &[addr_word(to), U256::from(1u8).to_be_bytes()])
                        })
                        .collect();
                    start.wait();
                    let t = Instant::now();
                    for _ in 0..BATCHES {
                        let mut interp = Interp::new(world.clone(), block(), config, ());
                        for data in &batch {
                            let out = interp.transact(&tx(token, data));
                            assert!(
                                matches!(out, Outcome::Halted(ouroboros_concrete::Halt::Return(_))),
                                "{out:?}"
                            );
                        }
                        std::hint::black_box(&interp);
                    }
                    t.elapsed().as_secs_f64() * 1e6 / f64::from(BATCHES)
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

fn main() {
    let label = std::env::args().nth(1).unwrap_or_default();
    println!("ERC-20 batches of 16 transfers, {BATCHES} per worker {label}");
    println!("| inputs | workers | µs per batch, mean | slowest worker |");
    println!("|---|---|---|---|");
    for shared in [true, false] {
        for workers in [1, 2, 4, 8] {
            let times = run(workers, shared);
            let mean = times.iter().sum::<f64>() / times.len() as f64;
            let max = times.iter().copied().fold(0.0, f64::max);
            let inputs = if shared { "shared" } else { "per worker" };
            println!("| {inputs} | {workers} | {mean:.2} | {max:.2} |");
        }
    }
}
