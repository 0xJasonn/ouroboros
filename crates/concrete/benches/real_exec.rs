//! Replays the real-contract corpus's call sequences (`tests/realworld.rs`), the closest workload here to
//! the fuzzer's: random ABI-typed calls into tokens, vaults, WETH, NFTs, Uniswap V2 and halmos's examples.
//! Each scenario's batch is all its sequences, each from the state after setup; the optimized build only.
//!
//! `REAL_CORPUS=<dir> cargo bench -p ouroboros-concrete --bench real_exec`; without `REAL_CORPUS` it
//! registers nothing.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::print_stderr,
    reason = "a benchmark: setup failures are bugs in the corpus"
)]

use std::path::PathBuf;

use criterion::{BatchSize, Criterion, Throughput, criterion_group, criterion_main};
use evm2state::State;
use ouroboros_concrete::{Config, Interp, Tx, TxLists};
use realcorpus::{Call, TX_GAS, block, deployed, parse, scenarios, world_of};
use revm::{
    Context, ExecuteCommitEvm, MainBuilder, MainContext,
    bytecode::Bytecode,
    context::{BlockEnv, CfgEnv, TxEnv},
    database::{CacheDB, EmptyDB},
    primitives::{Bytes, TxKind},
    state::AccountInfo,
};

#[expect(dead_code, reason = "the differential tests' helpers")]
#[path = "../tests/evm2state/mod.rs"]
mod evm2state;
#[path = "../tests/realcorpus/mod.rs"]
mod realcorpus;

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

/// revm's database holding `state`.
fn revm_db(state: &State) -> CacheDB<EmptyDB> {
    let mut db = CacheDB::new(EmptyDB::default());
    for (&address, (balance, nonce, code, storage)) in state {
        db.insert_account_info(
            address,
            AccountInfo {
                balance: *balance,
                nonce: *nonce,
                code: Some(Bytecode::new_raw(Bytes::copy_from_slice(code))),
                ..AccountInfo::default()
            },
        );
        for (&key, &value) in storage {
            db.insert_account_storage(address, key, value).unwrap();
        }
    }
    db
}

fn tx_env(call: &Call) -> TxEnv {
    TxEnv {
        kind: TxKind::Call(call.to),
        caller: call.from,
        value: call.value,
        data: Bytes::copy_from_slice(&call.data),
        gas_limit: TX_GAS,
        gas_price: 0,
        chain_id: Some(1),
        ..TxEnv::default()
    }
}

fn real_exec(c: &mut Criterion) {
    let Some(corpus) = std::env::var_os("REAL_CORPUS").map(PathBuf::from) else {
        eprintln!("REAL_CORPUS isn't set: no benchmarks");
        return;
    };
    for dir in scenarios(&corpus) {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        let Some(base) = name.strip_suffix("-optimize") else {
            continue;
        };
        let s = parse(&dir.join("txs.txt"));
        let (state, _) = deployed(&s, &name);
        let world = world_of(&state);
        let db = revm_db(&state);
        let calls: usize = s.sequences.iter().map(Vec::len).sum();
        let mut group = c.benchmark_group(format!("real/{base}"));
        group.throughput(Throughput::Elements(calls as u64));
        group.bench_function("concrete", |b| {
            b.iter_batched(
                || {
                    (0..s.sequences.len())
                        .map(|_| Interp::new(world.clone(), block(), Config::default(), ()))
                        .collect::<Vec<_>>()
                },
                |mut interps| {
                    for (ours, sequence) in interps.iter_mut().zip(&s.sequences) {
                        for call in sequence {
                            std::hint::black_box(ours.transact(&Tx {
                                caller: call.from,
                                origin: call.from,
                                to: ouroboros_concrete::To::Call(call.to),
                                value: call.value,
                                input: call.data.clone(),
                                gas_price: alloy_primitives::U256::ZERO,
                                gas_limit: TX_GAS,
                                lists: TxLists::default(),
                            }));
                        }
                    }
                    interps
                },
                BatchSize::LargeInput,
            );
        });
        group.bench_function("revm", |b| {
            b.iter_batched(
                || {
                    (0..s.sequences.len())
                        .map(|_| {
                            Context::mainnet()
                                .with_db(db.clone())
                                .modify_block_chained(|b: &mut BlockEnv| {
                                    b.gas_limit = u64::MAX;
                                    b.basefee = 0;
                                    b.timestamp = alloy_primitives::U256::from(1u8);
                                })
                                .modify_cfg_chained(|c: &mut CfgEnv| {
                                    c.disable_nonce_check = true;
                                    c.tx_gas_limit_cap = Some(u64::MAX);
                                })
                                .build_mainnet()
                        })
                        .collect::<Vec<_>>()
                },
                |mut evms| {
                    for (evm, sequence) in evms.iter_mut().zip(&s.sequences) {
                        for call in sequence {
                            std::hint::black_box(evm.transact_commit(tx_env(call)).unwrap());
                        }
                    }
                    evms
                },
                BatchSize::LargeInput,
            );
        });
        group.finish();
    }
}

criterion_group!(benches, real_exec);
criterion_main!(benches);
