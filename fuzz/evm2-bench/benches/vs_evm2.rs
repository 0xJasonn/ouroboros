//! The concrete interpreter against revm and evm2 on the same calls (a copy of
//! `crates/concrete/benches/fuzz_exec.rs` with an `evm2` column), plain and recording what a
//! fuzzer records (frames, branches, jumps, storage keys and writes, Keccak inputs; revm
//! through an inspector, which records only branches, storage keys and Keccak inputs).
//!
//! Contracts are the symbolic interpreter's benchmark contracts (`crates/evm/benches/
//! contracts`), deployed on revm and its accounts copied into the world. Each benchmark runs
//! one batch of calls from the deployed state; the throughput is the batch's instruction count
//! (by revm), so `elem/s` reads as instructions per second. Every batch must give revm's
//! outputs before it is timed.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::print_stderr,
    clippy::indexing_slicing,
    reason = "a benchmark: bad input should stop it loudly, and it reports to the terminal"
)]

use std::rc::Rc;

use alloy_primitives::{Address, Bytes, U256, address};
use criterion::{BatchSize, Criterion, Throughput, criterion_group, criterion_main};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Outcome, Record, Tx, TxLists, World,
};
use revm::context::{BlockEnv, CfgEnv, Context, Journal, TxEnv};
use revm::context_interface::result::{ExecutionResult, Output};
use revm::database::{CacheDB, EmptyDB};
use revm::interpreter::Interpreter;
use revm::interpreter::interpreter_types::{Jumps, MemoryTr};
use revm::primitives::TxKind;
use revm::state::AccountInfo;
use revm::{ExecuteCommitEvm, InspectCommitEvm, Inspector, MainBuilder, MainContext};

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

const SENDER: Address = address!("0x1804c8AB1F12E6bbf3894d4083f33e07309d1f38");

type Db = CacheDB<EmptyDB>;
type Ctx = Context<BlockEnv, TxEnv, CfgEnv, Db, Journal<Db>, ()>;

fn bytecode(name: &str) -> Vec<u8> {
    let path = format!(
        "{}/../../crates/evm/benches/contracts/{name}.bin",
        env!("CARGO_MANIFEST_DIR")
    );
    alloy_primitives::hex::decode(std::fs::read_to_string(path).unwrap().trim()).unwrap()
}

fn word(v: U256) -> [u8; 32] {
    v.to_be_bytes()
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

struct Workload {
    name: &'static str,
    batch: Vec<(Address, Vec<u8>)>,
}

struct Plan {
    contracts: [Address; 5],
    creates: Vec<Vec<u8>>,
    setup: Vec<(Address, Vec<u8>)>,
    workloads: Vec<Workload>,
}

fn plan() -> Plan {
    let contracts @ [token, vault, looper, arith, hash_mem] =
        [1, 2, 3, 4, 5].map(|n| SENDER.create(n));
    let mut vault_init = bytecode("Vault");
    vault_init.extend_from_slice(&addr_word(token));
    let creates = vec![
        bytecode("Token"),
        vault_init,
        bytecode("Loop"),
        bytecode("Arith"),
        bytecode("HashMem"),
    ];
    let setup = vec![
        (
            token,
            calldata(
                0x40c1_0f19,
                &[
                    addr_word(SENDER),
                    word(U256::from(10u64).pow(U256::from(30u64))),
                ],
            ),
        ),
        (
            token,
            calldata(0x095e_a7b3, &[addr_word(vault), word(U256::MAX)]),
        ),
    ];
    let recipient = |i: u8| Address::with_last_byte(0x10 + i % 16);
    let one =
        |to: Address, selector: u32, n: u32| vec![(to, calldata(selector, &[word(U256::from(n))]))];
    let workloads = vec![
        Workload {
            name: "erc20_transfer",
            batch: (0..16)
                .map(|i| {
                    (
                        token,
                        calldata(
                            0xa905_9cbb,
                            &[addr_word(recipient(i)), word(U256::from(1u8))],
                        ),
                    )
                })
                .collect(),
        },
        Workload {
            name: "vault_deposit_withdraw",
            batch: (0..16)
                .map(|i| {
                    let (selector, amount) = if i % 2 == 0 {
                        (0xb6b5_5f25, 1000u32)
                    } else {
                        (0x2e1a_7d4d, 500)
                    };
                    (vault, calldata(selector, &[word(U256::from(amount))]))
                })
                .collect(),
        },
        Workload {
            name: "sum_to_n_100",
            batch: one(looper, 0x27cd_9d9e, 100),
        },
        Workload {
            name: "arith_10000",
            batch: one(arith, 0x921f_6d4c, 10_000),
        },
        Workload {
            name: "hash_mem_100",
            batch: one(hash_mem, 0x91db_39b9, 100),
        },
    ];
    Plan {
        contracts,
        creates,
        setup,
        workloads,
    }
}

// ---------- revm ----------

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
        gas_limit: 1 << 24,
        gas_price: 0,
        chain_id: Some(1),
        ..TxEnv::default()
    }
}

fn revm_out(r: ExecutionResult) -> Vec<u8> {
    match r {
        ExecutionResult::Success {
            output: Output::Call(b),
            ..
        } => b.to_vec(),
        ExecutionResult::Success {
            output: Output::Create(..),
            ..
        } => Vec::new(),
        other @ (ExecutionResult::Revert { .. } | ExecutionResult::Halt { .. }) => {
            panic!("revm: {other:?}")
        }
    }
}

#[derive(Default)]
struct Count(u64);

impl Inspector<Ctx> for Count {
    fn step(&mut self, _: &mut Interpreter, _: &mut Ctx) {
        self.0 += 1;
    }
}

/// The branches, storage keys and hash inputs that the concrete interpreter's `Record` records
/// among the rest, through revm's inspector.
#[derive(Default)]
struct RevmRecord {
    branches: Vec<(Address, usize, bool)>,
    storage: Vec<(Address, U256, bool)>,
    hashes: Vec<Vec<u8>>,
}

impl Inspector<Ctx> for RevmRecord {
    fn step(&mut self, interp: &mut Interpreter, _: &mut Ctx) {
        match interp.bytecode.opcode() {
            0x57 => {
                if let Ok(c) = interp.stack.peek(1) {
                    self.branches.push((
                        interp.input.target_address,
                        interp.bytecode.pc(),
                        !c.is_zero(),
                    ));
                }
            }
            op @ (0x54 | 0x55) => {
                if let Ok(k) = interp.stack.peek(0) {
                    self.storage
                        .push((interp.input.target_address, k, op == 0x55));
                }
            }
            0x20 => {
                if let (Ok(off), Ok(len)) = (interp.stack.peek(0), interp.stack.peek(1)) {
                    let (off, len) = (off.saturating_to::<usize>(), len.saturating_to::<usize>());
                    if off.saturating_add(len) <= interp.memory.size() {
                        self.hashes.push(interp.memory.slice_len(off, len).to_vec());
                    }
                }
            }
            _ => {}
        }
    }
}

// ---------- evm2 ----------

/// evm2 after the plan's creates and setup, with the sender's next nonce (evm2 checks
/// nonces). It charges gas, as revm does.
struct Evm2 {
    evm: evm2::Evm<'static, evm2::BaseEvmTypes>,
    nonce: u64,
}

impl Evm2 {
    const SPEC: evm2::SpecId = evm2::SpecId::PRAGUE;

    fn deployed(p: &Plan) -> Self {
        let mut db = evm2::evm::InMemoryDB::default();
        let sender = evm2::evm::AccountInfo {
            nonce: 1,
            ..Default::default()
        };
        db.insert_account_info(&SENDER, sender);
        let block = evm2::env::BlockEnvExt {
            gas_limit: U256::from(u64::MAX),
            basefee: U256::ZERO,
            ..evm2::env::BlockEnvExt::default()
        };
        let evm = evm2::Evm::new(
            Self::SPEC,
            block,
            evm2::ethereum::ethereum_tx_registry(Self::SPEC),
            db,
            evm2::Precompiles::base(Self::SPEC),
        );
        let mut e = Self { evm, nonce: 1 };
        for init in &p.creates {
            let tx = e.tx(TxKind::Create, init);
            e.run(&tx);
        }
        for (to, data) in &p.setup {
            let tx = e.tx(TxKind::Call(*to), data);
            e.run(&tx);
        }
        e
    }

    fn tx(&mut self, to: TxKind, input: &[u8]) -> evm2::ethereum::RecoveredTxEnvelope {
        let tx = alloy_consensus::TxLegacy {
            chain_id: None,
            nonce: self.nonce,
            gas_price: 0,
            gas_limit: 1 << 24,
            to,
            value: U256::ZERO,
            input: Bytes::copy_from_slice(input),
        };
        self.nonce += 1;
        alloy_consensus::transaction::Recovered::new_unchecked(
            evm2::ethereum::TxEnvelope::Legacy(tx),
            SENDER,
        )
    }

    fn run(&mut self, tx: &evm2::ethereum::RecoveredTxEnvelope) -> Vec<u8> {
        let r = self.evm.transact(tx).map(evm2::ExecutedTx::commit).unwrap();
        assert!(r.is_success(), "evm2: {:?}", r.stop);
        r.output.to_vec()
    }
}

// ---------- benchmarks ----------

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

fn exec<R: ouroboros_concrete::Recorder>(
    interp: &mut Interp<'_, R>,
    to: Address,
    input: &[u8],
) -> Vec<u8> {
    match interp.transact(&tx(to, input)) {
        Outcome::Halted(Halt::Return(data)) => data,
        Outcome::Halted(Halt::Stop) => Vec::new(),
        other @ (Outcome::Halted(_)
        | Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::Rejected(_)
        | Outcome::AssertionFailed
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_)) => {
            panic!("concrete: {other:?}")
        }
    }
}

fn block() -> Block {
    Block {
        gas_limit: U256::from(u64::MAX),
        chain_id: U256::from(1u8),
        ..Block::default()
    }
}

fn fuzz_exec(c: &mut Criterion) {
    let p = plan();
    let config = Config::default();

    let mut evm = revm_ctx(CacheDB::new(EmptyDB::default())).build_mainnet();
    evm.ctx.journaled_state.database.insert_account_info(
        SENDER,
        AccountInfo {
            nonce: 1,
            ..AccountInfo::default()
        },
    );
    for init in &p.creates {
        evm.transact_commit(revm_tx(TxKind::Create, init)).unwrap();
    }
    for (to, data) in &p.setup {
        evm.transact_commit(revm_tx(TxKind::Call(*to), data))
            .unwrap();
    }
    let db = evm.ctx.journaled_state.database.clone();
    let mut world = World::default();
    for address in p.contracts {
        let account = &db.cache.accounts[&address];
        let code = account.info.code.as_ref().unwrap().original_bytes();
        let mut deployed = Account::with_code(Rc::new(Code::new(&code, config.hardfork)));
        deployed.nonce = account.info.nonce;
        deployed.storage = account
            .storage
            .iter()
            .filter(|(_, v)| !v.is_zero())
            .map(|(k, v)| (*k, *v))
            .collect();
        world.accounts.insert(address, deployed);
    }

    for w in &p.workloads {
        let mut ours = Interp::new(world.clone(), block(), config, ());
        let mut evm = revm_ctx(db.clone()).build_mainnet_with_inspector(Count::default());
        let mut e2 = Evm2::deployed(&p);
        for (to, data) in &w.batch {
            let theirs = revm_out(
                evm.inspect_tx_commit(revm_tx(TxKind::Call(*to), data))
                    .unwrap(),
            );
            assert_eq!(exec(&mut ours, *to, data), theirs, "{}", w.name);
            let tx = e2.tx(TxKind::Call(*to), data);
            assert_eq!(e2.run(&tx), theirs, "evm2, {}", w.name);
        }
        let instructions = evm.inspector.0;
        eprintln!(
            "{}: {instructions} instructions per batch of {} calls",
            w.name,
            w.batch.len()
        );

        let mut group = c.benchmark_group(w.name);
        group.throughput(Throughput::Elements(instructions));
        group.bench_function("concrete", |b| {
            b.iter_batched(
                || Interp::new(world.clone(), block(), config, ()),
                |mut i| {
                    for (to, data) in &w.batch {
                        std::hint::black_box(i.transact(&tx(*to, data)));
                    }
                    i
                },
                BatchSize::SmallInput,
            );
        });
        group.bench_function("concrete_record", |b| {
            b.iter_batched(
                || Interp::new(world.clone(), block(), config, Record::default()),
                |mut i| {
                    for (to, data) in &w.batch {
                        std::hint::black_box(i.transact(&tx(*to, data)));
                    }
                    i
                },
                BatchSize::SmallInput,
            );
        });
        let txs: Vec<TxEnv> = w
            .batch
            .iter()
            .map(|(to, data)| revm_tx(TxKind::Call(*to), data))
            .collect();
        group.bench_function("revm", |b| {
            b.iter_batched(
                || (revm_ctx(db.clone()).build_mainnet(), txs.clone()),
                |(mut evm, txs)| {
                    for tx in txs {
                        std::hint::black_box(evm.transact_commit(tx).unwrap());
                    }
                    evm
                },
                BatchSize::SmallInput,
            );
        });
        group.bench_function("evm2", |b| {
            b.iter_batched(
                || {
                    let mut e2 = Evm2::deployed(&p);
                    let txs: Vec<_> = w
                        .batch
                        .iter()
                        .map(|(to, data)| e2.tx(TxKind::Call(*to), data))
                        .collect();
                    (e2, txs)
                },
                |(mut e2, txs)| {
                    for tx in &txs {
                        std::hint::black_box(e2.run(tx));
                    }
                    e2
                },
                BatchSize::SmallInput,
            );
        });
        group.bench_function("revm_record", |b| {
            b.iter_batched(
                || {
                    (
                        revm_ctx(db.clone()).build_mainnet_with_inspector(RevmRecord::default()),
                        txs.clone(),
                    )
                },
                |(mut evm, txs)| {
                    for tx in txs {
                        std::hint::black_box(evm.inspect_tx_commit(tx).unwrap());
                    }
                    evm
                },
                BatchSize::SmallInput,
            );
        });
        group.finish();
    }
}

criterion_group!(benches, fuzz_exec);
criterion_main!(benches);
