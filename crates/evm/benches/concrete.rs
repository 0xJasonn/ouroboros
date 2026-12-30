//! The interpreter on concrete transactions, against revm on the same bytecode.
//!
//! Every input is concrete, so this times the concrete fast path alone: no expressions are
//! built and no solver runs. A concolic fuzzer could run its inputs on it (ouroboros's fuzzer
//! runs `ouroboros_concrete` instead), so revm's time is the target. Contracts are `benches/contracts/Bench.sol`, built with
//! `solc 0.8.29 --optimize`; the loops follow the `interp` workloads of Foundry's evm2
//! benchmark (an unchecked arithmetic loop, and Keccak over rewritten memory).
//!
//! Each benchmark runs one batch of calls from the state after deployment, and its
//! throughput is the number of instructions the batch runs (counted by revm), so criterion's
//! `elem/s` reads as instructions per second. Before timing, every batch runs through both
//! interpreters and must give the same outputs: a faster interpreter that answers
//! differently measures nothing.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::print_stderr,
    clippy::indexing_slicing,
    reason = "a benchmark: bad input should stop it loudly, and it reports to the terminal"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, Bytes, U256, address};
use criterion::{BatchSize, Criterion, Throughput, criterion_group, criterion_main};
use ouroboros_evm::forge_env::SENDER;
use ouroboros_evm::{
    Account, Calldata, Config, Env, Halt, InitialStorage, Input, NoArtifacts, Outcome, Program,
    ReturnData, State, To, TxInput, explore_tx,
};
use ouroboros_expr::ExprPool;
use revm::context::{BlockEnv, CfgEnv, Context, Journal, TxEnv};
use revm::context_interface::result::{ExecutionResult, Output};
use revm::database::{CacheDB, EmptyDB};
use revm::interpreter::Interpreter;
use revm::primitives::TxKind;
use revm::state::AccountInfo;
use revm::{ExecuteCommitEvm, InspectCommitEvm, Inspector, MainBuilder, MainContext};

/// The address [`Env`] runs at; no transaction here uses it.
const UNUSED: Address = address!("0x00000000000000000000000000000000000000aa");

type Db = CacheDB<EmptyDB>;
type Ctx = Context<BlockEnv, TxEnv, CfgEnv, Db, Journal<Db>, ()>;

#[derive(Clone)]
enum Step {
    Create(Vec<u8>),
    Call(Address, Vec<u8>),
}

fn bytecode(name: &str) -> Vec<u8> {
    let path = format!(
        "{}/benches/contracts/{name}.bin",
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
    batch: Vec<Step>,
    /// A read after the batch, so a workload whose calls only return `true` still compares
    /// the state it leaves.
    check: Option<Step>,
}

/// Deployment and funding, then the workloads. The sender's nonce starts at 1, so the
/// contracts land at its creates 1 to 5.
fn plan() -> (Vec<Step>, Vec<Workload>) {
    let [token, vault, looper, arith, hash_mem] = [1, 2, 3, 4, 5].map(|n| SENDER.create(n));
    let mut vault_init = bytecode("Vault");
    vault_init.extend_from_slice(&addr_word(token));
    let setup = vec![
        Step::Create(bytecode("Token")),
        Step::Create(vault_init),
        Step::Create(bytecode("Loop")),
        Step::Create(bytecode("Arith")),
        Step::Create(bytecode("HashMem")),
        // mint(sender, 10^30), approve(vault, max)
        Step::Call(
            token,
            calldata(
                0x40c1_0f19,
                &[
                    addr_word(SENDER),
                    word(U256::from(10u64).pow(U256::from(30u64))),
                ],
            ),
        ),
        Step::Call(
            token,
            calldata(0x095e_a7b3, &[addr_word(vault), word(U256::MAX)]),
        ),
    ];
    let recipient = |i: u8| Address::with_last_byte(0x10 + i % 16);
    let one = |to: Address, selector: u32, n: u32| {
        vec![Step::Call(to, calldata(selector, &[word(U256::from(n))]))]
    };
    let workloads = vec![
        Workload {
            name: "erc20_transfer",
            // transfer(recipient, 1)
            batch: (0..16)
                .map(|i| {
                    Step::Call(
                        token,
                        calldata(
                            0xa905_9cbb,
                            &[addr_word(recipient(i)), word(U256::from(1u8))],
                        ),
                    )
                })
                .collect(),
            // balanceOf(recipient 0)
            check: Some(Step::Call(
                token,
                calldata(0x70a0_8231, &[addr_word(recipient(0))]),
            )),
        },
        Workload {
            name: "vault_deposit_withdraw",
            // deposit(1000), withdraw(500), each a call into the token
            batch: (0..16)
                .map(|i| {
                    if i % 2 == 0 {
                        Step::Call(vault, calldata(0xb6b5_5f25, &[word(U256::from(1000u32))]))
                    } else {
                        Step::Call(vault, calldata(0x2e1a_7d4d, &[word(U256::from(500u32))]))
                    }
                })
                .collect(),
            // totalShares()
            check: Some(Step::Call(vault, calldata(0x3a98_ef39, &[]))),
        },
        Workload {
            name: "sum_to_n_100",
            batch: one(looper, 0x27cd_9d9e, 100),
            check: None,
        },
        Workload {
            name: "arith_10000",
            batch: one(arith, 0x921f_6d4c, 10_000),
            check: None,
        },
        Workload {
            name: "hash_mem_100",
            batch: one(hash_mem, 0x91db_39b9, 100),
            check: None,
        },
    ];
    (setup, workloads)
}

// ---------- ouroboros ----------

#[derive(Clone)]
struct Ouro {
    pool: ExprPool,
    state: State,
}

impl Ouro {
    fn new() -> Self {
        let mut pool = ExprPool::new();
        let sender = Account {
            code: Vec::new(),
            storage: InitialStorage::Concrete(BTreeMap::new()),
            balance: Input::Concrete(U256::ZERO),
            nonce: 1,
        };
        let env = Env {
            address: UNUSED,
            accounts: BTreeMap::from([(SENDER, sender)]),
            ..Env::default()
        };
        let state = State::new(&mut pool, &Program::decode(&[]), &env);
        Ouro { pool, state }
    }

    fn exec(&mut self, config: &Config, step: &Step) -> Vec<u8> {
        let to = match step {
            Step::Create(initcode) => To::Create {
                initcode: initcode.clone(),
            },
            Step::Call(a, d) => To::Call {
                address: *a,
                calldata: Calldata::Concrete(d.clone()),
            },
        };
        let tx = TxInput {
            caller: Input::Concrete(SENDER),
            origin: Input::Concrete(SENDER),
            callvalue: Input::Concrete(U256::ZERO),
            gasprice: U256::ZERO,
            to,
        };
        let ex = explore_tx(&mut self.pool, &self.state, &tx, config, &NoArtifacts);
        assert_eq!(ex.paths.len(), 1, "a concrete call forked");
        let path = ex.paths.into_iter().next().unwrap();
        let out = match &path.outcome {
            Outcome::Halted(Halt::Stop) => Vec::new(),
            Outcome::Halted(Halt::Return(ReturnData::Bytes(b))) => {
                b.iter().map(|x| x.concrete().unwrap()).collect()
            }
            other @ (Outcome::Halted(_)
            | Outcome::Stuck(_)
            | Outcome::AssertionFailed { .. }
            | Outcome::AssumedAway) => {
                panic!("ouroboros: {other:?}")
            }
        };
        self.state = path.state;
        // A create returns the deployed code; revm's result keeps only call output.
        if matches!(step, Step::Create(_)) {
            Vec::new()
        } else {
            out
        }
    }
}

// ---------- revm ----------

/// No gas limits that matter: ouroboros doesn't model gas, so revm must never run out.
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

fn revm_db() -> Db {
    let mut db = CacheDB::new(EmptyDB::default());
    db.insert_account_info(
        SENDER,
        AccountInfo {
            nonce: 1,
            ..AccountInfo::default()
        },
    );
    db
}

fn revm_tx(step: &Step) -> TxEnv {
    let (kind, data) = match step {
        Step::Create(i) => (TxKind::Create, i.clone()),
        Step::Call(a, d) => (TxKind::Call(*a), d.clone()),
    };
    TxEnv {
        kind,
        caller: SENDER,
        data: Bytes::from(data),
        gas_limit: 1_000_000_000,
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

/// Counts instructions, for the throughput.
#[derive(Default)]
struct Count(u64);

impl Inspector<Ctx> for Count {
    fn step(&mut self, _: &mut Interpreter, _: &mut Ctx) {
        self.0 += 1;
    }
}

// ---------- benchmarks ----------

fn concrete(c: &mut Criterion) {
    let (setup, workloads) = plan();
    let config = Config::default();

    let mut ouro = Ouro::new();
    let mut evm = revm_ctx(revm_db()).build_mainnet();
    for step in &setup {
        assert_eq!(
            ouro.exec(&config, step),
            revm_out(evm.transact_commit(revm_tx(step)).unwrap())
        );
    }
    let db = evm.ctx.journaled_state.database.clone();

    for w in &workloads {
        // Agreement, on the batch and on the state it leaves.
        let mut o = ouro.clone();
        let mut evm = revm_ctx(db.clone()).build_mainnet_with_inspector(Count::default());
        for step in &w.batch {
            assert_eq!(
                o.exec(&config, step),
                revm_out(evm.inspect_tx_commit(revm_tx(step)).unwrap()),
                "{}",
                w.name
            );
        }
        let instructions = evm.inspector.0;
        if let Some(step) = &w.check {
            assert_eq!(
                o.exec(&config, step),
                revm_out(evm.transact_commit(revm_tx(step)).unwrap()),
                "{}",
                w.name
            );
        }
        eprintln!(
            "{}: {instructions} instructions per batch of {} calls",
            w.name,
            w.batch.len()
        );

        let mut group = c.benchmark_group(w.name);
        group.throughput(Throughput::Elements(instructions));
        group.bench_function("ouroboros", |b| {
            b.iter_batched(
                || ouro.clone(),
                |mut o| {
                    for step in &w.batch {
                        std::hint::black_box(o.exec(&config, step));
                    }
                    o
                },
                BatchSize::SmallInput,
            );
        });
        let txs: Vec<TxEnv> = w.batch.iter().map(revm_tx).collect();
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
        group.finish();
    }
}

criterion_group!(benches, concrete);
criterion_main!(benches);
