//! Contracts from solar's SolSmith generator, compiled by solc three ways, run through
//! the concrete interpreter, evm2 and the symbolic engine: each transaction of each case
//! must halt, return, log and leave storage alike, and `Record` must see what an evm2
//! inspector sees. This is compiler-shaped code the item generator of
//! `differential.rs` doesn't make: dispatchers, ABI decoding and its reverts, Keccak
//! mapping slots, events, memory arrays with bounds checks.
//!
//! The corpus isn't in the repository. With one in a directory, run
//! `SOLSMITH_CORPUS=<dir> cargo nextest run -p ouroboros-concrete --test solsmith
//! --run-ignored only`.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::print_stderr,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use alloy_primitives::{Address, TxKind, U256, address, keccak256};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Log, Outcome, Record, Tx, TxLists, World,
};
use ouroboros_evm::{Calldata, Env, Hardfork, InitialStorage, Input, MemSize, Program, explore};
use ouroboros_expr::ExprPool;

mod common;
#[expect(dead_code, reason = "the differential tests' helpers")]
mod evm2state;
use common::{
    Oracle, comparable, engine_halt, engine_logs, engine_writes, evm2_gas, evm2_halt, evm2_logs,
};
use evm2state::{State, evm, transact};

const TARGET: Address = address!("0x1000000000000000000000000000000000000001");
const SENDER: Address = address!("0x3000000000000000000000000000000000000003");
/// Osaka caps a transaction's gas at 2^24 (EIP-7825).
const TX_GAS: u64 = 1 << 24;
const MODES: [&str; 3] = ["plain", "optimize", "via-ir"];

fn selector(signature: &str) -> [u8; 4] {
    let hash = keccak256(signature);
    [hash[0], hash[1], hash[2], hash[3]]
}

fn word(value: U256) -> [u8; 32] {
    value.to_be_bytes()
}

fn setup(seed: U256) -> Vec<u8> {
    [&selector("setup(uint256)")[..], &word(seed)].concat()
}

fn observe(key: U256) -> Vec<u8> {
    [&selector("observe(uint256)")[..], &word(key)].concat()
}

/// `run(a, b, data)`, ABI-encoded.
fn run_call(a: U256, b: U256, data: &[u8]) -> Vec<u8> {
    let mut out = selector("run(uint256,uint256,bytes)").to_vec();
    out.extend(word(a));
    out.extend(word(b));
    out.extend(word(U256::from(0x60u8)));
    out.extend(word(U256::from(data.len())));
    out.extend(data);
    out.resize(out.len() + (32 - data.len() % 32) % 32, 0);
    out
}

/// One case: transactions from a fresh deployment, each with the value it sends.
struct Case {
    name: String,
    txs: Vec<(Vec<u8>, U256)>,
}

/// `setup(seed)`, then `run`, then `observe((a + b) & 7)`, as solar's runner calls them.
fn standard(name: String, seed: U256, a: U256, b: U256, data: &[u8]) -> Case {
    let key = a.wrapping_add(b) & U256::from(7u8);
    Case {
        name,
        txs: vec![
            (setup(seed), U256::ZERO),
            (run_call(a, b, data), U256::ZERO),
            (observe(key), U256::ZERO),
        ],
    }
}

/// splitmix64: random words without another dependency.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn word(&mut self) -> U256 {
        match self.next() % 4 {
            0 => U256::from(self.next() % 1024),
            1 => U256::MAX - U256::from(self.next() % 1024),
            _ => U256::from_limbs([self.next(), self.next(), self.next(), self.next()]),
        }
    }
}

fn cases(seed: u64) -> Vec<Case> {
    let u64_max = U256::from(u64::MAX);
    let n = |v: u64| U256::from(v);
    let range = |len: u8| (0..len).collect::<Vec<u8>>();
    // solar's edge cases (`fuzz/fandango/run_source_runtime.py`).
    let mut cases = vec![
        standard("edge 0".into(), n(0), n(0), n(0), b""),
        standard("edge 1".into(), n(1), n(1), n(1), b"\x00"),
        standard("edge 2".into(), n(7), n(7), n(8), &range(31)),
        standard("edge 3".into(), n(1023), n(255), n(256), &range(32)),
        standard(
            "edge 4".into(),
            U256::MAX,
            u64_max,
            u64_max - n(1),
            &range(33),
        ),
        standard("edge 5".into(), n(0x45D_9F3B), n(0), u64_max, &[0xff; 16]),
        standard(
            "edge 6".into(),
            n(0xDEAD_BEEF),
            u64_max,
            n(0),
            &[&[0x80u8][..], &[0; 32]].concat(),
        ),
        standard(
            "edge 7".into(),
            n(0x0123_4567_89AB_CDEF),
            n(u64::from(u32::MAX)),
            n(1 << 32),
            &[1, 3, 5, 8, 13, 21],
        ),
    ];
    // solar's generated cases.
    for index in 0..24u64 {
        let s = n((index + 1) * 0x45D_9F3B);
        let a = (s ^ n((index + 1) * 17)) & u64_max;
        let b = ((s >> 3) + n(index * 31 + 1)) & u64_max;
        let data: Vec<u8> = (0..index % 34)
            .map(|j| u8::try_from((s + n(j * 13)) & n(0xff)).unwrap())
            .collect();
        cases.push(standard(format!("solar {index}"), s, a, b, &data));
    }
    // Random words and bytes, and repeated runs over one state.
    let mut rng = Rng(seed);
    for index in 0..16 {
        let len = usize::try_from(rng.next() % 100).unwrap();
        let data: Vec<u8> = (0..len).map(|_| rng.next().to_le_bytes()[0]).collect();
        let mut case = standard(
            format!("random {index}"),
            rng.word(),
            rng.word(),
            rng.word(),
            &data,
        );
        let again = run_call(rng.word(), rng.word(), &data[..len / 2]);
        case.txs.insert(2, (again, U256::ZERO));
        cases.push(case);
    }
    // What the ABI decoder and the dispatcher reject.
    let good = run_call(n(3), n(5), b"hello");
    let malformed: Vec<(&str, Vec<u8>, U256)> = vec![
        (
            "truncated data",
            good[..good.len() - 1].to_vec(),
            U256::ZERO,
        ),
        ("truncated head", good[..4 + 64].to_vec(), U256::ZERO),
        ("selector only", good[..4].to_vec(), U256::ZERO),
        ("short selector", good[..3].to_vec(), U256::ZERO),
        (
            "unknown selector",
            [&[0xde, 0xad, 0xbe, 0xef][..], &good[4..]].concat(),
            U256::ZERO,
        ),
        ("empty", Vec::new(), U256::ZERO),
        ("value to run", good.clone(), n(1)),
        ("value to setup", setup(n(9)), n(1)),
        (
            "huge offset",
            {
                let mut c = good.clone();
                c[4 + 64..4 + 96].copy_from_slice(&[0xff; 32]);
                c
            },
            U256::ZERO,
        ),
        (
            "huge length",
            {
                let mut c = good.clone();
                c[4 + 96..4 + 128].copy_from_slice(&[0xff; 32]);
                c
            },
            U256::ZERO,
        ),
        (
            "offset past end",
            {
                let mut c = good.clone();
                c[4 + 64..4 + 96].copy_from_slice(&word(n(0x1000)));
                c
            },
            U256::ZERO,
        ),
        (
            "length past end",
            {
                let mut c = good.clone();
                c[4 + 96..4 + 128].copy_from_slice(&word(n(40)));
                c
            },
            U256::ZERO,
        ),
    ];
    for (name, calldata, value) in malformed {
        cases.push(Case {
            name: name.into(),
            txs: vec![
                (setup(n(42)), U256::ZERO),
                (calldata, value),
                (observe(n(2)), U256::ZERO),
            ],
        });
    }
    cases
}

/// One transaction's results, as all three are compared.
#[derive(Debug, PartialEq, Eq)]
struct TxRun {
    halt: Halt,
    logs: Vec<Log>,
    /// The target's nonzero storage afterwards.
    storage: BTreeMap<U256, U256>,
}

fn engine_env(calldata: &[u8], value: U256, storage: &BTreeMap<U256, U256>) -> Env {
    Env {
        address: TARGET,
        caller: Input::Concrete(SENDER),
        origin: Input::Concrete(SENDER),
        callvalue: Input::Concrete(value),
        calldata: Calldata::Concrete(calldata.to_vec()),
        gasprice: U256::ZERO,
        coinbase: Input::Concrete(Address::ZERO),
        timestamp: Input::Concrete(U256::from(1u8)),
        number: U256::ZERO,
        prevrandao: U256::ZERO,
        gaslimit: U256::from(u64::MAX),
        chainid: U256::from(1u8),
        basefee: U256::ZERO,
        blobbasefee: U256::from(1u8),
        storage: InitialStorage::Concrete(storage.clone()),
        balance: Input::Concrete(value),
        nonce: 1,
        accounts: BTreeMap::new(),
    }
}

fn engine_run(
    program: &Program,
    calldata: &[u8],
    value: U256,
    before: &BTreeMap<U256, U256>,
) -> TxRun {
    let config = ouroboros_evm::Config {
        memory_limit: MemSize::new(1 << 20),
        step_limit: 1_000_000,
        ..ouroboros_evm::Config::default()
    };
    let mut pool = ExprPool::new();
    let exploration = explore(
        &mut pool,
        program,
        &engine_env(calldata, value, before),
        &config,
    );
    let [path] = exploration.paths.as_slice() else {
        panic!("a concrete run forked");
    };
    let halt = engine_halt(&path.outcome).expect("the engine's step limit");
    let mut storage = before.clone();
    if matches!(halt, Halt::Stop | Halt::Return(_)) {
        for (key, value) in engine_writes(&mut pool, path.state.storage(TARGET)) {
            if value.is_zero() {
                storage.remove(&key);
            } else {
                storage.insert(key, value);
            }
        }
    }
    TxRun {
        halt,
        logs: engine_logs(&path.logs),
        storage,
    }
}

/// Runs every case on `code`, counting how the transactions compared ended.
fn check_contract(
    code: &[u8],
    seed: u64,
    context: &str,
    ended: &mut BTreeMap<&'static str, usize>,
) {
    let program = Program::decode(code);
    for case in cases(seed) {
        let mut world = World::default();
        world.accounts.insert(
            TARGET,
            Account {
                nonce: 1,
                ..Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka)))
            },
        );
        world.accounts.insert(
            SENDER,
            Account {
                balance: U256::from(u128::MAX),
                ..Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)))
            },
        );
        let block = Block {
            timestamp: U256::from(1u8),
            gas_limit: U256::from(u64::MAX),
            chain_id: U256::from(1u8),
            blob_basefee: U256::from(1u8),
            ..Block::default()
        };
        let mut ours = Interp::new(world, block, Config::default(), Record::default());

        let mut state = State::new();
        state.insert(TARGET, (U256::ZERO, 1, code.to_vec(), BTreeMap::new()));
        state.insert(
            SENDER,
            (U256::from(u128::MAX), 0, Vec::new(), BTreeMap::new()),
        );
        let mut evm = evm(&state);

        for (index, (calldata, value)) in case.txs.iter().enumerate() {
            let context = format!(
                "{context}, case {}, tx {index}, calldata {}",
                case.name,
                alloy_primitives::hex::encode(calldata)
            );
            let before: BTreeMap<U256, U256> = ours.world.accounts[&TARGET]
                .storage
                .iter()
                .map(|(&k, &v)| (k, v))
                .collect();
            ours.rec.clear();
            let outcome = ours.transact(&Tx {
                caller: SENDER,
                origin: SENDER,
                to: ouroboros_concrete::To::Call(TARGET),
                value: *value,
                input: calldata.clone(),
                gas_price: U256::ZERO,
                gas_limit: TX_GAS,
                lists: TxLists::default(),
            });
            let Outcome::Halted(halt) = outcome else {
                panic!("not run: {outcome:?}, {context}");
            };
            let mine = TxRun {
                halt,
                logs: ours.logs.clone(),
                storage: ours.world.accounts[&TARGET]
                    .storage
                    .iter()
                    .map(|(&k, &v)| (k, v))
                    .collect(),
            };

            assert_eq!(
                mine,
                engine_run(&program, calldata, *value, &before),
                "the engine, {context}"
            );

            let mut oracle = Oracle::default();
            let result = transact(
                &mut evm,
                &mut state,
                SENDER,
                TxKind::Call(TARGET),
                *value,
                calldata,
                TX_GAS,
                &mut oracle,
            );
            let theirs = TxRun {
                halt: evm2_halt(&result),
                logs: evm2_logs(&result),
                storage: state[&TARGET].3.clone(),
            };
            let mine = TxRun {
                halt: comparable(mine.halt),
                ..mine
            };
            assert_eq!(mine, theirs, "evm2, {context}");
            assert_eq!(
                (ours.gas_used, ours.gas_refunded),
                evm2_gas(&result),
                "gas used and refunded, {context}"
            );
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
            *ended.entry(kind).or_default() += 1;
        }
    }
}

fn programs(corpus: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(corpus)
        .unwrap_or_else(|e| panic!("{}: {e}", corpus.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("plain.hex").is_file())
        .collect();
    dirs.sort();
    dirs
}

#[test]
#[ignore = "needs a SolSmith corpus in SOLSMITH_CORPUS; see the module docs"]
fn solsmith_contracts_match_evm2_and_the_engine() {
    let corpus = PathBuf::from(std::env::var("SOLSMITH_CORPUS").expect("SOLSMITH_CORPUS"));
    let programs = programs(&corpus);
    assert!(!programs.is_empty(), "no programs in {}", corpus.display());
    let mut ended = BTreeMap::new();
    for (seed, dir) in (1u64..).zip(&programs) {
        for mode in MODES {
            let hex = std::fs::read_to_string(dir.join(format!("{mode}.hex"))).unwrap();
            let code = alloy_primitives::hex::decode(hex.trim()).unwrap();
            let context = format!("{} {mode}", dir.display());
            check_contract(&code, seed, &context, &mut ended);
        }
    }
    let compared: usize = ended.values().sum();
    eprintln!(
        "{} programs x {} modes: {compared} transactions compared, ended {ended:?}",
        programs.len(),
        MODES.len()
    );
}
