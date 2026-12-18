//! Which instruction pairs and triples run most often, to choose what to fuse.
//!
//!     cargo run --release --example pairs -- /path/to/solsmith-corpus
//!
//! Counts executed instructions under revm: the benchmark contracts' workloads, then every
//! `SolSmith` program (all three solc modes) through setup, run and observe. A sequence is
//! counted only inside one frame, and never across a `JUMPDEST` after its first instruction,
//! since a jump can land there.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::cast_precision_loss,
    clippy::cast_possible_truncation,
    clippy::print_stdout,
    reason = "a one-off measurement, reported to the terminal"
)]

use std::collections::BTreeMap;
use std::path::Path;

use alloy_primitives::{Address, Bytes, U256, address, keccak256};
use revm::bytecode::{Bytecode, OpCode};
use revm::context::{BlockEnv, CfgEnv, Context, Journal, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::interpreter::Interpreter;
use revm::interpreter::interpreter_types::Jumps;
use revm::primitives::TxKind;
use revm::state::AccountInfo;
use revm::{InspectCommitEvm, Inspector, MainBuilder, MainContext};

type Db = CacheDB<EmptyDB>;
type Ctx = Context<BlockEnv, TxEnv, CfgEnv, Db, Journal<Db>, ()>;

const SENDER: Address = address!("0x3000000000000000000000000000000000000003");
const TARGET: Address = address!("0x1000000000000000000000000000000000000001");

#[derive(Default)]
struct Counts {
    /// The last instructions of each live frame, by call depth.
    last: Vec<(u8, u8)>,
    ops: BTreeMap<u8, u64>,
    pairs: BTreeMap<(u8, u8), u64>,
    triples: BTreeMap<(u8, u8, u8), u64>,
    total: u64,
}

const NONE: u8 = 0xfe;

impl Inspector<Ctx> for Counts {
    fn step(&mut self, interp: &mut Interpreter, ctx: &mut Ctx) {
        let depth = ctx.journaled_state.depth;
        self.last.resize(depth + 1, (NONE, NONE));
        let op = interp.bytecode.opcode();
        let (a, b) = self.last[depth];
        self.total += 1;
        *self.ops.entry(op).or_default() += 1;
        if op == 0x5b {
            self.last[depth] = (NONE, op);
            return;
        }
        if b != NONE {
            *self.pairs.entry((b, op)).or_default() += 1;
            if a != NONE {
                *self.triples.entry((a, b, op)).or_default() += 1;
            }
        }
        // A JUMPDEST can start a sequence but not continue one.
        let a = if b == 0x5b { NONE } else { b };
        self.last[depth] = (a, op);
    }
}

fn name(op: u8) -> String {
    OpCode::new(op).map_or_else(|| format!("0x{op:02x}"), |o| o.as_str().to_owned())
}

fn ctx() -> Ctx {
    Context::mainnet()
        .with_db(CacheDB::new(EmptyDB::default()))
        .modify_block_chained(|b: &mut BlockEnv| {
            b.gas_limit = u64::MAX;
            b.basefee = 0;
        })
        .modify_cfg_chained(|c: &mut CfgEnv| {
            c.disable_nonce_check = true;
            c.tx_gas_limit_cap = Some(u64::MAX);
        })
}

fn tx(kind: TxKind, data: &[u8]) -> TxEnv {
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

fn selector(signature: &str) -> Vec<u8> {
    keccak256(signature.as_bytes())[..4].to_vec()
}

fn word(v: U256) -> [u8; 32] {
    v.to_be_bytes()
}

fn call(signature: &str, words: &[[u8; 32]]) -> Vec<u8> {
    let mut d = selector(signature);
    for w in words {
        d.extend_from_slice(w);
    }
    d
}

fn report(title: &str, c: &Counts) {
    let pct = |n: u64| 100.0 * n as f64 / c.total as f64;
    println!("\n## {title}: {} instructions\n", c.total);
    let mut ops: Vec<_> = c.ops.iter().collect();
    ops.sort_by(|x, y| y.1.cmp(x.1));
    println!(
        "ops: {}",
        ops.iter()
            .take(20)
            .map(|(o, n)| format!("{} {:.1}%", name(**o), pct(**n)))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut pairs: Vec<_> = c.pairs.iter().collect();
    pairs.sort_by(|x, y| y.1.cmp(x.1));
    println!("\npairs:");
    for ((a, b), n) in pairs.iter().take(30) {
        println!("  {:>5.2}%  {} {}", pct(**n), name(*a), name(*b));
    }
    let mut triples: Vec<_> = c.triples.iter().collect();
    triples.sort_by(|x, y| y.1.cmp(x.1));
    println!("\ntriples:");
    for ((a, b, d), n) in triples.iter().take(20) {
        println!(
            "  {:>5.2}%  {} {} {}",
            pct(**n),
            name(*a),
            name(*b),
            name(*d)
        );
    }
}

fn bench_contracts() -> Counts {
    let bin = |n: &str| {
        let path = format!(
            "{}/../../crates/evm/benches/contracts/{n}.bin",
            env!("CARGO_MANIFEST_DIR")
        );
        alloy_primitives::hex::decode(std::fs::read_to_string(path).unwrap().trim()).unwrap()
    };
    let mut evm = ctx().build_mainnet_with_inspector(Counts::default());
    evm.ctx.journaled_state.database.insert_account_info(
        SENDER,
        AccountInfo {
            nonce: 1,
            ..AccountInfo::default()
        },
    );
    let [token, _vault, looper, arith, hash_mem] = [1, 2, 3, 4, 5].map(|n| SENDER.create(n));
    let mut vault_init = bin("Vault");
    vault_init.extend_from_slice(&word(U256::from_be_slice(token.as_slice())));
    for init in [
        bin("Token"),
        vault_init,
        bin("Loop"),
        bin("Arith"),
        bin("HashMem"),
    ] {
        evm.inspect_tx_commit(tx(TxKind::Create, &init)).unwrap();
    }
    let sender = word(U256::from_be_slice(SENDER.as_slice()));
    evm.inspect_tx_commit(tx(
        TxKind::Call(token),
        &call("mint(address,uint256)", &[sender, word(U256::MAX >> 8)]),
    ))
    .unwrap();
    evm.inspector = Counts::default();
    let txs = [
        (
            token,
            call(
                "transfer(address,uint256)",
                &[word(U256::from(0x11)), word(U256::from(1))],
            ),
        ),
        (looper, call("sumToN(uint256)", &[word(U256::from(100))])),
        (arith, call("arith(uint256)", &[word(U256::from(1000))])),
        (hash_mem, call("hashMem(uint256)", &[word(U256::from(100))])),
    ];
    for (to, data) in &txs {
        let r = evm.inspect_tx_commit(tx(TxKind::Call(*to), data)).unwrap();
        assert!(r.is_success(), "{r:?}");
    }
    std::mem::take(&mut evm.inspector)
}

fn solsmith(corpus: &Path) -> Counts {
    let mut counts = Counts::default();
    let mut dirs: Vec<_> = std::fs::read_dir(corpus)
        .unwrap()
        .flatten()
        .filter(|e| e.path().is_dir())
        .collect();
    dirs.sort_by_key(std::fs::DirEntry::path);
    for dir in dirs {
        for mode in ["plain", "optimize", "via-ir"] {
            let Ok(hex) = std::fs::read_to_string(dir.path().join(format!("{mode}.hex"))) else {
                continue;
            };
            let code = Bytecode::new_raw(alloy_primitives::hex::decode(hex.trim()).unwrap().into());
            let mut evm = ctx().build_mainnet_with_inspector(std::mem::take(&mut counts));
            evm.ctx
                .journaled_state
                .database
                .insert_account_info(TARGET, AccountInfo::default().with_code(code));
            for seed in 0..4u64 {
                let data: Vec<u8> = (0..40).map(|i| (seed * 31 + i) as u8).collect();
                let mut run = selector("run(uint256,uint256,bytes)");
                run.extend(word(U256::from(seed * 7 + 1)));
                run.extend(word(U256::from(seed + 3)));
                run.extend(word(U256::from(0x60)));
                run.extend(word(U256::from(data.len())));
                run.extend(&data);
                run.resize(run.len() + (32 - data.len() % 32) % 32, 0);
                for input in [
                    call("setup(uint256)", &[word(U256::from(seed))]),
                    run,
                    call("observe(uint256)", &[word(U256::from(seed))]),
                ] {
                    let _ = evm
                        .inspect_tx_commit(tx(TxKind::Call(TARGET), &input))
                        .unwrap();
                }
            }
            counts = std::mem::take(&mut evm.inspector);
        }
    }
    counts
}

fn main() {
    report("benchmark contracts", &bench_contracts());
    if let Some(corpus) = std::env::args().nth(1) {
        report("SolSmith corpus", &solsmith(Path::new(&corpus)));
    }
}
