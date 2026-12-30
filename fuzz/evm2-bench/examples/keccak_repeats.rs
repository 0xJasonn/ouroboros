//! How often `KECCAK256` inputs repeat, to decide whether a hash cache pays.
//!
//!     cargo run --release --example keccak_repeats -- /path/to/solsmith-corpus
//!
//! Runs the workloads of `pairs`, but 16 ERC-20 transfers for its one: the benchmark contracts,
//! then every `SolSmith` program
//! (all three solc modes) through setup, run and observe, under revm, and collects each
//! `KECCAK256` input before the instruction runs. Repeats are counted within a transaction
//! and over the whole run (what a cache kept across transactions would see).

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::cast_precision_loss,
    clippy::cast_possible_truncation,
    clippy::print_stdout,
    reason = "a one-off measurement, reported to the terminal"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use alloy_primitives::{Address, Bytes, U256, address, keccak256};
use revm::bytecode::Bytecode;
use revm::context::{BlockEnv, CfgEnv, Context, Journal, TxEnv};
use revm::database::{CacheDB, EmptyDB};
use revm::interpreter::Interpreter;
use revm::interpreter::interpreter_types::Jumps as _;
use revm::primitives::TxKind;
use revm::state::AccountInfo;
use revm::{InspectCommitEvm, Inspector, MainBuilder, MainContext};

type Db = CacheDB<EmptyDB>;
type Ctx = Context<BlockEnv, TxEnv, CfgEnv, Db, Journal<Db>, ()>;

const SENDER: Address = address!("0x3000000000000000000000000000000000000003");
const TARGET: Address = address!("0x1000000000000000000000000000000000000001");

#[derive(Default)]
struct Counts {
    total: u64,
    /// Inputs seen in the current transaction.
    tx_seen: BTreeSet<Vec<u8>>,
    /// Hashes whose input already appeared in the same transaction.
    tx_repeats: u64,
    /// Inputs seen in the whole run.
    run_seen: BTreeSet<Vec<u8>>,
    run_repeats: u64,
    /// Hashes by input size.
    sizes: BTreeMap<usize, u64>,
    transactions: u64,
}

impl Counts {
    fn end_tx(&mut self) {
        self.tx_seen.clear();
        self.transactions += 1;
    }
}

impl Inspector<Ctx> for Counts {
    fn step(&mut self, interp: &mut Interpreter, _ctx: &mut Ctx) {
        if interp.bytecode.opcode() != 0x20 {
            return;
        }
        let (Ok(offset), Ok(size)) = (interp.stack.peek(0), interp.stack.peek(1)) else {
            return;
        };
        let (Ok(offset), Ok(size)) = (usize::try_from(offset), usize::try_from(size)) else {
            return;
        };
        // Memory past its current end reads as zero once KECCAK256 expands it.
        let mut input = vec![0u8; size];
        let len = interp.memory.len();
        if offset < len {
            let have = size.min(len - offset);
            input[..have].copy_from_slice(&interp.memory.slice_len(offset, have));
        }
        self.total += 1;
        *self.sizes.entry(size).or_default() += 1;
        if !self.tx_seen.insert(input.clone()) {
            self.tx_repeats += 1;
        }
        if !self.run_seen.insert(input) {
            self.run_repeats += 1;
        }
    }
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
    let pct = |n: u64| 100.0 * n as f64 / c.total.max(1) as f64;
    println!(
        "\n## {title}: {} hashes in {} transactions\n",
        c.total, c.transactions
    );
    println!(
        "repeated within the transaction: {} ({:.1}%)",
        c.tx_repeats,
        pct(c.tx_repeats)
    );
    println!(
        "repeated anywhere earlier in the run: {} ({:.1}%)",
        c.run_repeats,
        pct(c.run_repeats)
    );
    println!("distinct inputs: {}", c.run_seen.len());
    let cacheable: u64 = c
        .sizes
        .iter()
        .filter(|&(&s, _)| s > 0 && s <= 87)
        .map(|(_, n)| n)
        .sum();
    println!(
        "inputs alloy's cache takes (1..=87 bytes): {:.1}%",
        pct(cacheable)
    );
    let sizes: Vec<String> = c
        .sizes
        .iter()
        .map(|(s, n)| format!("{s} B {:.1}%", pct(*n)))
        .collect();
    println!("sizes: {}", sizes.join(", "));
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
    let mut txs = vec![
        (
            token,
            call(
                "transfer(address,uint256)",
                &[word(U256::from(0x11)), word(U256::from(1))]
            )
        );
        15
    ];
    txs.extend([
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
    ]);
    for (to, data) in &txs {
        let r = evm.inspect_tx_commit(tx(TxKind::Call(*to), data)).unwrap();
        assert!(r.is_success(), "{r:?}");
        evm.inspector.end_tx();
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
                    evm.inspector.end_tx();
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
