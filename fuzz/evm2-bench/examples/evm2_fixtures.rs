//! The concrete interpreter against evm2 on evm2's own benchmark transactions: the state-test
//! fixtures that evm2's `crates/cli/src/evm_bench.rs` lists, read with evm2's `evm2-eest`.
//!
//! Each case's transaction runs once on each interpreter first. Ours must agree with evm2 on
//! success, output and gas used, and with the fixture on the post-state; a case that doesn't
//! is reported and not timed. Then each transaction is timed with needlefish's loop
//! (`etc/bench/evm2-harness.patch` in refcell/needlefish), so the numbers compare with its
//! tables: one interpreter reused for the whole case, each iteration resetting it to the
//! pre-state untimed (ours: the world and the recorder, as the fuzzer does; evm2:
//! `set_database`) and timing one transaction, with the code already analysed on both sides.
//! A case warms up for `--target-ms`, then reports its mean over the next `--target-ms`; the
//! table gives each mean's median over `--processes` fresh processes. Timed: ours plain, ours
//! recording what the fuzzer records (`Trace`), and evm2.
//!
//! `cargo run --release --example evm2_fixtures -- <fixture dir> [--filter name]
//! [--target-ms 20] [--processes 10]`
//!
//! Both sides hash with alloy's process-wide Keccak cache (`keccak-cache-global`, which the
//! workspace turns on for every crate), so compare with the memo columns of needlefish's tables.
//!
//! The concrete interpreter has no Istanbul, so the suites evm2 runs at Istanbul run at
//! Berlin on both sides, and their post-state, which is Istanbul's, isn't checked.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::print_stdout,
    clippy::indexing_slicing,
    reason = "a benchmark: bad input should stop it loudly, and it reports to the terminal"
)]

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::rc::Rc;
use std::time::{Duration, Instant};

use alloy_consensus::TxLegacy;
use alloy_consensus::transaction::Recovered;
use alloy_primitives::{Address, TxKind, U256};
use evm2::SpecId;
use evm2_eest::{StateTestPost, StateTestSuite, StateTestUnit};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Outcome, Recorder, To, Trace, Tx, TxLists, World,
};
use ouroboros_evm::Hardfork;

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

/// evm2's catalog at e681662b6d: name, fixture, spec, and whether every case in the file
/// runs (a precompile suite) or only the named one.
const BENCHES: &[(&str, &str, SpecId, bool)] = &[
    (
        "fibonacci-calldata",
        "fibonacci-calldata.json",
        SpecId::OSAKA,
        false,
    ),
    ("factorial", "factorial.json", SpecId::OSAKA, false),
    ("counter", "counter.json", SpecId::OSAKA, false),
    ("snailtracer", "snailtracer.json", SpecId::CANCUN, false),
    ("weth", "weth.json", SpecId::OSAKA, false),
    ("hash_10k", "hash_10k.json", SpecId::OSAKA, false),
    (
        "erc20_transfer",
        "erc20_transfer.json",
        SpecId::OSAKA,
        false,
    ),
    ("push0_proxy", "push0_proxy.json", SpecId::OSAKA, false),
    ("usdc_proxy", "usdc_proxy.json", SpecId::OSAKA, false),
    ("fiat_token", "fiat_token.json", SpecId::OSAKA, false),
    (
        "uniswap_v2_pair",
        "uniswap_v2_pair.json",
        SpecId::OSAKA,
        false,
    ),
    ("univ2_router", "univ2_router.json", SpecId::OSAKA, false),
    ("seaport", "seaport.json", SpecId::OSAKA, false),
    ("airdrop", "airdrop.json", SpecId::OSAKA, false),
    ("bswap64", "bswap64.json", SpecId::OSAKA, false),
    ("bswap64_opt", "bswap64_opt.json", SpecId::OSAKA, false),
    ("eip4788", "eip4788.json", SpecId::OSAKA, false),
    ("eip2935", "eip2935.json", SpecId::OSAKA, false),
    ("burntpix", "burntpix.json", SpecId::CANCUN, false),
    (
        "curve_stableswap",
        "curve-stableswap-2pool.json",
        SpecId::CANCUN,
        false,
    ),
    ("onchain_lm_v2", "onchain-lm-v2.json", SpecId::CANCUN, false),
    ("usdt", "usdt.json", SpecId::OSAKA, false),
    (
        "universal_router",
        "universal_router.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "aggregation_router_v6",
        "aggregation_router_v6.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "entry_point_v0_7",
        "entry_point_v0_7.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "uniswap_v3_pool",
        "uniswap_v3_pool.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "uniswap_v4_pool_manager",
        "uniswap_v4_pool_manager.json",
        SpecId::OSAKA,
        false,
    ),
    ("curve_3pool", "curve_3pool.json", SpecId::OSAKA, false),
    (
        "curve_tricrypto2",
        "curve_tricrypto2.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "balancer_vault",
        "balancer_vault.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "succinct_staking",
        "succinct_staking.json",
        SpecId::OSAKA,
        false,
    ),
    (
        "precompile-blake2",
        "precompile-blake2.json",
        SpecId::ISTANBUL,
        true,
    ),
    (
        "precompile-bn254",
        "precompile-bn254.json",
        SpecId::ISTANBUL,
        true,
    ),
    (
        "precompile-bls12-381",
        "precompile-bls12-381.json",
        SpecId::PRAGUE,
        true,
    ),
    (
        "precompile-ecrecover",
        "precompile-ecrecover.json",
        SpecId::ISTANBUL,
        true,
    ),
    (
        "precompile-identity",
        "precompile-identity.json",
        SpecId::OSAKA,
        true,
    ),
    (
        "precompile-kzg-point-evaluation",
        "precompile-kzg-point-evaluation.json",
        SpecId::CANCUN,
        true,
    ),
    (
        "precompile-modexp",
        "precompile-modexp.json",
        SpecId::BERLIN,
        true,
    ),
    (
        "precompile-p256verify",
        "precompile-p256verify.json",
        SpecId::OSAKA,
        true,
    ),
    (
        "precompile-ripemd160",
        "precompile-ripemd160.json",
        SpecId::OSAKA,
        true,
    ),
    (
        "precompile-sha256",
        "precompile-sha256.json",
        SpecId::OSAKA,
        true,
    ),
];

/// The fork both sides run `spec` at, and whether it is the fixture's own.
fn fork(spec: SpecId) -> (Hardfork, SpecId, bool) {
    if spec == SpecId::OSAKA {
        (Hardfork::Osaka, spec, true)
    } else if spec == SpecId::PRAGUE {
        (Hardfork::Prague, spec, true)
    } else if spec == SpecId::CANCUN {
        (Hardfork::Cancun, spec, true)
    } else if spec == SpecId::BERLIN {
        (Hardfork::Berlin, spec, true)
    } else if spec == SpecId::ISTANBUL {
        (Hardfork::Berlin, SpecId::BERLIN, false)
    } else {
        panic!("no fork for {spec:?}")
    }
}

/// An account of the pre-state as evm2 takes it: address, info and storage.
type Pre = (Address, evm2::evm::AccountInfo, Vec<(U256, U256)>);

/// One transaction of a fixture, ready for both interpreters.
struct Case {
    name: String,
    world: World,
    block: Block,
    config: Config,
    tx: Tx,
    evm2_spec: SpecId,
    evm2_block: evm2::env::BlockEnv,
    evm2_tx: evm2::ethereum::RecoveredTxEnvelope,
    unit_pre: Vec<Pre>,
    /// The expected post-state, if the fixture's fork is the one run.
    post: Option<Vec<(Address, evm2_eest::StateTestAccountInfo)>>,
}

impl Case {
    fn new(name: String, unit: &StateTestUnit, post: &StateTestPost, spec: SpecId) -> Self {
        let (hardfork, evm2_spec, own) = fork(spec);
        let env = &unit.env;
        let raw = &unit.transaction;
        let at = post.indexes;
        let input = raw.data.get(at.data).cloned().expect("data index");
        let gas_limit = u64::try_from(*raw.gas_limit.get(at.gas).expect("gas index")).unwrap();
        let value = *raw.value.get(at.value).expect("value index");
        let gas_price = raw.gas_price.unwrap_or_default();
        let sender = raw.sender.expect("a sender");
        let prevrandao = env
            .current_random
            .map_or(U256::ZERO, |r| U256::from_be_bytes(r.0));

        let mut world = World::default();
        let mut unit_pre = Vec::new();
        for (&address, account) in &unit.pre {
            let mut ours = Account::with_code(Rc::new(Code::new(&account.code, hardfork)));
            ours.balance = account.balance;
            ours.nonce = account.nonce;
            ours.storage = account
                .storage
                .iter()
                .filter(|(_, v)| !v.is_zero())
                .map(|(&k, &v)| (k, v))
                .collect();
            world.accounts.insert(address, ours);
            let bytecode = evm2::bytecode::Bytecode::from_stored(account.code.clone());
            // Analysed before timing, as evm2's bench does.
            let _ = bytecode.legacy_jump_table();
            let mut info = evm2::evm::AccountInfo::default().with_code(bytecode);
            info.balance = account.balance;
            info.nonce = account.nonce;
            let storage = account.storage.iter().map(|(&k, &v)| (k, v)).collect();
            unit_pre.push((address, info, storage));
        }
        let block = Block {
            coinbase: env.current_coinbase,
            timestamp: env.current_timestamp,
            number: env.current_number,
            prevrandao,
            gas_limit: env.current_gas_limit,
            chain_id: env.current_chain_id.unwrap_or_else(|| U256::from(1)),
            basefee: env.current_base_fee.unwrap_or_default(),
            blob_basefee: U256::from(1),
        };
        let config = Config {
            hardfork,
            jump_limit: u64::MAX,
            ..Config::default()
        };
        let tx = Tx {
            caller: sender,
            origin: sender,
            to: raw.to.map_or(To::Create, To::Call),
            value,
            input: input.to_vec(),
            gas_price,
            gas_limit,
            lists: TxLists::default(),
        };
        let evm2_block = evm2::env::BlockEnvExt {
            number: env.current_number,
            beneficiary: env.current_coinbase,
            timestamp: env.current_timestamp,
            gas_limit: env.current_gas_limit,
            basefee: env.current_base_fee.unwrap_or_default(),
            difficulty: env.current_difficulty,
            prevrandao,
            slot_num: env.slot_number.unwrap_or_default(),
            ..evm2::env::BlockEnvExt::default()
        };
        let legacy = TxLegacy {
            chain_id: None,
            nonce: u64::try_from(raw.nonce).unwrap(),
            gas_price: u128::try_from(gas_price).unwrap(),
            gas_limit,
            to: raw.to.map_or(TxKind::Create, TxKind::Call),
            value,
            input,
        };
        let evm2_tx = Recovered::new_unchecked(evm2::ethereum::TxEnvelope::Legacy(legacy), sender);
        let expected = if post.post_state.is_empty() {
            &post.state
        } else {
            &post.post_state
        };
        let post = own.then(|| expected.iter().map(|(&a, i)| (a, i.clone())).collect());
        Self {
            name,
            world,
            block,
            config,
            tx,
            evm2_spec,
            evm2_block,
            evm2_tx,
            unit_pre,
            post,
        }
    }

    fn ours<R: Recorder>(&self, rec: R) -> Interp<'static, R> {
        Interp::new(self.world.clone(), self.block.clone(), self.config, rec)
    }

    fn db(&self) -> evm2::evm::InMemoryDB {
        let mut db = evm2::evm::InMemoryDB::default();
        for (address, info, storage) in &self.unit_pre {
            db.insert_account_info(address, info.clone());
            for (key, value) in storage {
                db.insert_account_storage(address, key, value);
            }
        }
        db
    }

    fn evm2(&self) -> evm2::Evm<'static, evm2::BaseEvmTypes> {
        evm2::Evm::new(
            self.evm2_spec,
            self.evm2_block,
            evm2::ethereum::ethereum_tx_registry(self.evm2_spec),
            self.db(),
            evm2::Precompiles::base(self.evm2_spec),
        )
    }

    /// What disagrees between ours, evm2 and the fixture, if anything.
    fn check(&self) -> Option<String> {
        let mut ours = self.ours(());
        let outcome = ours.transact(&self.tx);
        let (ok, output) = match &outcome {
            Outcome::Halted(Halt::Return(data)) => (true, data.clone()),
            Outcome::Halted(Halt::Stop) => (true, Vec::new()),
            Outcome::Halted(Halt::Revert(data)) => (false, data.clone()),
            Outcome::Halted(_) => (false, Vec::new()),
            other @ (Outcome::Unsupported { .. }
            | Outcome::JumpLimit
            | Outcome::Rejected(_)
            | Outcome::AssertionFailed
            | Outcome::AssumedAway
            | Outcome::Diverged(_)
            | Outcome::Fork(_)) => return Some(format!("ours: {other:?}")),
        };
        let mut evm = self.evm2();
        let theirs = match evm.transact(&self.evm2_tx) {
            Ok(executed) => executed.commit(),
            Err(error) => return Some(format!("evm2 rejected it: {error:?}")),
        };
        if ok != theirs.status {
            return Some(format!(
                "success: ours {ok} ({outcome:?}), evm2 {} ({:?})",
                theirs.status, theirs.stop
            ));
        }
        let creates = matches!(self.tx.to, To::Create);
        if !creates && output != theirs.output.as_ref() {
            return Some(format!(
                "output: ours {} bytes, evm2 {} bytes",
                output.len(),
                theirs.output.len()
            ));
        }
        if ours.gas_used != theirs.tx_gas_used() {
            return Some(format!(
                "gas used: ours {}, evm2 {}",
                ours.gas_used,
                theirs.tx_gas_used()
            ));
        }
        for (address, want) in self.post.iter().flatten() {
            let Some(got) = ours.world.accounts.get(address) else {
                return Some(format!("post: no account {address}"));
            };
            if got.balance != want.balance || got.nonce != want.nonce {
                return Some(format!(
                    "post {address}: balance {} nonce {}, fixture {} {}",
                    got.balance, got.nonce, want.balance, want.nonce
                ));
            }
            for (key, value) in &want.storage {
                let have = got.storage.get(key).copied().unwrap_or(U256::ZERO);
                if have != *value {
                    return Some(format!(
                        "post {address} slot {key}: {have}, fixture {value}"
                    ));
                }
            }
            let extra = got
                .storage
                .iter()
                .find(|(k, v)| !v.is_zero() && !want.storage.contains_key(k));
            if let Some((key, value)) = extra {
                return Some(format!("post {address} slot {key}: {value}, fixture none"));
            }
        }
        None
    }
}

/// Warms up for `target`, then runs `iteration` until its timed total reaches `target`, and
/// returns the mean of one iteration. `iteration` resets, runs one timed transaction, and returns
/// its time (needlefish's `measure`).
fn measure(target: Duration, mut iteration: impl FnMut() -> Duration) -> Duration {
    let warm_up = Instant::now();
    while warm_up.elapsed() < target {
        iteration();
    }
    let (mut timed, mut iterations) = (Duration::ZERO, 0_u32);
    while timed < target || iterations < 2 {
        timed += iteration();
        iterations += 1;
    }
    timed / iterations
}

fn time_ours<R: Recorder>(
    case: &Case,
    target: Duration,
    rec: R,
    clear: impl Fn(&mut R),
) -> Duration {
    let mut interp = case.ours(rec);
    measure(target, || {
        interp.world = case.world.clone();
        clear(&mut interp.rec);
        let start = Instant::now();
        let outcome = std::hint::black_box(interp.transact(&case.tx));
        let took = start.elapsed();
        drop(outcome);
        took
    })
}

fn time_evm2(case: &Case, target: Duration) -> Duration {
    let mut evm = case.evm2();
    let db = case.db();
    measure(target, || {
        evm.set_database(db.clone());
        let start = Instant::now();
        let result =
            std::hint::black_box(evm.transact(&case.evm2_tx).map(evm2::ExecutedTx::commit));
        let took = start.elapsed();
        drop(result);
        took
    })
}

fn cases(dir: &Path, name: &str, file: &str, spec: SpecId, suite: bool) -> Vec<Case> {
    let text = std::fs::read_to_string(dir.join(file)).unwrap();
    let tests: StateTestSuite = serde_json::from_str(&text).unwrap();
    let units: Vec<(&String, &StateTestUnit)> = if suite {
        tests.0.iter().collect()
    } else if let Some((key, unit)) = tests.0.get_key_value(name) {
        vec![(key, unit)]
    } else {
        assert_eq!(tests.0.len(), 1, "{file}: which case is {name}?");
        tests.0.iter().collect()
    };
    units
        .into_iter()
        .filter_map(|(key, unit)| {
            let post = unit
                .post
                .iter()
                .filter(|(fork, _)| fork.to_state_spec_id() == Some(spec))
                .flat_map(|(_, posts)| posts)
                .next()?;
            Some(Case::new(key.clone(), unit, post, spec))
        })
        .collect()
}

/// One process's line for a bench: its name, cases timed, cases in all, the three means in
/// microseconds, and what disagreed.
fn child(dir: &Path, filter: &str, target: Duration) {
    for &(name, file, spec, suite) in BENCHES {
        if !name.contains(filter) {
            continue;
        }
        let all = cases(dir, name, file, spec, suite);
        let mut problems = Vec::new();
        let (mut ours, mut traced, mut evm2) = (Duration::ZERO, Duration::ZERO, Duration::ZERO);
        let mut timed = 0;
        for case in &all {
            if let Some(problem) = case.check() {
                problems.push(format!("{}: {problem}", case.name));
                continue;
            }
            ours += time_ours(case, target, (), |()| {});
            traced += time_ours(case, target, Trace::default(), Trace::clear);
            evm2 += time_evm2(case, target);
            timed += 1;
        }
        println!(
            "{name}\t{timed}\t{}\t{}\t{}\t{}\t{}",
            all.len(),
            micros(ours),
            micros(traced),
            micros(evm2),
            problems.join("; ")
        );
    }
}

fn micros(d: Duration) -> f64 {
    d.as_secs_f64() * 1e6
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_unstable_by(f64::total_cmp);
    values[values.len() / 2]
}

fn main() {
    let mut args = std::env::args().skip(1);
    let dir = args.next().expect("the fixture directory");
    let (mut filter, mut target_ms, mut processes, mut is_child) = (String::new(), 20, 10, false);
    while let Some(flag) = args.next() {
        let mut value = || args.next().expect("a value after the flag");
        match flag.as_str() {
            "--filter" => filter = value(),
            "--target-ms" => target_ms = value().parse().unwrap(),
            "--processes" => processes = value().parse().unwrap(),
            "--child" => is_child = true,
            other => panic!("unknown argument {other}"),
        }
    }
    if is_child {
        child(Path::new(&dir), &filter, Duration::from_millis(target_ms));
        return;
    }
    let mut runs: BTreeMap<String, Bench> = BTreeMap::new();
    let mut order = Vec::new();
    for _ in 0..processes {
        let out = Command::new(std::env::current_exe().unwrap())
            .args([
                dir.as_str(),
                "--filter",
                &filter,
                "--target-ms",
                &target_ms.to_string(),
                "--child",
            ])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        for line in String::from_utf8(out.stdout).unwrap().lines() {
            let f: Vec<&str> = line.split('\t').collect();
            let entry = runs.entry(f[0].to_owned()).or_insert_with(|| {
                order.push(f[0].to_owned());
                Bench {
                    timed: f[1].to_owned(),
                    all: f[2].to_owned(),
                    problems: f[6].to_owned(),
                    means: Default::default(),
                }
            });
            for (column, value) in entry.means.iter_mut().zip(&f[3..6]) {
                column.push(value.parse().unwrap());
            }
        }
    }
    println!(
        "| Case | Cases | Ours (µs) | Ours + Trace (µs) | evm2 (µs) | Ours / evm2 | Trace cost | Check |"
    );
    println!("|---|---:|---:|---:|---:|---:|---:|---|");
    for name in &order {
        let Bench {
            timed,
            all,
            problems,
            means,
        } = &runs[name];
        let [ours, traced, evm2] = means.clone().map(median);
        let ratio = |a: f64, b: f64| {
            if b == 0.0 {
                "-".to_owned()
            } else {
                format!("{:+.0}%", (a / b - 1.0) * 100.0)
            }
        };
        let checked = if problems.is_empty() {
            "agree".to_owned()
        } else {
            format!("disagree: {problems}")
        };
        println!(
            "| {name} | {timed}/{all} | {ours:.3} | {traced:.3} | {evm2:.3} | {} | {} | {checked} |",
            ratio(ours, evm2),
            ratio(traced, ours),
        );
    }
}

/// A bench's lines from every process.
struct Bench {
    timed: String,
    all: String,
    problems: String,
    /// Ours, ours with `Trace`, and evm2: one mean per process.
    means: [Vec<f64>; 3],
}
