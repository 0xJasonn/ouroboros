//! Runs one benchmark case on evm2 by name and exits: `evm2/<workload>` runs the same calls as
//! the concrete interpreter's `concrete/<workload>` (`crates/concrete/examples/bench_case`, whose
//! `plan.rs` this includes), so `scripts/bench.py compare` can set the two side by side. Each
//! batch runs on its own evm2, deployed before measuring starts; only the batches are counted.
//! evm2 runs at Osaka, the concrete interpreter's default fork, and charges gas as it does.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::print_stdout,
    reason = "a benchmark: bad input should stop it loudly, and it reports to the terminal"
)]

#[path = "../../../crates/concrete/examples/bench_case/plan.rs"]
mod plan;

use std::path::Path;

use alloy_primitives::{Bytes, TxKind, U256};
use ouroboros_evm::forge_env::SENDER;
use plan::{Counters, Plan, SENDER_NONCE, WORKLOADS};

#[cfg(unix)]
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

const SPEC: evm2::SpecId = evm2::SpecId::OSAKA;
const GAS: u64 = 1 << 24;

/// evm2 with the sender's next nonce, which evm2 checks.
struct Evm2 {
    evm: evm2::Evm<'static, evm2::BaseEvmTypes>,
    nonce: u64,
}

impl Evm2 {
    /// evm2 after the plan's creates and setup.
    fn deployed(plan: &Plan) -> Self {
        let mut db = evm2::evm::InMemoryDB::default();
        let sender = evm2::evm::AccountInfo {
            nonce: SENDER_NONCE,
            ..Default::default()
        };
        db.insert_account_info(&SENDER, sender);
        let block = evm2::env::BlockEnvExt {
            gas_limit: U256::from(u64::MAX),
            basefee: U256::ZERO,
            ..evm2::env::BlockEnvExt::default()
        };
        let evm = evm2::Evm::new(
            SPEC,
            block,
            evm2::ethereum::ethereum_tx_registry(SPEC),
            db,
            evm2::Precompiles::base(SPEC),
        );
        let mut deployed = Self {
            evm,
            nonce: SENDER_NONCE,
        };
        for init in &plan.creates {
            let tx = deployed.tx(TxKind::Create, init);
            deployed.run(&tx);
        }
        for (to, data) in &plan.setup {
            let tx = deployed.tx(TxKind::Call(*to), data);
            deployed.run(&tx);
        }
        for address in plan.contracts {
            let code = deployed.evm.state_mut().code_untracked(&address).unwrap();
            assert!(!code.is_empty(), "{address} wasn't deployed");
        }
        deployed
    }

    fn tx(&mut self, to: TxKind, input: &[u8]) -> evm2::ethereum::RecoveredTxEnvelope {
        let tx = alloy_consensus::TxLegacy {
            chain_id: None,
            nonce: self.nonce,
            gas_price: 0,
            gas_limit: GAS,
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

    /// Runs `tx`, which must succeed.
    fn run(&mut self, tx: &evm2::ethereum::RecoveredTxEnvelope) {
        let result = self.evm.transact(tx).map(evm2::ExecutedTx::commit).unwrap();
        assert!(result.is_success(), "evm2: {:?}", result.stop);
    }
}

fn main() {
    let case = std::env::args()
        .nth(1)
        .expect("usage: bench_case_evm2 <case> | --list");
    if case == "--list" {
        for (name, _) in WORKLOADS {
            println!("evm2/{name}");
        }
        return;
    }
    let Some(workload) = case.strip_prefix("evm2/") else {
        panic!("unknown case {case}");
    };
    let plan = Plan::new(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../crates/evm/benches/contracts"),
    );
    let (batch, repeats) = plan.workload(workload);
    // Each evm2 signs its own transactions, since each tracks its own nonce.
    let mut runs: Vec<(Evm2, Vec<evm2::ethereum::RecoveredTxEnvelope>)> = (0..repeats)
        .map(|_| {
            let mut evm = Evm2::deployed(&plan);
            let txs = batch
                .iter()
                .map(|(to, data)| evm.tx(TxKind::Call(*to), data))
                .collect();
            (evm, txs)
        })
        .collect();
    let mut counters = Counters::from_env();
    counters.send("enable");
    for (evm, txs) in &mut runs {
        for tx in txs.iter() {
            evm.run(tx);
        }
    }
    counters.send("disable");
    std::hint::black_box(&runs);
}
