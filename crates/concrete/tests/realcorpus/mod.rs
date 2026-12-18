//! The real-contract corpus, which isn't in the repository: parsing a scenario, and
//! deploying and setting it up in evm2. Shared by `tests/realworld.rs`, `tests/cfg_contexts.rs`,
//! `benches/real_exec.rs` and `examples/bench_case`, each of which also declares `evm2state`.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use alloy_primitives::{Address, TxKind, U256, hex};
use ouroboros_concrete::{Account, Block, Code, World};
use ouroboros_evm::Hardfork;

use super::evm2state::{State, evm, transact};

pub(crate) struct Call {
    pub(crate) from: Address,
    pub(crate) to: Address,
    pub(crate) value: U256,
    pub(crate) data: Vec<u8>,
}

#[derive(Default)]
pub(crate) struct Scenario {
    pub(crate) actors: Vec<Address>,
    pub(crate) deploys: Vec<(Address, Vec<u8>)>,
    pub(crate) setup: Vec<Call>,
    pub(crate) sequences: Vec<Vec<Call>>,
}

pub(crate) fn parse(path: &Path) -> Scenario {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut s = Scenario::default();
    let call = |f: &[&str]| Call {
        from: f[1].parse().unwrap(),
        to: f[2].parse().unwrap(),
        value: U256::from_str_radix(f[3], 16).unwrap(),
        data: hex::decode(f[4]).unwrap(),
    };
    for line in text.lines() {
        let f: Vec<&str> = line.split(' ').collect();
        match f[0] {
            "actor" => s.actors.push(f[1].parse().unwrap()),
            "deploy" => s
                .deploys
                .push((f[1].parse().unwrap(), hex::decode(f[2]).unwrap())),
            "setup" => s.setup.push(call(&f)),
            "seq" => s.sequences.push(Vec::new()),
            "tx" => s.sequences.last_mut().unwrap().push(call(&f)),
            other => panic!("{}: unknown line {other}", path.display()),
        }
    }
    s
}

pub(crate) fn block() -> Block {
    Block {
        timestamp: U256::from(1u8),
        gas_limit: U256::from(u64::MAX),
        chain_id: U256::from(1u8),
        blob_basefee: U256::from(1u8),
        ..Block::default()
    }
}

/// The gas each compared transaction gets: Osaka's cap (EIP-7825).
pub(crate) const TX_GAS: u64 = 1 << 24;

/// The gas each setup transaction gets, past the cap the comparison lifts.
pub(crate) const SETUP_GAS: u64 = 1_000_000_000;

/// The state after deployment and setup, which every sequence starts from, and the contracts
/// in it.
pub(crate) fn deployed(s: &Scenario, context: &str) -> (State, BTreeSet<Address>) {
    let mut state = State::new();
    for &actor in &s.actors {
        state.entry(actor).or_default().0 = U256::from(10u8).pow(U256::from(30u8));
    }
    let mut evm = evm(&state);
    let mut contracts = BTreeSet::new();
    let mut quiet = evm2::NoopInspector::default();
    for (index, (from, init)) in s.deploys.iter().enumerate() {
        let call = Call {
            from: *from,
            to: Address::ZERO,
            value: U256::ZERO,
            data: init.clone(),
        };
        let result = transact(
            &mut evm,
            &mut state,
            call.from,
            TxKind::Create,
            call.value,
            &call.data,
            SETUP_GAS,
            &mut quiet,
        );
        let Some(address) = result.created_address.filter(|_| result.is_success()) else {
            panic!("deploy {index} failed: {result:?}, {context}");
        };
        contracts.insert(address);
    }
    for (index, call) in s.setup.iter().enumerate() {
        let result = transact(
            &mut evm,
            &mut state,
            call.from,
            TxKind::Call(call.to),
            call.value,
            &call.data,
            SETUP_GAS,
            &mut quiet,
        );
        assert!(
            result.is_success(),
            "setup {index} failed: {result:?}, {context}"
        );
    }
    // Contracts the setup created (a Uniswap pair) count too.
    contracts.extend(
        state
            .iter()
            .filter(|(_, (_, _, code, _))| !code.is_empty())
            .map(|(&address, _)| address),
    );
    (state, contracts)
}

pub(crate) fn world_of(state: &State) -> World {
    let mut world = World::default();
    for (&address, (balance, nonce, code, storage)) in state {
        let mut ours = Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka)));
        ours.nonce = *nonce;
        ours.balance = *balance;
        ours.storage = storage.iter().map(|(&k, &v)| (k, v)).collect();
        world.accounts.insert(address, ours);
    }
    world
}

pub(crate) fn scenarios(corpus: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(corpus)
        .unwrap_or_else(|e| panic!("{}: {e}", corpus.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("txs.txt").is_file())
        .collect();
    dirs.sort();
    dirs
}
