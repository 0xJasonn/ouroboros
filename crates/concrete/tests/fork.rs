//! The concrete interpreter over a fork: accounts and slots it doesn't hold come from the fork,
//! and a run reads, writes and pays gas exactly as it would with the same state held locally.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::rc::Rc;
use std::sync::Arc;

use alloy_primitives::{Address, B256, Bytes, U256, address, hex};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Outcome, Storage, To, Tx, TxLists, World,
};
use ouroboros_fork::{BlockEnv, FetchError, Fork, Remote};

const SENDER: Address = address!("0x00000000000000000000000000000000000000aa");
/// A contract only the fork has.
const VAULT: Address = address!("0x00000000000000000000000000000000000000bb");
/// An account only the fork has, with wei and no code.
const WHALE: Address = address!("0x00000000000000000000000000000000000000cc");
/// A local contract that returns `WHALE`'s balance.
const PROBE: Address = address!("0x00000000000000000000000000000000000000dd");

/// 32 bytes of calldata: returns slot `calldata[0..32]`. 64 bytes: stores `calldata[32..64]`
/// there.
const VAULT_CODE: &[u8] = &hex!("366040146013576000355460005260206000f35b6020356000355500");
/// `return balance(WHALE)`.
const PROBE_CODE: &[u8] = &hex!("7300000000000000000000000000000000000000cc3160005260206000f3");

fn vault_slots() -> [(U256, U256); 2] {
    [
        (U256::from(0), U256::from(7)),
        (U256::from(1), U256::from(9)),
    ]
}

fn remote_vault() -> Remote {
    Remote {
        code: Bytes::from_static(VAULT_CODE),
        balance: U256::from(5),
        nonce: 1,
    }
}

fn remote_whale() -> Remote {
    Remote {
        balance: U256::from(123_456),
        nonce: 4,
        ..Remote::default()
    }
}

fn block_env() -> BlockEnv {
    BlockEnv {
        chain_id: 1,
        number: 100,
        timestamp: U256::from(1000),
        coinbase: Address::ZERO,
        prevrandao: B256::ZERO,
        gas_limit: U256::from(30_000_000u32),
        base_fee: U256::ZERO,
    }
}

/// A fork holding the vault (its slots 0 and 1, and slot 2 as zero) and the whale.
fn fork() -> Arc<Fork> {
    let mut slots: Vec<((Address, U256), U256)> = vault_slots()
        .into_iter()
        .map(|(key, value)| ((VAULT, key), value))
        .collect();
    slots.push(((VAULT, U256::from(2)), U256::ZERO));
    Arc::new(Fork::offline(
        block_env(),
        // The block's coinbase, which every transaction warms.
        [
            (VAULT, remote_vault()),
            (WHALE, remote_whale()),
            (Address::ZERO, Remote::default()),
        ],
        slots,
    ))
}

fn local_accounts(config: &Config) -> World {
    let mut world = World::default();
    let mut sender = Account::with_code(Rc::new(Code::new(&[], config.hardfork)));
    sender.balance = U256::from(10u8).pow(U256::from(18u8));
    world.accounts.insert(SENDER, sender);
    world.accounts.insert(
        PROBE,
        Account::with_code(Rc::new(Code::new(PROBE_CODE, config.hardfork))),
    );
    world
}

/// The sender and probe held locally, everything else on the fork.
fn forked(config: &Config) -> World {
    let mut world = local_accounts(config);
    world.set_fork(fork(), config.hardfork);
    world
}

/// The same state, all of it held locally.
fn local(config: &Config) -> World {
    let mut world = local_accounts(config);
    let code = |bytes: &[u8]| Rc::new(Code::new(bytes, config.hardfork));
    let vault = remote_vault();
    world.accounts.insert(
        VAULT,
        Account {
            code: code(&vault.code),
            storage: vault_slots().into_iter().collect(),
            balance: vault.balance,
            nonce: vault.nonce,
        },
    );
    let whale = remote_whale();
    world.accounts.insert(
        WHALE,
        Account {
            code: code(&[]),
            storage: Storage::default(),
            balance: whale.balance,
            nonce: whale.nonce,
        },
    );
    world
}

fn interp(world: World) -> Interp<'static, ()> {
    let block = Block {
        gas_limit: U256::from(30_000_000u32),
        ..Block::default()
    };
    Interp::new(world, block, Config::default(), ())
}

fn tx(to: Address, words: &[u64]) -> Tx {
    let input = words
        .iter()
        .flat_map(|w| U256::from(*w).to_be_bytes::<32>())
        .collect();
    Tx {
        caller: SENDER,
        origin: SENDER,
        to: To::Call(to),
        value: U256::ZERO,
        input,
        gas_price: U256::ZERO,
        gas_limit: 1_000_000,
        lists: TxLists::default(),
    }
}

fn load(key: u64) -> Tx {
    tx(VAULT, &[key])
}

fn store(key: u64, value: u64) -> Tx {
    tx(VAULT, &[key, value])
}

fn returned(outcome: &Outcome) -> U256 {
    let Outcome::Halted(Halt::Return(data)) = outcome else {
        panic!("{outcome:?}");
    };
    U256::from_be_slice(data)
}

/// Each transaction in turn, on the forked world and on the local one: the same outcome, the
/// same gas, and the same values read back afterwards.
fn same_as_local(txs: &[Tx]) {
    let config = Config::default();
    let (mut forked, mut local) = (interp(forked(&config)), interp(local(&config)));
    for (i, tx) in txs.iter().enumerate() {
        let (a, b) = (forked.transact(tx), local.transact(tx));
        assert_eq!(a, b, "transaction {i}");
        assert_eq!(forked.gas_used, local.gas_used, "gas of transaction {i}");
    }
    for key in 0..3 {
        assert_eq!(
            forked.transact(&load(key)),
            local.transact(&load(key)),
            "slot {key} after"
        );
    }
}

#[test]
fn slots_the_world_does_not_hold_come_from_the_fork() {
    let mut run = interp(forked(&Config::default()));
    assert_eq!(returned(&run.transact(&load(0))), U256::from(7));
    assert_eq!(returned(&run.transact(&load(1))), U256::from(9));
    assert_eq!(returned(&run.transact(&load(2))), U256::ZERO);
    let vault = &run.world.accounts[&VAULT];
    assert!(vault.storage.is_remote());
    assert_eq!((vault.balance, vault.nonce), (U256::from(5), 1));
}

#[test]
fn an_account_only_the_fork_has_is_read_from_it() {
    let mut run = interp(forked(&Config::default()));
    assert_eq!(
        returned(&run.transact(&tx(PROBE, &[]))),
        U256::from(123_456)
    );
    assert_eq!(run.world.accounts[&WHALE].nonce, 4);
}

#[test]
fn a_slot_written_to_zero_stays_zero_rather_than_the_fork_value() {
    let mut run = interp(forked(&Config::default()));
    assert!(matches!(
        run.transact(&store(0, 0)),
        Outcome::Halted(Halt::Stop)
    ));
    assert_eq!(
        run.world.accounts[&VAULT].storage.get(&U256::ZERO),
        Some(&U256::ZERO)
    );
    assert_eq!(returned(&run.transact(&load(0))), U256::ZERO);
}

#[test]
fn reads_writes_and_gas_match_the_same_state_held_locally() {
    same_as_local(&[
        load(0),
        store(0, 8),
        store(1, 0),
        store(2, 3),
        load(1),
        store(0, 7),
        store(2, 0),
    ]);
    same_as_local(&[store(1, 9), store(0, 0), store(0, 7), tx(PROBE, &[])]);
}

#[test]
fn a_delta_carries_a_fetched_account_and_undoes_it() {
    let config = Config::default();
    let before = forked(&config);
    let mut run = interp(before.clone());
    run.transact(&store(1, 4));
    let delta = run.world.delta();
    let after = run.world.clone();
    let mut applied = before;
    applied.apply(&delta);
    assert_eq!(
        applied.accounts[&VAULT].storage.get(&U256::from(1)),
        Some(&U256::from(4))
    );
    assert_eq!(applied.accounts.len(), after.accounts.len());
    let mut undone = after;
    undone.unapply(&delta);
    assert!(!undone.accounts.contains_key(&VAULT));
    // The vault is fetched again, at its fork state.
    let mut again = interp(undone);
    assert_eq!(returned(&again.transact(&load(1))), U256::from(9));
}

#[test]
fn a_failed_fetch_ends_the_transaction_and_changes_nothing() {
    let config = Config::default();
    let mut run = interp(forked(&config));
    let nonce = run.world.accounts[&SENDER].nonce;
    // Slot 3 is not on the offline fork: its fetch fails.
    assert!(matches!(
        run.transact(&store(3, 1)),
        Outcome::Fork(FetchError::Transport(_))
    ));
    assert_eq!(run.world.accounts[&SENDER].nonce, nonce);
    assert!(!run.world.accounts.contains_key(&VAULT));
    // The next transaction runs normally.
    assert_eq!(returned(&run.transact(&load(0))), U256::from(7));
}
