//! `Config::isolate` where forge's fixtures can't reach it: a block with a base fee, and the
//! gas of accounts a `STATICCALL` leaves warm. Gas and state under isolation are checked
//! against forge itself in the forge crate's `setup_equality.rs`, whose fixture runs with a
//! base fee of zero.

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::rc::Rc;

use alloy_primitives::{Address, U256, address, hex};
use ouroboros_concrete::{
    Account, Block, Code, Config, Halt, Interp, Outcome, PathValue, To, Tx, TxLists, World,
};
use ouroboros_evm::forge_env::CHEATCODES;

const SENDER: Address = address!("0x00000000000000000000000000000000000000aa");
const ROOT: Address = address!("0x00000000000000000000000000000000000000bb");
const CALLEE: Address = address!("0x00000000000000000000000000000000000000cc");
const KEPT: Address = address!("0x00000000000000000000000000000000000000dd");
const OTHER: Address = address!("0x00000000000000000000000000000000000000ee");

fn slot(interp: &Interp<'_, ()>, at: Address, key: u8) -> U256 {
    interp.world.accounts[&at]
        .storage
        .get(&U256::from(key))
        .copied()
        .unwrap_or_default()
}

#[test]
fn an_isolated_call_sees_no_base_fee_or_gas_price_and_its_caller_gets_them_back() {
    let config = Config {
        isolate: true,
        ..Config::default()
    };
    let code = |bytes: &[u8]| Rc::new(Code::new(bytes, config.hardfork));
    // CALL(GAS, CALLEE, 0, 0, 0, 0, 0), POP, then BASEFEE to slot 0 and GASPRICE to slot 1.
    let mut root = hex!("5f5f5f5f5f73").to_vec();
    root.extend_from_slice(CALLEE.as_slice());
    root.extend(hex!("5af150485f553a60015500"));
    // BASEFEE to slot 0 and GASPRICE to slot 1.
    let callee = hex!("485f553a60015500");
    let mut world = World::default();
    let mut sender = Account::with_code(code(&[]));
    sender.balance = U256::from(10u8).pow(U256::from(18u8));
    world.accounts.insert(SENDER, sender);
    world.accounts.insert(ROOT, Account::with_code(code(&root)));
    world
        .accounts
        .insert(CALLEE, Account::with_code(code(&callee)));
    let block = Block {
        basefee: U256::from(7u8),
        gas_limit: U256::from(30_000_000u32),
        ..Block::default()
    };
    let mut interp = Interp::new(world, block, config, ());
    let outcome = interp.transact(&Tx {
        caller: SENDER,
        origin: SENDER,
        to: To::Call(ROOT),
        value: U256::ZERO,
        input: Vec::new(),
        gas_price: U256::from(9u8),
        gas_limit: 1_000_000,
        lists: TxLists::default(),
    });
    assert_eq!(outcome, Outcome::Halted(Halt::Stop));
    assert_eq!(
        [slot(&interp, CALLEE, 0), slot(&interp, CALLEE, 1)],
        [U256::ZERO; 2]
    );
    assert_eq!(
        [slot(&interp, ROOT, 0), slot(&interp, ROOT, 1)],
        [U256::from(7u8), U256::from(9u8)]
    );
    assert_eq!(interp.block.basefee, U256::from(7u8));
    // The isolated call is a transaction from the root contract: its nonce went up.
    assert_eq!(interp.world.accounts[&ROOT].nonce, 1);
}

/// `PUSH20 address`.
fn push(address: Address) -> Vec<u8> {
    let mut code = vec![0x73];
    code.extend_from_slice(address.as_slice());
    code
}

#[test]
fn a_static_call_leaves_an_account_with_arbitrary_storage_warm() {
    let config = Config {
        isolate: true,
        cheatcodes: true,
        ..Config::default()
    };
    let code = |bytes: &[u8]| Rc::new(Code::new(bytes, config.hardfork));
    // vm.setArbitraryStorage(KEPT), its success to slot 2.
    let mut root = hex!("63e163183760e01b5f52").to_vec();
    root.extend(push(KEPT));
    root.extend(hex!("6004525f5f60245f5f"));
    root.extend(push(CHEATCODES));
    root.extend(hex!("5af1600255"));
    // BALANCE of KEPT and OTHER warms both, then STATICCALL(GAS, CALLEE, 0, 0, 0, 0).
    for address in [KEPT, OTHER] {
        root.extend(push(address));
        root.extend(hex!("3150"));
    }
    root.extend(hex!("5f5f5f5f"));
    root.extend(push(CALLEE));
    root.extend(hex!("5afa50"));
    // The gas of GAS, PUSH20, BALANCE, POP and GAS, for KEPT to slot 0 and OTHER to slot 1.
    for (address, key) in [(KEPT, 0u8), (OTHER, 1)] {
        root.push(0x5a);
        root.extend(push(address));
        root.extend(hex!("31505a9003"));
        root.extend([0x60, key, 0x55]);
    }
    root.push(0x00);
    let mut world = World::default();
    world.accounts.insert(SENDER, Account::with_code(code(&[])));
    world.accounts.insert(ROOT, Account::with_code(code(&root)));
    world.accounts.insert(CALLEE, Account::with_code(code(&[])));
    for address in [KEPT, OTHER] {
        world
            .accounts
            .insert(address, Account::with_code(code(&[])));
    }
    let block = Block {
        gas_limit: U256::from(30_000_000u32),
        ..Block::default()
    };
    let mut interp = Interp::new(world, block, config, ());
    interp.path_values = Some(Vec::<PathValue>::new().into());
    let outcome = interp.transact(&Tx {
        caller: SENDER,
        origin: SENDER,
        to: To::Call(ROOT),
        value: U256::ZERO,
        input: Vec::new(),
        gas_price: U256::ZERO,
        gas_limit: 1_000_000,
        lists: TxLists::default(),
    });
    assert_eq!(outcome, Outcome::Halted(Halt::Stop));
    assert_eq!(slot(&interp, ROOT, 2), U256::from(1u8));
    // A warm BALANCE costs 100 and a cold one 2,600; the rest is 7.
    assert_eq!(
        [slot(&interp, ROOT, 0), slot(&interp, ROOT, 1)],
        [U256::from(107u16), U256::from(2_607u16)]
    );
}
