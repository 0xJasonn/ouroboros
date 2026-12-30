//! The symbolic engine over a fork: an account no path holds is copied in from the fork when
//! a concrete address reaches it, its slots are fetched at concrete keys, and a symbolic key
//! over its storage reads the slots not fetched as an unknown function, never as zero.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;
use std::sync::Arc;

use alloy_primitives::{Address, B256, Bytes, U256, address, hex, keccak256};
use ouroboros_evm::forge_env::SVM;
use ouroboros_evm::{
    Byte, Calldata, Config, Env, Halt, Host, InitialStorage, Input, MemSize, Outcome, Program,
    ReturnData, State, StuckReason, TxInput, explore_tx, fork_slots,
};
use ouroboros_expr::{ExprId, ExprPool, Node};
use ouroboros_fork::{BlockEnv, Fork, Remote};

/// The contract the transaction runs, held locally.
const LOCAL: Address = address!("0x00000000000000000000000000000000000000aa");
/// A contract only the fork has.
const VAULT: Address = address!("0x00000000000000000000000000000000000000bb");
/// An account only the fork has, with wei and no code.
const WHALE: Address = address!("0x00000000000000000000000000000000000000cc");

/// 32 bytes of calldata: returns slot `calldata[0..32]`. 64 bytes: stores `calldata[32..64]`
/// there.
const VAULT_CODE: &[u8] = &hex!("366040146013576000355460005260206000f35b6020356000355500");

/// A contract only the fork has, with a whitelist.
const GATE: Address = address!("0x00000000000000000000000000000000000000dd");

/// Returns `mapping(address => bool)` slot 2 at the address left-aligned in
/// `calldata[0..32]`.
const GATE_CODE: &[u8] = &hex!("5f3560601c5f52600260205260405f20545f5260205ff3");

struct ForkHost(Arc<Fork>);

impl Host for ForkHost {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn model(&self, _pool: &mut ExprPool, _constraints: &[ExprId]) -> ouroboros_evm::Solved {
        ouroboros_evm::Solved::Unknown
    }

    fn fork(&self) -> Option<&Arc<Fork>> {
        Some(&self.0)
    }
}

/// Slot 2's entry of a mapping at `account`.
fn entry(account: Address) -> U256 {
    let input = [account.into_word(), B256::with_last_byte(2)].concat();
    U256::from_be_bytes(keccak256(input).0)
}

/// A fork with the vault, its slots 0 (7), 1 (9) and 2 (0), the whale, and the gate; the
/// vault's slot 3 and the gate's whitelist aren't on it, so fetching them fails.
fn fork() -> Arc<Fork> {
    fork_with(None)
}

/// [`fork`] with, if `listed` is given, the gate's whitelist, which holds it for the vault
/// and 0 for the local contract and the gate.
fn fork_with(listed: Option<u8>) -> Arc<Fork> {
    let block = BlockEnv {
        chain_id: 1,
        number: 100,
        timestamp: U256::from(1000),
        coinbase: Address::ZERO,
        prevrandao: B256::ZERO,
        gas_limit: U256::from(30_000_000u32),
        base_fee: U256::ZERO,
    };
    let vault = Remote {
        code: Bytes::from_static(VAULT_CODE),
        balance: U256::from(5),
        nonce: 1,
    };
    let whale = Remote {
        balance: U256::from(123_456),
        nonce: 4,
        ..Remote::default()
    };
    let gate = Remote {
        code: Bytes::from_static(GATE_CODE),
        nonce: 1,
        ..Remote::default()
    };
    let slots = [(0u8, 7u8), (1, 9), (2, 0)].map(|(k, v)| ((VAULT, U256::from(k)), U256::from(v)));
    let whitelist = listed.into_iter().flat_map(|listed| {
        [(LOCAL, 0), (VAULT, listed), (GATE, 0)]
            .map(|(account, flag)| ((GATE, entry(account)), U256::from(flag)))
    });
    Arc::new(Fork::offline(
        block,
        [(VAULT, vault), (WHALE, whale), (GATE, gate)],
        slots.into_iter().chain(whitelist),
    ))
}

/// `PUSH1 value PUSH1 offset MSTORE`.
fn mstore(offset: u8, value: u8) -> Vec<u8> {
    vec![0x60, value, 0x60, offset, 0x52]
}

/// A call to the vault with the first `size` bytes of memory as calldata, its 32-byte
/// answer written over memory's first word.
fn call_vault(size: u8) -> Vec<u8> {
    call(VAULT, size)
}

/// [`call_vault`] to `callee`.
fn call(callee: Address, size: u8) -> Vec<u8> {
    let mut code = vec![
        0x60, 0x20, 0x60, 0x00, 0x60, size, 0x60, 0x00, 0x60, 0x00, 0x73,
    ];
    code.extend_from_slice(callee.as_slice());
    // GAS CALL POP
    code.extend_from_slice(&[0x5a, 0xf1, 0x50]);
    code
}

/// Returns memory's first word: `PUSH1 32 PUSH0 RETURN`.
const RETURN_WORD: [u8; 4] = [0x60, 0x20, 0x5f, 0xf3];

fn run(code: &[u8], calldata: Calldata) -> Vec<Outcome> {
    run_in(&mut ExprPool::new(), code, calldata)
}

fn run_in(pool: &mut ExprPool, code: &[u8], calldata: Calldata) -> Vec<Outcome> {
    run_on(pool, fork(), code, calldata)
}

fn run_on(pool: &mut ExprPool, fork: Arc<Fork>, code: &[u8], calldata: Calldata) -> Vec<Outcome> {
    let env = Env {
        address: LOCAL,
        caller: Input::Concrete(address!("0x00000000000000000000000000000000000000ca")),
        origin: Input::Concrete(address!("0x00000000000000000000000000000000000000ca")),
        callvalue: Input::Concrete(U256::ZERO),
        calldata,
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::ZERO),
        ..Env::default()
    };
    let state = State::new(pool, &Program::decode(code), &env);
    let host = ForkHost(fork);
    let exploration = explore_tx(pool, &state, &TxInput::new(&env), &Config::default(), &host);
    exploration
        .paths
        .into_iter()
        .map(|path| path.outcome)
        .collect()
}

fn returned(code: &[u8]) -> U256 {
    let outcomes = run(code, Calldata::Concrete(Vec::new()));
    let [Outcome::Halted(Halt::Return(ReturnData::Bytes(data)))] = outcomes.as_slice() else {
        panic!("expected one return, got {outcomes:?}");
    };
    let bytes: Vec<u8> = data.iter().map(|byte| byte.concrete().unwrap()).collect();
    U256::from_be_slice(&bytes)
}

fn load(key: u8) -> Vec<u8> {
    [mstore(0, key), call_vault(32), RETURN_WORD.to_vec()].concat()
}

#[test]
fn a_contract_only_the_fork_has_runs_with_its_slots() {
    assert_eq!(returned(&load(0)), U256::from(7));
    assert_eq!(returned(&load(1)), U256::from(9));
    assert_eq!(returned(&load(2)), U256::ZERO);
}

#[test]
fn an_account_only_the_fork_has_has_its_balance() {
    // PUSH20 WHALE BALANCE PUSH0 MSTORE, then return the word.
    let mut code = vec![0x73];
    code.extend_from_slice(WHALE.as_slice());
    code.extend_from_slice(&[0x31, 0x5f, 0x52]);
    code.extend_from_slice(&RETURN_WORD);
    assert_eq!(returned(&code), U256::from(123_456));
}

#[test]
fn a_write_over_a_fork_slot_is_read_back() {
    // Store 0 at slot 0 (7 on the fork), then read slot 0.
    let code = [mstore(32, 0), mstore(0, 0), call_vault(64), load(0)].concat();
    assert_eq!(returned(&code), U256::ZERO);
}

#[test]
fn a_symbolic_key_over_a_fork_account_reads_its_unfetched_slots() {
    // PUSH0 CALLDATALOAD PUSH0 MSTORE: the key is the caller's calldata.
    let code = [
        vec![0x5f, 0x35, 0x5f, 0x52],
        call_vault(32),
        RETURN_WORD.to_vec(),
    ]
    .concat();
    let mut pool = ExprPool::new();
    let outcomes = run_in(
        &mut pool,
        &code,
        Calldata::Symbolic {
            max_size: MemSize::new(32),
        },
    );
    let unfetched = fork_slots(&mut pool, VAULT);
    let reads_unfetched = |outcome: &Outcome| {
        let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = outcome else {
            return false;
        };
        let bytes: Vec<ExprId> = data
            .iter()
            .filter_map(|&byte| match byte {
                Byte::Symbolic(id) => Some(id),
                Byte::Concrete(_) => None,
            })
            .collect();
        pool.reachable_all(&bytes)
            .into_iter()
            .any(|id| matches!(pool.node(id), Node::Apply { fun, args: _ } if *fun == unfetched))
    };
    assert!(
        outcomes.iter().all(|o| !matches!(o, Outcome::Stuck(_))),
        "{outcomes:?}"
    );
    assert!(outcomes.iter().any(reads_unfetched), "{outcomes:?}");
}

/// Whether a path of a caller with symbolic calldata gets past the gate as the vault, on a
/// fork whose whitelist holds `listed` for it, and that no path is stuck.
fn vault_passes(listed: Option<u8>) -> bool {
    // PUSH20 VAULT EXTCODESIZE POP makes the path know the vault; then the gate is asked
    // about the address in the calldata: PUSH0 CALLDATALOAD PUSH0 MSTORE.
    let mut code = vec![0x73];
    code.extend_from_slice(VAULT.as_slice());
    code.extend_from_slice(&[0x3b, 0x50, 0x5f, 0x35, 0x5f, 0x52]);
    code.extend_from_slice(&call(GATE, 32));
    // INVALID if the answer isn't zero and the address is the vault's: PUSH0 MLOAD ISZERO
    // ISZERO, PUSH0 CALLDATALOAD PUSH1 96 SHR PUSH20 VAULT EQ, AND, JUMPI over a STOP.
    code.extend_from_slice(&[0x5f, 0x51, 0x15, 0x15, 0x5f, 0x35, 0x60, 0x60, 0x1c, 0x73]);
    code.extend_from_slice(VAULT.as_slice());
    let target = u8::try_from(code.len() + 6).unwrap();
    code.extend_from_slice(&[0x14, 0x16, 0x60, target, 0x57, 0x00, 0x5b, 0xfe]);
    let outcomes = run_on(
        &mut ExprPool::new(),
        fork_with(listed),
        &code,
        Calldata::Symbolic {
            max_size: MemSize::new(32),
        },
    );
    assert!(
        outcomes.iter().all(|o| !matches!(o, Outcome::Stuck(_))),
        "{outcomes:?}"
    );
    outcomes
        .iter()
        .any(|o| !matches!(o, Outcome::Halted(Halt::Stop)))
}

#[test]
fn a_known_accounts_flag_is_the_chains_at_a_symbolic_key() {
    assert!(!vault_passes(Some(0)));
    assert!(vault_passes(Some(1)));
}

#[test]
fn a_flag_that_cant_be_fetched_or_a_larger_value_stays_unknown() {
    assert!(vault_passes(None));
    assert!(vault_passes(Some(2)));
}

#[test]
fn a_failed_fetch_leaves_the_path_stuck() {
    let outcomes = run(&load(3), Calldata::Concrete(Vec::new()));
    assert!(
        matches!(outcomes.as_slice(), [Outcome::Stuck(stuck)] if stuck.reason == StuckReason::ForkFetch),
        "{outcomes:?}"
    );
}

#[test]
fn a_contract_only_the_fork_has_has_its_code() {
    // PUSH20 VAULT EXTCODESIZE PUSH0 MSTORE, then return the word.
    let mut code = vec![0x73];
    code.extend_from_slice(VAULT.as_slice());
    code.extend_from_slice(&[0x3b, 0x5f, 0x52]);
    code.extend_from_slice(&RETURN_WORD);
    assert_eq!(returned(&code), U256::from(VAULT_CODE.len()));
}

#[test]
fn a_storage_snapshot_of_a_fork_account_is_stuck() {
    // Memory holds halmos's `snapshotStorage(VAULT)`: the selector, then the address word at 4.
    let mut code = vec![0x63, 0x5d, 0xbb, 0x84, 0x38, 0x60, 0xe0, 0x1b, 0x5f, 0x52];
    code.extend_from_slice(&mstore(4, 0xbb));
    // retSize 0, retOffset 0, argsSize 36, argsOffset 0, value 0, the svm address.
    code.extend_from_slice(&[0x5f, 0x5f, 0x60, 0x24, 0x5f, 0x5f, 0x73]);
    code.extend_from_slice(SVM.as_slice());
    code.extend_from_slice(&[0x5a, 0xf1, 0x50]);
    code.extend_from_slice(&RETURN_WORD);
    let outcomes = run(&code, Calldata::Concrete(Vec::new()));
    assert!(
        matches!(outcomes.as_slice(), [Outcome::Stuck(stuck)] if stuck.reason == StuckReason::SymbolicStorageSnapshot),
        "{outcomes:?}"
    );
}
