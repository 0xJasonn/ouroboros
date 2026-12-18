//! Transactions chained through the state each one leaves: creating a contract, then
//! calling it, with storage, constraints and the block carried between them.

#![allow(
    clippy::panic,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256, address};
use ouroboros_evm::ReturnData;
use ouroboros_evm::{
    Account, Byte, Calldata, Config, Env, Exploration, HISTORY, HISTORY_CODE, Halt, InitialStorage,
    Input, MemSize, NoArtifacts, Outcome, Path, Program, State, Stuck, StuckReason, To, TxInput,
    explore_tx,
};
use ouroboros_expr::{ExprPool, Model, Node, Sort, Value, Width, eval};

use ouroboros_evm::forge_env::SENDER;

/// The address the sender's first `CREATE`, at nonce 1, makes: Foundry's test contract.
const DEPLOYED: Address = address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496");

/// Somewhere with no code, so the env's own contract stays out of the way.
const UNUSED: Address = address!("0x00000000000000000000000000000000000000aa");

fn run(pool: &mut ExprPool, state: &State, tx: &TxInput, config: &Config) -> Exploration {
    explore_tx(pool, state, tx, config, &NoArtifacts)
}

fn start(pool: &mut ExprPool) -> State {
    let env = Env {
        address: UNUSED,
        accounts: BTreeMap::from([(
            SENDER,
            Account {
                code: Vec::new(),
                storage: InitialStorage::Concrete(BTreeMap::new()),
                balance: Input::Concrete(U256::ZERO),
                nonce: 1,
            },
        )]),
        ..Env::default()
    };
    State::new(pool, &Program::decode(&[]), &env)
}

fn tx(to: To) -> TxInput {
    TxInput {
        caller: Input::Concrete(SENDER),
        origin: Input::Concrete(SENDER),
        callvalue: Input::Concrete(U256::ZERO),
        gasprice: U256::ZERO,
        to,
    }
}

fn call(address: Address, calldata: Calldata) -> TxInput {
    tx(To::Call { address, calldata })
}

/// Initcode that deploys `runtime`, at most 32 bytes.
fn initcode_for(runtime: &[u8]) -> Vec<u8> {
    let len = u8::try_from(runtime.len()).unwrap();
    assert!((1..=32).contains(&len));
    // PUSHn runtime PUSH0 MSTORE PUSH1 len PUSH1 32-len RETURN
    let mut code = vec![0x5f + len];
    code.extend_from_slice(runtime);
    code.extend_from_slice(&[0x5f, 0x52, 0x60, len, 0x60, 32 - len, 0xf3]);
    code
}

fn only(paths: &[Path]) -> &Path {
    let [path] = paths else {
        panic!("expected one path, got {paths:?}");
    };
    path
}

fn returned(path: &Path) -> U256 {
    let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &path.outcome else {
        panic!("expected a return, got {:?}", path.outcome);
    };
    let bytes: Vec<u8> = data.iter().map(|byte| byte.concrete().unwrap()).collect();
    U256::from_be_slice(&bytes)
}

fn deployed(pool: &mut ExprPool, runtime: &[u8]) -> State {
    let state = start(pool);
    let exploration = run(
        pool,
        &state,
        &tx(To::Create {
            initcode: initcode_for(runtime),
        }),
        &Config::default(),
    );
    let path = only(&exploration.paths);
    assert!(
        matches!(path.outcome, Outcome::Halted(Halt::Return(_))),
        "{:?}",
        path.outcome
    );
    path.state.clone()
}

/// PUSH1 0x2a PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
const RETURNS_42: &[u8] = &[0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];

#[test]
fn a_creating_transaction_deploys_at_the_senders_create_address() {
    let mut pool = ExprPool::new();
    let state = deployed(&mut pool, RETURNS_42);
    assert_eq!(state.code(DEPLOYED), Some(RETURNS_42));
}

#[test]
fn a_later_transaction_runs_the_deployed_code() {
    let mut pool = ExprPool::new();
    let state = deployed(&mut pool, RETURNS_42);
    let exploration = run(
        &mut pool,
        &state,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &Config::default(),
    );
    assert_eq!(returned(only(&exploration.paths)), U256::from(42u8));
}

#[test]
fn the_senders_nonce_moves_to_the_next_create_address() {
    let mut pool = ExprPool::new();
    let state = deployed(&mut pool, RETURNS_42);
    let exploration = run(
        &mut pool,
        &state,
        &tx(To::Create {
            initcode: initcode_for(RETURNS_42),
        }),
        &Config::default(),
    );
    let second = SENDER.create(2);
    assert_eq!(
        only(&exploration.paths).state.code(second),
        Some(RETURNS_42)
    );
}

#[test]
fn storage_written_by_one_transaction_is_read_by_the_next() {
    let mut pool = ExprPool::new();
    // CALLDATASIZE ISZERO PUSH1 11 JUMPI | PUSH1 7 PUSH0 SSTORE STOP |
    // JUMPDEST PUSH0 SLOAD PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let runtime = [
        0x36, 0x15, 0x60, 0x0b, 0x57, 0x60, 0x07, 0x5f, 0x55, 0x00, 0x00, 0x5b, 0x5f, 0x54, 0x5f,
        0x52, 0x60, 0x20, 0x5f, 0xf3,
    ];
    let state = deployed(&mut pool, &runtime);
    let config = Config::default();
    let write = run(
        &mut pool,
        &state,
        &call(DEPLOYED, Calldata::Concrete(vec![1])),
        &config,
    );
    let written = &only(&write.paths).state;
    let read = run(
        &mut pool,
        written,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &config,
    );
    assert_eq!(returned(only(&read.paths)), U256::from(7u8));
}

#[test]
fn a_reverted_transaction_leaves_the_world_as_it_was() {
    let mut pool = ExprPool::new();
    // PUSH1 7 PUSH0 SSTORE PUSH0 PUSH0 REVERT
    let state = deployed(&mut pool, &[0x60, 0x07, 0x5f, 0x55, 0x5f, 0x5f, 0xfd]);
    let exploration = run(
        &mut pool,
        &state,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &Config::default(),
    );
    let path = only(&exploration.paths);
    assert_eq!(
        path.outcome,
        Outcome::Halted(Halt::Revert(ReturnData::empty()))
    );
    assert_eq!(path.state, state);
}

#[test]
fn constraints_carry_into_the_next_transaction() {
    let mut pool = ExprPool::new();
    // PUSH0 CALLDATALOAD PUSH1 6 JUMPI STOP JUMPDEST STOP
    let state = deployed(&mut pool, &[0x5f, 0x35, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00]);
    let symbolic = Calldata::Symbolic {
        max_size: MemSize::new(64),
    };
    let config = Config::default();
    let first = run(
        &mut pool,
        &state,
        &call(DEPLOYED, symbolic.clone()),
        &config,
    );
    assert_eq!(first.paths.len(), 2);
    for path in &first.paths {
        // The calldata bound and the side taken.
        assert_eq!(path.state.constraints().len(), 2);
        let next = run(
            &mut pool,
            &path.state,
            &call(DEPLOYED, symbolic.clone()),
            &config,
        );
        for later in &next.paths {
            assert_eq!(
                later.state.constraints().get(..2),
                Some(path.state.constraints())
            );
        }
    }
}

#[test]
fn given_calldata_is_read_through_the_callers_variables() {
    let mut pool = ExprPool::new();
    // CALLDATASIZE PUSH1 0x45 EQ PUSH1 8 JUMPI STOP JUMPDEST STOP
    let state = deployed(
        &mut pool,
        &[0x36, 0x60, 0x45, 0x14, 0x60, 0x08, 0x57, 0x00, 0x5b, 0x00],
    );
    let bytes = pool.fresh_var(
        "data",
        Sort::Array {
            index: Width::WORD,
            value: Width::BYTE,
        },
    );
    let size = pool.fresh_var("size", Sort::BitVec(Width::WORD));
    let &Node::Var(size_var) = pool.node(size) else {
        panic!("a fresh variable is a variable");
    };
    let exploration = run(
        &mut pool,
        &state,
        &call(DEPLOYED, Calldata::Given { bytes, size }),
        &Config::default(),
    );
    assert_eq!(exploration.paths.len(), 2);
    // No bound of its own: each path has only the side it took, which the size decides.
    let holds = |path: &ouroboros_evm::Path, at: u64| {
        let mut model = Model::new();
        model
            .assign(&pool, size_var, Value::word(U256::from(at)))
            .unwrap();
        assert_eq!(path.state.constraints().len(), 1);
        path.state
            .constraints()
            .iter()
            .all(|&constraint| eval(&pool, &model, constraint) == Value::Bool(true))
    };
    let taken: Vec<(bool, bool)> = exploration
        .paths
        .iter()
        .map(|path| (holds(path, 0x45), holds(path, 0x44)))
        .collect();
    assert!(taken.contains(&(true, false)), "{taken:?}");
    assert!(taken.contains(&(false, true)), "{taken:?}");
}

#[test]
fn transient_storage_is_empty_in_the_next_transaction() {
    let mut pool = ExprPool::new();
    // PUSH0 TLOAD PUSH0 MSTORE PUSH1 7 PUSH0 TSTORE PUSH1 32 PUSH0 RETURN
    let runtime = [
        0x5f, 0x5c, 0x5f, 0x52, 0x60, 0x07, 0x5f, 0x5d, 0x60, 0x20, 0x5f, 0xf3,
    ];
    let state = deployed(&mut pool, &runtime);
    let config = Config::default();
    let input = call(DEPLOYED, Calldata::Concrete(Vec::new()));
    let first = run(&mut pool, &state, &input, &config);
    let first = only(&first.paths);
    assert_eq!(returned(first), U256::ZERO);
    let second = run(&mut pool, &first.state, &input, &config);
    assert_eq!(returned(only(&second.paths)), U256::ZERO);
}

#[test]
fn a_creating_transaction_from_a_symbolic_caller_is_stuck() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let input = TxInput {
        caller: Input::Symbolic,
        ..tx(To::Create {
            initcode: initcode_for(RETURNS_42),
        })
    };
    let exploration = run(&mut pool, &state, &input, &Config::default());
    let path = only(&exploration.paths);
    let Outcome::Stuck(Stuck { pc: _, reason }) = &path.outcome else {
        panic!("expected stuck, got {:?}", path.outcome);
    };
    assert_eq!(*reason, StuckReason::SymbolicAddress);
}

#[test]
fn code_starting_with_0xef_isnt_deployed() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let exploration = run(
        &mut pool,
        &state,
        &tx(To::Create {
            initcode: initcode_for(&[0xef, 0x00]),
        }),
        &Config::default(),
    );
    let path = only(&exploration.paths);
    assert_eq!(path.outcome, Outcome::Halted(Halt::InvalidDeployedCode));
    assert_eq!(path.state.code(DEPLOYED), None);
}

/// Runs initcode that returns the 32-byte word `ORIGIN`, after `shift` (its opcodes, or
/// none) has moved it, with a symbolic origin.
fn returning_origin(pool: &mut ExprPool, shift: &[u8]) -> Path {
    let state = start(pool);
    // ORIGIN <shift> PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let mut initcode = vec![0x32];
    initcode.extend_from_slice(shift);
    initcode.extend_from_slice(&[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let input = TxInput {
        caller: Input::Concrete(SENDER),
        origin: Input::Symbolic,
        ..tx(To::Create { initcode })
    };
    let exploration = run(pool, &state, &input, &Config::default());
    only(&exploration.paths).clone()
}

#[test]
fn initcode_returning_symbolic_bytes_deploys_them() {
    let mut pool = ExprPool::new();
    // Twelve zero bytes, STOPs, then the origin's: code that runs, and stops at once.
    let path = returning_origin(&mut pool, &[]);
    assert!(
        matches!(path.outcome, Outcome::Halted(Halt::Return(_))),
        "{:?}",
        path.outcome
    );
    assert_eq!(path.state.code(DEPLOYED).map(<[u8]>::len), Some(32));
}

#[test]
fn initcode_returning_a_symbolic_first_byte_is_stuck() {
    let mut pool = ExprPool::new();
    // PUSH1 96 SHL: the origin's first byte leads, which EIP-3541 checks.
    let path = returning_origin(&mut pool, &[0x60, 0x60, 0x1b]);
    let Outcome::Stuck(Stuck { pc: _, reason }) = &path.outcome else {
        panic!("expected stuck, got {:?}", path.outcome);
    };
    assert_eq!(*reason, StuckReason::SymbolicDeployedCode);
}

#[test]
#[should_panic(expected = "a state from another pool")]
fn a_state_from_another_pool_is_rejected() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let mut other = ExprPool::new();
    run(
        &mut other,
        &state,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &Config::default(),
    );
}

#[test]
fn a_creating_transaction_at_an_address_with_code_fails() {
    let mut pool = ExprPool::new();
    let env = Env {
        address: UNUSED,
        accounts: BTreeMap::from([
            (
                SENDER,
                Account {
                    code: Vec::new(),
                    storage: InitialStorage::Concrete(BTreeMap::new()),
                    balance: Input::Concrete(U256::ZERO),
                    nonce: 1,
                },
            ),
            (
                DEPLOYED,
                Account {
                    code: vec![0x00],
                    storage: InitialStorage::Concrete(BTreeMap::new()),
                    balance: Input::Concrete(U256::ZERO),
                    nonce: 0,
                },
            ),
        ]),
        ..Env::default()
    };
    let state = State::new(&mut pool, &Program::decode(&[]), &env);
    let exploration = run(
        &mut pool,
        &state,
        &tx(To::Create {
            initcode: initcode_for(RETURNS_42),
        }),
        &Config::default(),
    );
    let path = only(&exploration.paths);
    assert_eq!(path.outcome, Outcome::Halted(Halt::CreateCollision));
    assert_eq!(path.state.code(DEPLOYED), Some(&[0x00][..]));
}

/// Initcode of `len` bytes that deploys nothing: STOP, then zeros.
fn initcode_of_len(len: usize) -> Vec<u8> {
    vec![0x00; len]
}

#[test]
fn a_creating_transaction_may_carry_eip_3860s_limit_of_initcode() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let exploration = run(
        &mut pool,
        &state,
        &tx(To::Create {
            initcode: initcode_of_len(0xc000),
        }),
        &Config::default(),
    );
    assert_eq!(
        only(&exploration.paths).outcome,
        Outcome::Halted(Halt::Stop)
    );
}

#[test]
fn a_creating_transaction_over_eip_3860s_limit_fails() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let exploration = run(
        &mut pool,
        &state,
        &tx(To::Create {
            initcode: initcode_of_len(0xc001),
        }),
        &Config::default(),
    );
    let path = only(&exploration.paths);
    assert_eq!(path.outcome, Outcome::Halted(Halt::InitCodeSizeLimit));
    assert_eq!(path.state, state);
}

#[test]
fn a_creating_transaction_credits_its_value_to_the_new_account() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    // SELFBALANCE PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let runtime = [0x47, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];
    let input = TxInput {
        callvalue: Input::Concrete(U256::from(5u8)),
        ..tx(To::Create {
            initcode: initcode_for(&runtime),
        })
    };
    let created = run(&mut pool, &state, &input, &Config::default());
    let created = &only(&created.paths).state;
    let read = run(
        &mut pool,
        created,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &Config::default(),
    );
    assert_eq!(returned(only(&read.paths)), U256::from(5u8));
}

/// Config with Foundry's test setting: no limit on code size.
fn unlimited() -> Config {
    Config {
        code_size_limit: usize::MAX,
        ..Config::default()
    }
}

#[test]
fn a_lifted_code_size_limit_lifts_the_initcode_limit_too() {
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let create = tx(To::Create {
        initcode: initcode_of_len(0xc001),
    });
    let exploration = run(&mut pool, &state, &create, &unlimited());
    assert_eq!(
        only(&exploration.paths).outcome,
        Outcome::Halted(Halt::Stop)
    );
}

#[test]
fn a_lifted_code_size_limit_deploys_code_over_eip_170s() {
    // PUSH2 0x6001 PUSH0 RETURN: one byte over EIP-170's limit, all zeros.
    let initcode = [0x61, 0x60, 0x01, 0x5f, 0xf3];
    let create = tx(To::Create {
        initcode: initcode.to_vec(),
    });
    let mut pool = ExprPool::new();
    let state = start(&mut pool);
    let exploration = run(&mut pool, &state, &create, &Config::default());
    assert_eq!(
        only(&exploration.paths).outcome,
        Outcome::Halted(Halt::InvalidDeployedCode)
    );
    let exploration = run(&mut pool, &state, &create, &unlimited());
    let path = only(&exploration.paths);
    assert_eq!(path.state.code(DEPLOYED).map(<[u8]>::len), Some(0x6001));
}

#[test]
fn calldata_bytes_keep_their_symbolic_bytes() {
    let mut pool = ExprPool::new();
    // PUSH0 CALLDATALOAD PUSH0 MSTORE CALLDATASIZE PUSH1 32 MSTORE PUSH1 64 PUSH0 RETURN
    let runtime = [
        0x5f, 0x35, 0x5f, 0x52, 0x36, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3,
    ];
    let state = deployed(&mut pool, &runtime);
    let byte = pool.fresh_var(
        "b",
        ouroboros_expr::Sort::BitVec(ouroboros_expr::Width::BYTE),
    );
    let mut calldata = vec![Byte::Concrete(0); 31];
    calldata.push(Byte::Symbolic(byte));
    let exploration = run(
        &mut pool,
        &state,
        &call(DEPLOYED, Calldata::Bytes(calldata)),
        &Config::default(),
    );
    let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &only(&exploration.paths).outcome
    else {
        panic!("expected a return");
    };
    assert_eq!(data[31], Byte::Symbolic(byte));
    assert_eq!(data[32..63], [Byte::Concrete(0); 31]);
    assert_eq!(data[63], Byte::Concrete(32));
}

/// Two words a call returned.
fn returned_pair(path: &Path) -> (U256, U256) {
    let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &path.outcome else {
        panic!("expected a return, got {:?}", path.outcome);
    };
    let bytes: Vec<u8> = data.iter().map(|byte| byte.concrete().unwrap()).collect();
    let (first, second) = bytes.split_at(32);
    (U256::from_be_slice(first), U256::from_be_slice(second))
}

/// A contract returning the sender's balance and its own.
fn balances_reader(pool: &mut ExprPool) -> State {
    // PUSH20 SENDER BALANCE PUSH0 MSTORE SELFBALANCE PUSH1 32 MSTORE PUSH1 64 PUSH0 RETURN
    let mut runtime = vec![0x73];
    runtime.extend_from_slice(SENDER.as_slice());
    runtime.extend_from_slice(&[
        0x31, 0x5f, 0x52, 0x47, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3,
    ]);
    let mut state = deployed(pool, &runtime);
    state.set_balance(SENDER, U256::from(10u8));
    state
}

fn send(pool: &mut ExprPool, state: &mut State, to: Address, value: u8) {
    let from = pool.word(U256::from_be_slice(SENDER.as_slice()));
    let value = pool.word(U256::from(value));
    state.send_value(pool, (from, to), value, &[]).unwrap();
}

fn balances(pool: &mut ExprPool, state: &State) -> (U256, U256) {
    let read = run(
        pool,
        state,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &Config::default(),
    );
    returned_pair(only(&read.paths))
}

#[test]
fn value_sent_between_transactions_moves_from_the_sender() {
    let mut pool = ExprPool::new();
    let mut state = balances_reader(&mut pool);
    send(&mut pool, &mut state, DEPLOYED, 3);
    assert_eq!(
        balances(&mut pool, &state),
        (U256::from(7u8), U256::from(3u8))
    );
    let truth = pool.bool_const(true);
    assert!(state.constraints().iter().all(|&cond| cond == truth));
}

#[test]
fn value_the_sender_doesnt_hold_makes_the_state_unreachable() {
    let mut pool = ExprPool::new();
    let mut state = balances_reader(&mut pool);
    send(&mut pool, &mut state, DEPLOYED, 11);
    let falsity = pool.bool_const(false);
    assert_eq!(state.constraints().last(), Some(&falsity));
}

#[test]
fn value_sent_to_oneself_leaves_the_balance() {
    let mut pool = ExprPool::new();
    let mut state = balances_reader(&mut pool);
    send(&mut pool, &mut state, SENDER, 10);
    assert_eq!(balances(&mut pool, &state), (U256::from(10u8), U256::ZERO));
    let truth = pool.bool_const(true);
    assert!(state.constraints().iter().all(|&cond| cond == truth));
}

/// A contract returning the block's timestamp and number, deployed at timestamp 100 and
/// block 1, in a world with the EIP-2935 history contract when `history`.
fn block_reader(pool: &mut ExprPool, history: bool) -> State {
    let account = |code: &[u8], nonce| Account {
        code: code.to_vec(),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::ZERO),
        nonce,
    };
    let mut accounts = BTreeMap::from([(SENDER, account(&[], 1))]);
    if history {
        accounts.insert(HISTORY, account(HISTORY_CODE, 1));
    }
    let env = Env {
        address: UNUSED,
        timestamp: Input::Concrete(U256::from(100u8)),
        accounts,
        ..Env::default()
    };
    let state = State::new(pool, &Program::decode(&[]), &env);
    // TIMESTAMP PUSH0 MSTORE NUMBER PUSH1 32 MSTORE PUSH1 64 PUSH0 RETURN
    let runtime = [
        0x42, 0x5f, 0x52, 0x43, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3,
    ];
    let exploration = run(
        pool,
        &state,
        &tx(To::Create {
            initcode: initcode_for(&runtime),
        }),
        &Config::default(),
    );
    only(&exploration.paths).state.clone()
}

fn delayed(pool: &mut ExprPool, state: &mut State, (time, blocks): (u8, u8)) -> (U256, U256) {
    let (time, blocks) = (pool.word(U256::from(time)), pool.word(U256::from(blocks)));
    state.delay(pool, (time, blocks));
    let read = run(
        pool,
        state,
        &call(DEPLOYED, Calldata::Concrete(Vec::new())),
        &Config::default(),
    );
    returned_pair(only(&read.paths))
}

/// As the fuzzers delay a call: the block moves and the history contract's storage stays
/// what it was, unlike after a `vm.roll`.
#[test]
fn a_delay_moves_the_block_on_and_leaves_the_history_known() {
    let mut pool = ExprPool::new();
    let mut state = block_reader(&mut pool, true);
    assert_eq!(
        delayed(&mut pool, &mut state, (5, 2)),
        (U256::from(105u8), U256::from(3u8))
    );
    assert!(!state.history_unconstrained());
}
