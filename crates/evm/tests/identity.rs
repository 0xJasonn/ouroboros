//! What a runner compares states between transactions by, `State::identity`: constraints
//! that don't concern the state go once the state is known reachable, and the variables are
//! renamed, so states that are the same up to their variables' names compare equal and
//! states that differ don't.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256, address};
use ouroboros_evm::forge_env::SENDER;
use ouroboros_evm::{
    Account, Byte, Calldata, Config, Env, Halt, InitialStorage, Input, NoArtifacts, Outcome,
    Program, State, To, TxInput, explore_tx,
};
use ouroboros_expr::{ExprPool, Sort, Value, Width, eval};

const TARGET: Address = address!("0x00000000000000000000000000000000000000cc");

/// A state with `runtime` at [`TARGET`], before any call.
fn start(pool: &mut ExprPool, runtime: &[u8]) -> State {
    let account = |code: Vec<u8>| Account {
        code,
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::ZERO),
        nonce: 1,
    };
    let env = Env {
        address: address!("0x00000000000000000000000000000000000000aa"),
        accounts: BTreeMap::from([
            (SENDER, account(Vec::new())),
            (TARGET, account(runtime.to_vec())),
        ]),
        ..Env::default()
    };
    State::new(pool, &Program::decode(&[]), &env)
}

/// The states a call to [`TARGET`] with `words` fresh calldata words leaves where it stops.
fn stopped(pool: &mut ExprPool, state: &State, words: usize) -> Vec<State> {
    let mut calldata = Vec::new();
    for _ in 0..words {
        let word = pool.fresh_var("word", Sort::BitVec(Width::WORD));
        for byte in (0..32u16).rev() {
            calldata.push(Byte::Symbolic(
                pool.extract(byte * 8 + 7, byte * 8, word).unwrap(),
            ));
        }
    }
    let tx = TxInput {
        caller: Input::Concrete(SENDER),
        origin: Input::Concrete(SENDER),
        callvalue: Input::Concrete(U256::ZERO),
        gasprice: U256::ZERO,
        to: To::Call {
            address: TARGET,
            calldata: Calldata::Bytes(calldata),
        },
    };
    explore_tx(pool, state, &tx, &Config::default(), &NoArtifacts)
        .paths
        .into_iter()
        .filter(|path| matches!(path.outcome, Outcome::Halted(Halt::Stop)))
        .map(|path| path.state)
        .collect()
}

fn the_one(states: Vec<State>) -> State {
    let [state] = <[State; 1]>::try_from(states)
        .unwrap_or_else(|states| panic!("expected one stopped path, got {}", states.len()));
    state
}

/// Stops if the first calldata word is above 5, else reverts: storage stays as it was.
const GUARD: &[u8] = &[
    0x5f, 0x35, 0x60, 0x05, 0x10, 0x60, 0x0b, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00,
];

/// Stores the first calldata word at slot 0 if it is above 5, else reverts.
const STORE_ABOVE_FIVE: &[u8] = &[
    0x5f, 0x35, 0x80, 0x60, 0x05, 0x10, 0x60, 0x0c, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x5f, 0x55, 0x00,
];

#[test]
fn a_constraint_on_inputs_the_state_never_holds_goes_once_reachable() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, GUARD);
    let after = the_one(stopped(&mut pool, &before, 1));
    assert!(
        !after.constraints().is_empty(),
        "the guard constrains the input"
    );
    let empty = before.identity(&mut pool, true).unwrap();
    let sliced = after.identity(&mut pool, true).unwrap();
    assert_eq!(sliced.constraints(), []);
    assert!(sliced.same_as(&empty), "the call left the state as it was");
    // Not known reachable: the constraint may be unsatisfiable, so it stays.
    let unsliced = after.identity(&mut pool, false).unwrap();
    assert_eq!(unsliced.constraints().len(), after.constraints().len());
    assert!(!unsliced.same_as(&empty));
}

#[test]
fn the_same_call_with_other_inputs_gives_the_same_identity() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, STORE_ABOVE_FIVE);
    let first = the_one(stopped(&mut pool, &before, 1));
    let second = the_one(stopped(&mut pool, &before, 1));
    assert!(
        !first.same_as(&second),
        "each call stores its own input variable"
    );
    let first = first.identity(&mut pool, true).unwrap();
    let second = second.identity(&mut pool, true).unwrap();
    assert_eq!(
        first.constraints().len(),
        1,
        "the stored input's bound stays"
    );
    assert!(first.same_as(&second));
    assert_eq!(first.fingerprint(), second.fingerprint());
    // Nothing stored differs from the input stored.
    let unchanged = before.identity(&mut pool, true).unwrap();
    assert!(!first.same_as(&unchanged));
}

/// Requires calldata words x == y, then y < z, and stores x at slot 0: y < z constrains x
/// only through x == y, which came first.
const JOINED_LATER: &[u8] = &[
    0x5f, 0x35, 0x60, 0x20, 0x35, 0x81, 0x81, 0x14, 0x60, 0x0e, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x60,
    0x40, 0x35, 0x81, 0x10, 0x60, 0x1a, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x50, 0x5f, 0x55, 0x00,
];

#[test]
fn a_constraint_joined_to_the_state_later_stays() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, JOINED_LATER);
    let after = the_one(stopped(&mut pool, &before, 3));
    let identity = after.identity(&mut pool, true).unwrap();
    assert_eq!(
        identity.constraints().len(),
        after.constraints().len(),
        "x == y and y < z both bound slot 0: {:?}",
        after.constraints()
    );
}

/// Stores calldata words x at slot 0 and y at slot 1, then requires x < 5 if the third
/// word is 0, else y < 5.
const ONE_OF_TWO_BOUNDED: &[u8] = &[
    0x5f, 0x35, 0x5f, 0x55, 0x60, 0x20, 0x35, 0x60, 0x01, 0x55, 0x60, 0x40, 0x35, 0x60, 0x1b, 0x57,
    0x60, 0x05, 0x5f, 0x35, 0x10, 0x60, 0x28, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x60, 0x05, 0x60, 0x20,
    0x35, 0x10, 0x60, 0x28, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00,
];

/// One numbering for the whole state: renaming the world and the constraints apart would
/// make "slot 0 below 5" and "slot 1 below 5" both "the first variable below 5".
#[test]
fn bounding_one_slot_or_the_other_stays_apart() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, ONE_OF_TWO_BOUNDED);
    let states = stopped(&mut pool, &before, 3);
    let [first, second] = <[State; 2]>::try_from(states)
        .unwrap_or_else(|states| panic!("expected two stopped paths, got {}", states.len()));
    let first = first.identity(&mut pool, true).unwrap();
    let second = second.identity(&mut pool, true).unwrap();
    assert_eq!(
        first.constraints().len(),
        1,
        "the choice word's constraint goes"
    );
    assert_eq!(second.constraints().len(), 1);
    assert!(!first.same_as(&second));
}

#[test]
fn states_that_differ_only_in_their_conditions_have_one_shape() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, ONE_OF_TWO_BOUNDED);
    let states = stopped(&mut pool, &before, 3);
    let [first, second] = <[State; 2]>::try_from(states)
        .unwrap_or_else(|states| panic!("expected two stopped paths, got {}", states.len()));
    assert!(
        first.literal_shape().same_as(&second.literal_shape()),
        "both store the same input variables"
    );
    let (first, second) = (
        first.shape(&mut pool).unwrap(),
        second.shape(&mut pool).unwrap(),
    );
    assert_eq!(first.constraints(), []);
    assert!(first.same_as(&second));
    assert_eq!(first.fingerprint(), second.fingerprint());
    assert!(
        !first.same_as(&before.shape(&mut pool).unwrap()),
        "the call wrote both slots"
    );
}

#[test]
fn states_with_other_variables_have_one_shape_only_up_to_renaming() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, STORE_ABOVE_FIVE);
    let first = the_one(stopped(&mut pool, &before, 1));
    let second = the_one(stopped(&mut pool, &before, 1));
    assert!(!first.literal_shape().same_as(&second.literal_shape()));
    assert!(
        first
            .shape(&mut pool)
            .unwrap()
            .same_as(&second.shape(&mut pool).unwrap())
    );
}

/// A nonce tells states apart where code can read it: a proxy's, which a create in code it
/// delegates to reads, but not one no create can come from.
#[test]
fn a_delegating_accounts_nonce_counts_where_code_can_create() {
    const PROXY: Address = address!("0x00000000000000000000000000000000000000dd");
    // PUSH0 PUSH0 PUSH0 PUSH0 PUSH1 TARGET GAS DELEGATECALL STOP
    const DELEGATES: &[u8] = &[0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0xcc, 0x5a, 0xf4, 0x00];
    // PUSH0 PUSH0 PUSH0 CREATE STOP
    const CREATES: &[u8] = &[0x5f, 0x5f, 0x5f, 0xf0, 0x00];
    let same = |target: &[u8], proxy: &[u8]| {
        let mut pool = ExprPool::new();
        let mut before = start(&mut pool, target);
        before.set_code(PROXY, proxy);
        let [first, second] = [1, 2].map(|nonce| {
            let mut state = before.clone();
            state.set_nonce(PROXY, nonce);
            state.identity(&mut pool, true).unwrap()
        });
        first.same_as(&second)
    };
    assert!(!same(CREATES, DELEGATES));
    assert!(same(GUARD, DELEGATES), "no code can create");
    assert!(same(CREATES, GUARD), "the account can't delegate");
    // STOP, then metadata of one string key, whose value holds a DELEGATECALL's byte.
    let mut metadata = vec![0x00];
    metadata.extend(b"\xa1\x64solc\x43\xf4\xf4\xf4\x00\x0a");
    assert!(same(CREATES, &metadata), "metadata isn't code");
    // The same bytes with no length that leads to a map are code.
    metadata.push(0x00);
    assert!(!same(CREATES, &metadata));
}

/// Every account's nonce counts where code can prank and have a create run in its own account,
/// or can call a cheat that reads a nonce, however its selector is pushed.
#[test]
fn any_accounts_nonce_counts_where_code_can_pick_it() {
    const SOMEONE: Address = address!("0x00000000000000000000000000000000000000dd");
    const DELEGATED: Address = address!("0x00000000000000000000000000000000000000ee");
    // PUSH0 PUSH0 PUSH0 CREATE STOP
    const CREATES: &[u8] = &[0x5f, 0x5f, 0x5f, 0xf0, 0x00];
    // PUSH4 prank(address,bool), DELEGATECALL
    const PRANKS: &[u8] = &[0x63, 0xa7, 0xf8, 0xbf, 0x5c];
    const PRANKS_AND_DELEGATES: &[u8] = &[0x63, 0xa7, 0xf8, 0xbf, 0x5c, 0xf4];
    let pushed = |selector: [u8; 4], last: u8| {
        let mut code = vec![0x7f];
        code.extend(selector);
        code.extend([0; 27]);
        code.push(last);
        code
    };
    let same = |account: Address, target: &[u8], other: &[u8]| {
        let mut pool = ExprPool::new();
        let mut before = start(&mut pool, target);
        before.set_code(DELEGATED, other);
        let [first, second] = [1, 2].map(|nonce| {
            let mut state = before.clone();
            state.set_nonce(account, nonce);
            state.identity(&mut pool, true).unwrap()
        });
        first.same_as(&second)
    };
    assert!(!same(SOMEONE, PRANKS_AND_DELEGATES, CREATES));
    assert!(
        same(SOMEONE, PRANKS_AND_DELEGATES, GUARD),
        "no code can create"
    );
    assert!(same(SOMEONE, PRANKS, CREATES), "what pranks can't delegate");
    // setNonce(address,uint64), then a word that only starts with it, then transfer's selector.
    assert!(!same(SOMEONE, &pushed([0xf8, 0xe1, 0x8b, 0x57], 0), GUARD));
    assert!(same(SOMEONE, &pushed([0xf8, 0xe1, 0x8b, 0x57], 1), GUARD));
    assert!(same(SOMEONE, &pushed([0xa9, 0x05, 0x9c, 0xbb], 0), GUARD));
    // An EIP-7702 account runs its implementation's code: TARGET's, or one that isn't there.
    let delegation = |to: Address| [&[0xef, 0x01, 0x00], to.as_slice()].concat();
    assert!(!same(DELEGATED, CREATES, &delegation(TARGET)));
    assert!(same(DELEGATED, GUARD, &delegation(TARGET)));
    assert!(!same(DELEGATED, GUARD, &delegation(SOMEONE)));
}

/// An `EXTCODEHASH`, or a create there, tells an account without code that has a nonce from one
/// that has none, but not one nonce from another.
#[test]
fn a_codeless_accounts_nonce_counts_as_none_or_some_where_code_can_hash_or_create() {
    const SOMEONE: Address = address!("0x00000000000000000000000000000000000000dd");
    // PUSH0 EXTCODEHASH STOP
    const HASHES: &[u8] = &[0x5f, 0x3f, 0x00];
    // PUSH0 PUSH0 PUSH0 CREATE STOP
    const CREATES: &[u8] = &[0x5f, 0x5f, 0x5f, 0xf0, 0x00];
    let same = |target: &[u8], nonces: [u64; 2]| {
        let mut pool = ExprPool::new();
        let before = start(&mut pool, target);
        let [first, second] = nonces.map(|nonce| {
            let mut state = before.clone();
            state.set_nonce(SOMEONE, nonce);
            state.identity(&mut pool, true).unwrap()
        });
        first.same_as(&second)
    };
    for reads in [HASHES, CREATES] {
        assert!(!same(reads, [0, 1]));
        assert!(same(reads, [1, 2]));
    }
    assert!(same(GUARD, [0, 1]), "no code can hash or create");
}

/// Merging keeps exactly the concrete states of the siblings: each one's witness satisfies
/// the merged constraints, which are the common ones and one disjunction of the rest.
#[test]
fn merged_siblings_keep_each_ones_inputs() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, ONE_OF_TWO_BOUNDED);
    let states = stopped(&mut pool, &before, 3);
    let [first, second] = <[State; 2]>::try_from(states)
        .unwrap_or_else(|states| panic!("expected two stopped paths, got {}", states.len()));
    assert!(first.mergeable(&second));
    let witnesses = [
        first.witness().unwrap().clone(),
        second.witness().unwrap().clone(),
    ];
    let merged = first
        .clone()
        .merged(&mut pool, std::slice::from_ref(&second))
        .unwrap();
    assert!(merged.literal_shape().same_as(&first.literal_shape()));
    assert_eq!(merged.witness(), first.witness());
    assert!(merged.constraints().len() < first.constraints().len() + second.constraints().len());
    for witness in &witnesses {
        for &constraint in merged.constraints() {
            assert_eq!(eval(&pool, witness, constraint), Value::Bool(true));
        }
    }
    // A merge of one state is that state.
    assert!(
        first
            .clone()
            .merged(&mut pool, &[])
            .unwrap()
            .same_as(&first)
    );
}

#[test]
fn states_with_other_storage_are_not_mergeable() {
    let mut pool = ExprPool::new();
    let before = start(&mut pool, STORE_ABOVE_FIVE);
    let after = the_one(stopped(&mut pool, &before, 1));
    assert!(!after.mergeable(&before));
    // The same call again stores another input variable.
    let again = the_one(stopped(&mut pool, &before, 1));
    assert!(!after.mergeable(&again));
}
