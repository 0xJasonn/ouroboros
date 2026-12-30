//! Foundry's cheatcodes and halmos's svm, as programs that call them in turn: each cheat's
//! effect, and the paths `assume` and the `assert*` cheats make.

#![allow(
    clippy::panic,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, B256, U256, address, keccak256};
use ouroboros_evm::ReturnData;
use ouroboros_evm::expect::{
    ANONYMOUS, CHEATCODE_ERROR, EMIT_FAILED, ERROR, LOG_MISMATCH, LOWER_DEPTH, NOT_EMITTED,
    NOT_REVERTED, abi_string, emitter_mismatch, log_mismatch, mismatch, unmet,
};
use ouroboros_evm::forge_env::{CHEATCODES as VM, SVM};
use ouroboros_evm::{
    Account, Calldata, CalldataChoice, CalldataTarget, Config, Created, Env, Exploration, Halt,
    Hardfork, Host, InitialStorage, Input, Outcome, Path, Program, State, StuckReason, To, TxInput,
    explore_tx, explore_tx_until,
};
use ouroboros_expr::{ExprId, ExprPool, Model, Sort, Value, Width, eval};

const TEST: Address = address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496");
const CALLEE: Address = address!("0x00000000000000000000000000000000000000c0");
const BEEF: Address = address!("0x000000000000000000000000000000000000bEEF");

/// CALLER PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
const RETURNS_CALLER: &[u8] = &[0x33, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];

/// PUSH1 0x2a PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
const RETURNS_42: &[u8] = &[0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];

/// Where a program builds calldata; the first words of memory hold what calls return.
const SCRATCH: u16 = 0x100;

/// EIP-3860.
const MAX_INITCODE_SIZE: usize = 49_152;

enum Arg {
    Word(U256),
    Address(Address),
    Bytes(Vec<u8>),
}

fn abi(signature: &str, args: &[Arg]) -> Vec<u8> {
    let mut out = keccak256(signature.as_bytes())[..4].to_vec();
    let mut tail = Vec::new();
    let head_len = 32 * args.len();
    for arg in args {
        match arg {
            Arg::Word(word) => out.extend(word.to_be_bytes::<32>()),
            Arg::Address(address) => out.extend(address.into_word()),
            Arg::Bytes(bytes) => {
                out.extend(U256::from(head_len + tail.len()).to_be_bytes::<32>());
                tail.extend(U256::from(bytes.len()).to_be_bytes::<32>());
                tail.extend(bytes);
                tail.resize(tail.len().next_multiple_of(32), 0);
            }
        }
    }
    out.extend(tail);
    out
}

fn string(s: &str) -> Arg {
    Arg::Bytes(s.as_bytes().to_vec())
}

fn word(value: u64) -> Arg {
    Arg::Word(U256::from(value))
}

/// Bytecode, built a step at a time.
#[derive(Default)]
struct Asm(Vec<u8>);

impl Asm {
    fn push(&mut self, bytes: &[u8]) -> &mut Self {
        assert!((1..=32).contains(&bytes.len()));
        self.0.push(0x5f + u8::try_from(bytes.len()).unwrap());
        self.0.extend_from_slice(bytes);
        self
    }

    fn push_u16(&mut self, value: u16) -> &mut Self {
        self.push(&value.to_be_bytes())
    }

    fn op(&mut self, op: u8) -> &mut Self {
        self.0.push(op);
        self
    }

    /// Writes `data` to memory at `offset`.
    fn store(&mut self, offset: u16, data: &[u8]) -> &mut Self {
        for (index, chunk) in data.chunks(32).enumerate() {
            let mut word = [0u8; 32];
            word[..chunk.len()].copy_from_slice(chunk);
            self.push(&word)
                .push_u16(offset + 32 * u16::try_from(index).unwrap())
                .op(0x52);
        }
        self
    }

    /// CALLs `to` with the `len` bytes at [`SCRATCH`], copying 32 bytes of what it returns
    /// to memory 0; the success flag stays on the stack.
    fn call_scratch(&mut self, to: Address, len: usize) -> &mut Self {
        self.push(&[32])
            .op(0x5f)
            .push_u16(u16::try_from(len).unwrap())
            .push_u16(SCRATCH)
            .op(0x5f)
            .push(to.as_slice())
            .op(0x5a)
            .op(0xf1)
    }

    /// Calls `to` with `data`, dropping the success flag.
    fn call(&mut self, to: Address, data: &[u8]) -> &mut Self {
        self.store(SCRATCH, data)
            .call_scratch(to, data.len())
            .op(0x50)
    }

    /// Calls `to` with `data`, keeping the success flag on the stack.
    fn call_flag(&mut self, to: Address, data: &[u8]) -> &mut Self {
        self.store(SCRATCH, data).call_scratch(to, data.len())
    }

    /// Takes the success flag off the stack and, if the call failed, reverts with what it
    /// returned, as Solidity does after a call to `vm`.
    fn bubble(&mut self) -> &mut Self {
        let after = u16::try_from(self.0.len() + 11).unwrap();
        self.push_u16(after)
            .op(0x57)
            .op(0x3d)
            .op(0x5f)
            .op(0x5f)
            .op(0x3e)
            .op(0x3d)
            .op(0x5f)
            .op(0xfd)
            .op(0x5b)
    }

    /// Copies the word at memory 0 to `offset`.
    fn save(&mut self, offset: u8) -> &mut Self {
        self.op(0x5f).op(0x51).push(&[offset]).op(0x52)
    }

    /// Returns the `words` words of memory from 0.
    fn ret(&mut self, words: u8) -> Vec<u8> {
        self.push(&[32 * words]).op(0x5f).op(0xf3);
        std::mem::take(&mut self.0)
    }
}

struct Artifacts(BTreeMap<String, Vec<u8>>);

impl Host for Artifacts {
    fn artifact(&self, id: &str) -> Option<Vec<u8>> {
        self.0.get(id).cloned()
    }
}

fn account(code: &[u8]) -> Account {
    Account {
        code: code.to_vec(),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::ZERO),
        nonce: 1,
    }
}

fn run_with(code: &[u8], host: &dyn Host) -> (ExprPool, Exploration) {
    run_among(code, host, &[])
}

/// Runs `code` with `others` deployed beside the callee.
fn run_among(
    code: &[u8],
    host: &dyn Host,
    others: &[(Address, Vec<u8>)],
) -> (ExprPool, Exploration) {
    run_in(code, host, others, &Config::default())
}

fn run_in(
    code: &[u8],
    host: &dyn Host,
    others: &[(Address, Vec<u8>)],
    config: &Config,
) -> (ExprPool, Exploration) {
    run_from(ExprPool::new(), code, host, others, config)
}

/// As [`run_in`], starting from `pool`.
fn run_from(
    mut pool: ExprPool,
    code: &[u8],
    host: &dyn Host,
    others: &[(Address, Vec<u8>)],
    config: &Config,
) -> (ExprPool, Exploration) {
    let mut accounts = BTreeMap::from([(CALLEE, account(RETURNS_CALLER))]);
    accounts.extend(
        others
            .iter()
            .map(|(address, code)| (*address, account(code))),
    );
    let env = Env {
        address: TEST,
        caller: Input::Concrete(BEEF),
        origin: Input::Concrete(BEEF),
        callvalue: Input::Concrete(U256::ZERO),
        calldata: Calldata::Concrete(Vec::new()),
        balance: Input::Concrete(U256::ZERO),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        accounts,
        ..Env::default()
    };
    let state = State::new(&mut pool, &Program::decode(code), &env);
    let exploration = explore_tx(&mut pool, &state, &TxInput::new(&env), config, host);
    (pool, exploration)
}

fn run(code: &[u8]) -> (ExprPool, Exploration) {
    run_with(code, &Artifacts(BTreeMap::new()))
}

fn only(exploration: &Exploration) -> &Path {
    let [path] = &exploration.paths[..] else {
        panic!("expected one path, got {:?}", exploration.paths);
    };
    path
}

/// The words a path returned, each concrete or evaluated under its witness.
fn returned(pool: &ExprPool, path: &Path) -> Vec<U256> {
    words_under(pool, path, path.state.witness().unwrap())
}

/// The words a path returned, each concrete or evaluated under `witness`.
fn words_under(pool: &ExprPool, path: &Path, witness: &Model) -> Vec<U256> {
    let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &path.outcome else {
        panic!("expected a return, got {:?}", path.outcome);
    };
    let bytes: Vec<u8> = data
        .iter()
        .map(|byte| match byte {
            ouroboros_evm::Byte::Concrete(byte) => *byte,
            ouroboros_evm::Byte::Symbolic(id) => {
                let Value::Bv { value, width: _ } = eval(pool, witness, *id) else {
                    panic!("a byte evaluates to a bitvector")
                };
                u8::try_from(value).unwrap()
            }
        })
        .collect();
    bytes.chunks(32).map(U256::from_be_slice).collect()
}

fn stuck_reason(exploration: &Exploration) -> StuckReason {
    let Outcome::Stuck(stuck) = &only(exploration).outcome else {
        panic!("expected a stuck path, got {:?}", only(exploration).outcome);
    };
    stuck.reason.clone()
}

fn u(value: U256) -> u64 {
    u64::try_from(value).unwrap()
}

#[test]
fn an_assume_that_cant_hold_ends_the_path() {
    let code = Asm::default()
        .call_flag(VM, &abi("assume(bool)", &[word(0)]))
        .bubble()
        .ret(1);
    let (_, exploration) = run(&code);
    assert_eq!(only(&exploration).outcome, Outcome::AssumedAway);
    assert_eq!(exploration.assumed_away, 1);
}

#[test]
fn an_assume_puts_its_condition_on_the_path() {
    let assume = abi("assume(bool)", &[word(0)]);
    let code = Asm::default()
        .call(SVM, &abi("createUint256(string)", &[string("x")]))
        .save(0x40)
        // assume(x == 5): the selector, then the comparison as the argument.
        .store(SCRATCH, &assume[..4])
        .push(&[5])
        .push(&[0x40])
        .op(0x51)
        .op(0x14)
        .push_u16(SCRATCH + 4)
        .op(0x52)
        .call_scratch(VM, 36)
        .bubble()
        .push(&[0x40])
        .op(0x51)
        .op(0x5f)
        .op(0x52)
        .ret(1);
    let (pool, exploration) = run(&code);
    assert_eq!(exploration.assumed_away, 0);
    let [excluded, path] = &exploration.paths[..] else {
        panic!("expected two paths, got {:?}", exploration.paths);
    };
    assert_eq!(returned(&pool, path), [U256::from(5u8)]);
    assert_eq!(path.state.created().len(), 1);
    assert_eq!(excluded.outcome, Outcome::AssumedAway);
}

/// As in halmos, the side `assume(x == 5)` excludes ends at the cheat even where the caller
/// ignores the call's success, as this one does: concrete forge's call would revert with
/// `FOUNDRY::ASSUME` and the caller go on, returning success 0 for inputs other than 5.
#[test]
fn an_assume_that_fails_ends_the_path_even_where_its_call_is_ignored() {
    let assume = abi("assume(bool)", &[word(0)]);
    let code = Asm::default()
        .call(SVM, &abi("createUint256(string)", &[string("x")]))
        .save(0x40)
        .store(SCRATCH, &assume[..4])
        .push(&[5])
        .push(&[0x40])
        .op(0x51)
        .op(0x14)
        .push_u16(SCRATCH + 4)
        .op(0x52)
        .call_scratch(VM, 36)
        .op(0x5f)
        .op(0x52)
        .op(0x3d)
        .push(&[0x20])
        .op(0x52)
        .ret(2);
    let (pool, exploration) = run(&code);
    assert_eq!(exploration.assumed_away, 0);
    // The excluded side ends at once, before the held one runs on.
    let [excluded, held] = &exploration.paths[..] else {
        panic!("expected two paths, got {:?}", exploration.paths);
    };
    assert_eq!(excluded.outcome, Outcome::AssumedAway);
    assert_eq!(returned(&pool, held), [U256::from(1u8), U256::ZERO]);
    assert!(held.state.witness().is_some(), "x = 5 reaches it");
}

#[test]
fn a_failing_assertion_ends_its_own_path() {
    let code = Asm::default()
        .call(VM, &abi("assertTrue(bool)", &[word(0)]))
        .ret(1);
    let (_, exploration) = run(&code);
    assert!(matches!(
        only(&exploration).outcome,
        Outcome::AssertionFailed { pc: _ }
    ));
}

#[test]
fn a_holding_assertion_continues() {
    let code = Asm::default()
        .call(
            VM,
            &abi(
                "assertEq(uint256,uint256,string)",
                &[word(3), word(3), string("m")],
            ),
        )
        .ret(1);
    let (_, exploration) = run(&code);
    assert!(matches!(
        only(&exploration).outcome,
        Outcome::Halted(Halt::Return(_))
    ));
}

#[test]
fn an_assertion_on_a_symbolic_value_forks() {
    let assert = abi("assertLt(uint256,uint256)", &[word(0), word(10)]);
    let code = Asm::default()
        .call(SVM, &abi("createUint256(string)", &[string("x")]))
        .save(0x40)
        .store(SCRATCH, &assert)
        .push(&[0x40])
        .op(0x51)
        .push_u16(SCRATCH + 4)
        .op(0x52)
        .call_scratch(VM, assert.len())
        .op(0x50)
        .ret(1);
    let (_, exploration) = run(&code);
    let failed = exploration
        .paths
        .iter()
        .filter(|path| matches!(path.outcome, Outcome::AssertionFailed { pc: _ }))
        .count();
    assert_eq!((exploration.paths.len(), failed), (2, 1));
}

#[test]
fn a_narrow_symbolic_value_stays_in_range() {
    let assert = abi("assertLt(uint256,uint256)", &[word(0), word(256)]);
    let code = Asm::default()
        .call(
            SVM,
            &abi("createUint(uint256,string)", &[word(8), string("x")]),
        )
        .save(0x40)
        .store(SCRATCH, &assert)
        .push(&[0x40])
        .op(0x51)
        .push_u16(SCRATCH + 4)
        .op(0x52)
        .call_scratch(VM, assert.len())
        .op(0x50)
        .ret(1);
    let (_, exploration) = run(&code);
    assert!(matches!(
        only(&exploration).outcome,
        Outcome::Halted(Halt::Return(_))
    ));
}

#[test]
fn a_prank_changes_the_caller_of_the_next_call_only() {
    let code = Asm::default()
        .call(VM, &abi("prank(address)", &[Arg::Address(BEEF)]))
        .call(CALLEE, &[])
        .save(0x40)
        .call(CALLEE, &[])
        .ret(3);
    let (pool, exploration) = run(&code);
    let words = returned(&pool, only(&exploration));
    assert_eq!(words[2], U256::from_be_slice(BEEF.as_slice()));
    assert_eq!(words[0], U256::from_be_slice(TEST.as_slice()));
}

#[test]
fn a_prank_holds_only_for_the_contract_that_set_it() {
    const SETTER: Address = address!("0x00000000000000000000000000000000000000d0");
    const OTHER: Address = address!("0x00000000000000000000000000000000000000e0");
    let setter = Asm::default()
        .call(VM, &abi("prank(address)", &[Arg::Address(BEEF)]))
        .ret(0);
    let other = Asm::default().call(CALLEE, &[]).ret(1);
    let code = Asm::default().call(SETTER, &[]).call(OTHER, &[]).ret(1);
    let (pool, exploration) = run_among(
        &code,
        &Artifacts(BTreeMap::new()),
        &[(SETTER, setter), (OTHER, other)],
    );
    assert_eq!(
        returned(&pool, only(&exploration)),
        [U256::from_be_slice(OTHER.as_slice())]
    );
}

#[test]
fn deploy_code_under_a_prank_deploys_from_the_sender_and_spends_it() {
    let code = Asm::default()
        .call(VM, &abi("prank(address)", &[Arg::Address(BEEF)]))
        .call(VM, &abi("deployCode(string)", &[string("src/A.sol:A")]))
        .save(0x40)
        .call(CALLEE, &[])
        .ret(3);
    let (pool, exploration) = run_with(&code, &artifacts());
    let words = returned(&pool, only(&exploration));
    assert_eq!(words[2], U256::from_be_slice(BEEF.create(0).as_slice()));
    assert_eq!(words[0], U256::from_be_slice(TEST.as_slice()));
}

#[test]
fn a_started_prank_lasts_until_it_stops() {
    let code = Asm::default()
        .call(VM, &abi("startPrank(address)", &[Arg::Address(BEEF)]))
        .call(CALLEE, &[])
        .save(0x40)
        .call(CALLEE, &[])
        .save(0x60)
        .call(VM, &abi("stopPrank()", &[]))
        .call(CALLEE, &[])
        .ret(4);
    let (pool, exploration) = run(&code);
    let words = returned(&pool, only(&exploration));
    let (beef, test) = (
        U256::from_be_slice(BEEF.as_slice()),
        U256::from_be_slice(TEST.as_slice()),
    );
    assert_eq!([words[2], words[3], words[0]], [beef, beef, test]);
}

#[test]
fn a_prank_with_an_origin_changes_origin_in_the_call() {
    // ORIGIN PUSH0 MSTORE PUSH1 32 PUSH0 RETURN, at an address of its own.
    let origin_code = Asm::default()
        .call(
            VM,
            &abi(
                "etch(address,bytes)",
                &[
                    Arg::Address(BEEF),
                    Arg::Bytes(vec![0x32, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]),
                ],
            ),
        )
        .call(
            VM,
            &abi(
                "prank(address,address)",
                &[Arg::Address(CALLEE), Arg::Address(CALLEE)],
            ),
        )
        .call(BEEF, &[])
        .ret(1);
    let (pool, exploration) = run(&origin_code);
    assert_eq!(
        returned(&pool, only(&exploration)),
        [U256::from_be_slice(CALLEE.as_slice())]
    );
}

#[test]
fn deal_warp_and_roll_set_what_the_code_reads() {
    let code = Asm::default()
        .call(
            VM,
            &abi("deal(address,uint256)", &[Arg::Address(CALLEE), word(7)]),
        )
        .call(VM, &abi("warp(uint256)", &[word(1000)]))
        .call(VM, &abi("roll(uint256)", &[word(99)]))
        .push(CALLEE.as_slice())
        .op(0x31)
        .op(0x5f)
        .op(0x52)
        .op(0x42)
        .push(&[0x20])
        .op(0x52)
        .op(0x43)
        .push(&[0x40])
        .op(0x52)
        .ret(3);
    let (pool, exploration) = run(&code);
    let words: Vec<u64> = returned(&pool, only(&exploration))
        .into_iter()
        .map(u)
        .collect();
    assert_eq!(words, [7, 1000, 99]);
}

#[test]
fn store_writes_what_load_and_sload_read() {
    let slot = |v| Arg::Word(U256::from(v));
    let code = Asm::default()
        .call(
            VM,
            &abi(
                "store(address,bytes32,bytes32)",
                &[Arg::Address(TEST), slot(1), slot(9)],
            ),
        )
        .call(
            VM,
            &abi("load(address,bytes32)", &[Arg::Address(TEST), slot(1)]),
        )
        .push(&[1])
        .op(0x54)
        .push(&[0x20])
        .op(0x52)
        .ret(2);
    let (pool, exploration) = run(&code);
    let words: Vec<u64> = returned(&pool, only(&exploration))
        .into_iter()
        .map(u)
        .collect();
    assert_eq!(words, [9, 9]);
}

#[test]
fn keys_at_the_cheat_address_leave_the_slot_search_for_later() {
    // A mapping entry solc folded into a constant: the search recovers its input.
    let mut entry = [0u8; 64];
    entry[31] = 3;
    let mapping = U256::from_be_bytes(keccak256(entry).0);
    let mut failed = [0u8; 32];
    failed[..6].copy_from_slice(b"failed");
    let key = || Arg::Word(U256::from_be_bytes(failed));
    let searched = |at: Address| {
        let code = Asm::default()
            .call(
                VM,
                &abi(
                    "store(address,bytes32,bytes32)",
                    &[Arg::Address(at), key(), Arg::Word(U256::from(1u8))],
                ),
            )
            .call(
                VM,
                &abi("load(address,bytes32)", &[Arg::Address(at), key()]),
            )
            .ret(1);
        let mut pool = ExprPool::new();
        pool.search_slots_later(vec![mapping]);
        let (pool, exploration) = run_from(
            pool,
            &code,
            &Artifacts(BTreeMap::new()),
            &[],
            &Config::default(),
        );
        assert_eq!(returned(&pool, only(&exploration)), [U256::from(1u8)]);
        pool.keccak_base(mapping).is_some()
    };
    // ds-test's `failed` flag at the cheat address is no folded slot; the same key at
    // the test contract may be one, so it starts the search.
    assert!(!searched(VM));
    assert!(searched(TEST));
}

#[test]
fn etch_puts_code_at_an_address() {
    let code = Asm::default()
        .call(
            VM,
            &abi(
                "etch(address,bytes)",
                &[Arg::Address(BEEF), Arg::Bytes(RETURNS_42.to_vec())],
            ),
        )
        .call(BEEF, &[])
        .ret(1);
    let (pool, exploration) = run(&code);
    assert_eq!(returned(&pool, only(&exploration)), [U256::from(42u8)]);
}

/// Initcode that deploys `runtime`, at most 32 bytes.
fn initcode_for(runtime: &[u8]) -> Vec<u8> {
    let len = u8::try_from(runtime.len()).unwrap();
    let mut code = vec![0x5f + len];
    code.extend_from_slice(runtime);
    code.extend_from_slice(&[0x5f, 0x52, 0x60, len, 0x60, 32 - len, 0xf3]);
    code
}

fn artifacts() -> Artifacts {
    Artifacts(BTreeMap::from([(
        String::from("src/A.sol:A"),
        initcode_for(RETURNS_42),
    )]))
}

#[test]
fn deploy_code_creates_from_the_calling_contract() {
    let code = Asm::default()
        .call(VM, &abi("deployCode(string)", &[string("src/A.sol:A")]))
        .ret(1);
    let (pool, exploration) = run_with(&code, &artifacts());
    let path = only(&exploration);
    let created = TEST.create(1);
    assert_eq!(
        returned(&pool, path),
        [U256::from_be_slice(created.as_slice())]
    );
    assert_eq!(path.state.code(created), Some(RETURNS_42));
}

#[test]
fn deploy_code_with_a_salt_uses_create2() {
    let salt = U256::from(7u8);
    let code = Asm::default()
        .call(
            VM,
            &abi(
                "deployCode(string,bytes32)",
                &[string("src/A.sol:A"), Arg::Word(salt)],
            ),
        )
        .ret(1);
    let (pool, exploration) = run_with(&code, &artifacts());
    let created = TEST.create2(
        salt.to_be_bytes::<32>(),
        keccak256(initcode_for(RETURNS_42)),
    );
    assert_eq!(
        returned(&pool, only(&exploration)),
        [U256::from_be_slice(created.as_slice())]
    );
}

#[test]
fn deploy_code_appends_the_constructor_arguments() {
    // CODESIZE PUSH0 MSTORE PUSH1 32 PUSH0 RETURN: deploys its own size as a word.
    let initcode = vec![0x38, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];
    let host = Artifacts(BTreeMap::from([(String::from("src/B.sol:B"), initcode)]));
    let code = Asm::default()
        .call(
            VM,
            &abi(
                "deployCode(string,bytes)",
                &[string("src/B.sol:B"), Arg::Bytes(vec![0xaa; 5])],
            ),
        )
        .ret(1);
    let (_, exploration) = run_with(&code, &host);
    let deployed = only(&exploration).state.code(TEST.create(1)).unwrap();
    assert_eq!(U256::from_be_slice(deployed), U256::from(7 + 5));
}

#[test]
fn deploy_code_of_a_missing_artifact_is_stuck() {
    let code = Asm::default()
        .call(
            VM,
            &abi("deployCode(string)", &[string("src/Missing.sol:M")]),
        )
        .ret(1);
    let (_, exploration) = run_with(&code, &artifacts());
    assert_eq!(
        stuck_reason(&exploration),
        StuckReason::MissingArtifact(String::from("src/Missing.sol:M"))
    );
}

#[test]
fn deploy_code_reverts_when_the_initcode_reverts() {
    // PUSH0 PUSH0 REVERT
    let host = Artifacts(BTreeMap::from([(
        String::from("src/R.sol:R"),
        vec![0x5f, 0x5f, 0xfd],
    )]));
    let code = Asm::default()
        .call_flag(VM, &abi("deployCode(string)", &[string("src/R.sol:R")]))
        .op(0x5f)
        .op(0x52)
        .ret(1);
    let (pool, exploration) = run_with(&code, &host);
    assert_eq!(returned(&pool, only(&exploration)), [U256::ZERO]);
}

#[test]
fn deploy_code_takes_arguments_value_and_salt_in_order() {
    let deploy = abi(
        "deployCode(string,bytes,uint256,bytes32)",
        &[
            string("src/A.sol:A"),
            Arg::Bytes(vec![0xaa; 4]),
            word(3),
            word(5),
        ],
    );
    let code = Asm::default()
        .call(
            VM,
            &abi("deal(address,uint256)", &[Arg::Address(TEST), word(10)]),
        )
        .call(VM, &deploy)
        .op(0x5f)
        .op(0x51)
        .op(0x31)
        .push(&[0x20])
        .op(0x52)
        .ret(2);
    let (pool, exploration) = run_with(&code, &artifacts());
    let mut initcode = initcode_for(RETURNS_42);
    initcode.extend([0xaa; 4]);
    let created = TEST.create2(B256::from(U256::from(5u8)), keccak256(&initcode));
    assert_eq!(
        returned(&pool, only(&exploration)),
        [U256::from_be_slice(created.as_slice()), U256::from(3u8)]
    );
}

/// Whether `deployCode(string,uint256)` with `value` succeeds after `setup`, when the
/// artifact is `initcode`.
fn deploys(setup: &mut Asm, value: u64, initcode: Vec<u8>) -> Exploration {
    let host = Artifacts(BTreeMap::from([(String::from("src/A.sol:A"), initcode)]));
    let deploy = abi(
        "deployCode(string,uint256)",
        &[string("src/A.sol:A"), word(value)],
    );
    let code = setup.call_flag(VM, &deploy).op(0x5f).op(0x52).ret(1);
    run_with(&code, &host).1
}

fn succeeded(exploration: &Exploration) -> bool {
    let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &only(exploration).outcome else {
        panic!("expected a return, got {:?}", only(exploration).outcome);
    };
    data.last() == Some(&ouroboros_evm::Byte::Concrete(1))
}

#[test]
fn deploy_code_fails_without_the_balance_to_send() {
    assert!(!succeeded(&deploys(
        &mut Asm::default(),
        1,
        initcode_for(RETURNS_42)
    )));
    let mut funded = Asm::default();
    funded.call(
        VM,
        &abi("deal(address,uint256)", &[Arg::Address(TEST), word(1)]),
    );
    assert!(succeeded(&deploys(
        &mut funded,
        1,
        initcode_for(RETURNS_42)
    )));
}

#[test]
fn deploy_code_fails_past_the_initcode_limit() {
    let padded = |size: usize| {
        let mut code = initcode_for(RETURNS_42);
        code.resize(size, 0);
        code
    };
    assert!(succeeded(&deploys(
        &mut Asm::default(),
        0,
        padded(MAX_INITCODE_SIZE)
    )));
    assert!(!succeeded(&deploys(
        &mut Asm::default(),
        0,
        padded(MAX_INITCODE_SIZE + 1)
    )));
}

#[test]
fn deploy_code_fails_in_a_static_call() {
    const VIEW: Address = address!("0x00000000000000000000000000000000000000d0");
    let view = Asm::default()
        .call_flag(VM, &abi("deployCode(string)", &[string("src/A.sol:A")]))
        .op(0x5f)
        .op(0x52)
        .ret(1);
    // STATICCALL the contract that deploys, keeping the flag it returns.
    let code = Asm::default()
        .push(&[32])
        .op(0x5f)
        .op(0x5f)
        .op(0x5f)
        .push(VIEW.as_slice())
        .op(0x5a)
        .op(0xfa)
        .op(0x50)
        .ret(1);
    let (pool, exploration) = run_among(&code, &artifacts(), &[(VIEW, view)]);
    assert_eq!(returned(&pool, only(&exploration)), [U256::ZERO]);
}

#[test]
fn deploy_code_from_a_symbolic_balance_sends_only_nothing() {
    let deal = abi("deal(address,uint256)", &[Arg::Address(TEST), word(0)]);
    let mut setup = Asm::default();
    setup
        .call(SVM, &abi("createUint256(string)", &[string("b")]))
        .store(SCRATCH, &deal)
        .op(0x5f)
        .op(0x51)
        .push_u16(SCRATCH + 36)
        .op(0x52)
        .call_scratch(VM, deal.len())
        .op(0x50);
    let mut again = Asm(setup.0.clone());
    assert!(succeeded(&deploys(&mut setup, 0, initcode_for(RETURNS_42))));
    assert_eq!(
        stuck_reason(&deploys(&mut again, 1, initcode_for(RETURNS_42))),
        StuckReason::SymbolicCheatArgument
    );
}

#[test]
fn a_symbol_name_keeps_letters_digits_and_underscores() {
    let names = |label: &str| {
        let code = Asm::default()
            .call(SVM, &abi("createUint256(string)", &[string(label)]))
            .ret(1);
        let (pool, exploration) = run(&code);
        let created = var_of(&only(&exploration).state.created()[0]);
        let [var] = pool.free_vars(created)[..] else {
            panic!("one variable");
        };
        pool.var_name(var).split('#').next().unwrap().to_owned()
    };
    assert_eq!(names("a-b_1"), "a_b_1");
    assert_eq!(names(""), "svm");
}

#[test]
fn get_code_returns_the_creation_code() {
    let code = Asm::default()
        .store(SCRATCH, &abi("getCode(string)", &[string("src/A.sol:A")]))
        // Copy all of what it returns: offset, length, then the code.
        .push(&[96])
        .op(0x5f)
        .push(&[132])
        .push_u16(SCRATCH)
        .op(0x5f)
        .push(VM.as_slice())
        .op(0x5a)
        .op(0xf1)
        .op(0x50)
        .op(0x3d)
        .push(&[0x60])
        .op(0x52)
        .ret(4);
    let (pool, exploration) = run_with(&code, &artifacts());
    let words = returned(&pool, only(&exploration));
    let initcode = initcode_for(RETURNS_42);
    assert_eq!(words[..2], [U256::from(32u8), U256::from(initcode.len())]);
    // The offset, the length and the code padded to a word.
    assert_eq!(words[3], U256::from(96u8));
    let mut first = [0u8; 32];
    first[..initcode.len()].copy_from_slice(&initcode);
    assert_eq!(words[2], U256::from_be_bytes(first));
}

#[test]
fn create_bytes_returns_symbolic_bytes_of_its_size() {
    let code = Asm::default()
        .store(
            SCRATCH,
            &abi("createBytes(uint256,string)", &[word(3), string("b")]),
        )
        .push(&[96])
        .op(0x5f)
        .push(&[132])
        .push_u16(SCRATCH)
        .op(0x5f)
        .push(SVM.as_slice())
        .op(0x5a)
        .op(0xf1)
        .op(0x50)
        .ret(2);
    let (pool, exploration) = run(&code);
    let path = only(&exploration);
    assert_eq!(returned(&pool, path), [U256::from(32u8), U256::from(3u8)]);
    assert_eq!(path.state.created().len(), 1);
}

#[test]
fn create_bytes_past_the_memory_cap_halts() {
    let size = Config::default().memory_limit.get() + 1;
    let code = Asm::default()
        .call(
            SVM,
            &abi(
                "createBytes(uint256,string)",
                &[Arg::Word(U256::from(size)), string("b")],
            ),
        )
        .ret(1);
    let (_, exploration) = run(&code);
    assert_eq!(
        only(&exploration).outcome,
        Outcome::Halted(Halt::MemoryLimit)
    );
}

#[test]
fn a_dynamic_argument_longer_than_the_call_reverts_as_forge() {
    let mut data = abi("deployCode(string)", &[string("src/A.sol:A")]);
    // The length word, after the selector and the offset.
    data[4 + 32..4 + 64].copy_from_slice(&U256::from(u64::MAX).to_be_bytes::<32>());
    let code = Asm::default().call_flag(VM, &data).bubble().ret(1);
    let (_, exploration) = run_with(&code, &artifacts());
    let overrun = [CHEATCODE_ERROR.to_vec(), abi_string(ouroboros_evm::OVERRUN)].concat();
    let Outcome::Halted(Halt::Revert(ReturnData::Bytes(reverted))) = &only(&exploration).outcome
    else {
        panic!("{:?}", only(&exploration).outcome);
    };
    let reverted: Vec<u8> = reverted.iter().filter_map(|byte| byte.concrete()).collect();
    assert_eq!(reverted, overrun);
}

#[test]
fn create_int_of_any_width_sign_extends() {
    let code = Asm::default()
        .call(
            SVM,
            &abi("createInt(uint256,string)", &[word(12), string("x")]),
        )
        .ret(1);
    let (pool, exploration) = run(&code);
    let path = only(&exploration);
    let [var] = pool.free_vars(var_of(&path.state.created()[0]))[..] else {
        panic!("one variable");
    };
    let Sort::BitVec(width) = pool.var_sort(var) else {
        panic!("a bitvector");
    };
    let under = |value: u16| {
        let mut model = Model::new();
        model
            .assign(
                &pool,
                var,
                Value::Bv {
                    value: U256::from(value),
                    width,
                },
            )
            .unwrap();
        words_under(&pool, path, &model)
    };
    assert_eq!(under(0x7ff), [U256::from(2047u16)]);
    assert_eq!(under(0x800), [U256::ZERO - U256::from(2048u16)]);
}

#[test]
fn symbolic_storage_reads_a_fresh_value() {
    let code = Asm::default()
        .call(
            SVM,
            &abi("enableSymbolicStorage(address)", &[Arg::Address(TEST)]),
        )
        .push(&[5])
        .op(0x54)
        .op(0x5f)
        .op(0x52)
        .ret(1);
    let (_, exploration) = run(&code);
    let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &only(&exploration).outcome else {
        panic!("expected a return");
    };
    assert!(data.iter().any(|byte| byte.concrete().is_none()));
}

#[test]
fn an_unknown_cheat_is_stuck() {
    let code = Asm::default().call(VM, &abi("ffi(string[])", &[])).ret(1);
    let (_, exploration) = run(&code);
    let selector: [u8; 4] = keccak256("ffi(string[])")[..4].try_into().unwrap();
    assert_eq!(
        stuck_reason(&exploration),
        StuckReason::UnsupportedCheatcode {
            address: VM,
            selector
        }
    );
}

/// The data a call that `code` makes reverts with, bubbled up.
fn reverted_with(code: &[u8]) -> Vec<u8> {
    let (_, exploration) = run(code);
    let Outcome::Halted(Halt::Revert(ReturnData::Bytes(reverted))) = &only(&exploration).outcome
    else {
        panic!("{:?}", only(&exploration).outcome);
    };
    reverted
        .iter()
        .map(|byte| byte.concrete().unwrap())
        .collect()
}

#[test]
fn a_selector_that_is_no_cheat_reverts_at_the_cheat_address_as_forge() {
    // What forge 1.9.0 returned for `onERC721Received(address(1), address(2), 3, "")` sent
    // to the cheat address.
    let forge = alloy_primitives::hex!(
        "eeaa9e6f0000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000008e756e6b6e6f776e206368656174636f646520776974682073656c6563746f7220307831353062376130323b20796f75206d617920686176652061206d69736d61746368206265747765656e207468652060566d6020696e7465726661636520286c696b656c7920696e2060666f7267652d737464602920616e64207468652060666f726765602076657273696f6e000000000000000000000000000000000000"
    );
    let callback = abi(
        "onERC721Received(address,address,uint256,bytes)",
        &[word(1), word(2), word(3), Arg::Bytes(Vec::new())],
    );
    let code = Asm::default().call_flag(VM, &callback).bubble().ret(1);
    assert_eq!(reverted_with(&code), forge);
    // And for no selector, then two bytes of one.
    let empty = alloy_primitives::hex!(
        "eeaa9e6f0000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000001f7479706520636865636b206661696c656420666f722022566d43616c6c732200"
    );
    let code = Asm::default().call_flag(VM, &[]).bubble().ret(1);
    assert_eq!(reverted_with(&code), empty);
    let short = alloy_primitives::hex!(
        "eeaa9e6f0000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000002f7479706520636865636b206661696c656420666f722022566d43616c6c7322207769746820646174613a20313233340000000000000000000000000000000000"
    );
    let code = Asm::default().call_flag(VM, &[0x12, 0x34]).bubble().ret(1);
    assert_eq!(reverted_with(&code), short);
    // The svm address, whose cheats are halmos's, which stops the run instead.
    let code = Asm::default().call_flag(SVM, &callback).bubble().ret(1);
    let (_, exploration) = run(&code);
    assert_eq!(
        stuck_reason(&exploration),
        StuckReason::UnsupportedCheatcode {
            address: SVM,
            selector: [0x15, 0x0b, 0x7a, 0x02]
        }
    );
}

#[test]
fn a_cheat_needing_a_concrete_address_is_stuck_on_a_symbolic_one() {
    // `setArbitraryStorage` keys its marks by a concrete address; `store`, `load` and `etch`
    // split on symbolic ones.
    let store = abi("setArbitraryStorage(address)", &[Arg::Address(CALLEE)]);
    let code = Asm::default()
        .call(SVM, &abi("createAddress(string)", &[string("a")]))
        .store(SCRATCH, &store)
        .op(0x5f)
        .op(0x51)
        .push_u16(SCRATCH + 4)
        .op(0x52)
        .call_scratch(VM, store.len())
        .op(0x50)
        .ret(1);
    let (_, exploration) = run(&code);
    assert_eq!(
        stuck_reason(&exploration),
        StuckReason::SymbolicCheatArgument
    );
}

#[test]
fn a_creating_transaction_runs_cheats_from_its_initcode() {
    let mut pool = ExprPool::new();
    let env = Env {
        address: CALLEE,
        accounts: BTreeMap::from([(BEEF, account(&[]))]),
        ..Env::default()
    };
    let state = State::new(&mut pool, &Program::decode(&[]), &env);
    let initcode = Asm::default()
        .call(VM, &abi("assertTrue(bool)", &[word(0)]))
        .ret(1);
    let tx = TxInput {
        caller: Input::Concrete(BEEF),
        origin: Input::Concrete(BEEF),
        callvalue: Input::Concrete(U256::ZERO),
        gasprice: U256::ZERO,
        to: To::Create { initcode },
    };
    let exploration = explore_tx(&mut pool, &state, &tx, &Config::default(), &artifacts());
    assert!(matches!(
        only(&exploration).outcome,
        Outcome::AssertionFailed { pc: _ }
    ));
}

#[test]
fn the_cheat_accounts_have_the_code_hashes_forge_and_halmos_give() {
    let code = Asm::default()
        .push(VM.as_slice())
        .op(0x3f)
        .op(0x5f)
        .op(0x52)
        .push(SVM.as_slice())
        .op(0x3f)
        .push(&[0x20])
        .op(0x52)
        .push(SVM.as_slice())
        .op(0x3b)
        .push(&[0x40])
        .op(0x52)
        .ret(3);
    let (pool, exploration) = run_among(
        &code,
        &Artifacts(BTreeMap::new()),
        &[(VM, vec![0x00]), (SVM, vec![0x00])],
    );
    let forge = U256::from_be_bytes(alloy_primitives::hex!(
        "b0450508e5a2349057c3b4c9c84524d62be4bb17e565dbe2df34725a26872291"
    ));
    assert_eq!(
        returned(&pool, only(&exploration)),
        [forge, U256::ZERO, U256::from(1u8)]
    );
}

fn var_of(created: &Created) -> ExprId {
    match created {
        Created::Var(var) | Created::Bytes { array: var, .. } => *var,
        Created::Calldata { .. }
        | Created::Storage { .. }
        | Created::Random { .. }
        | Created::StorageSnapshot(_)
        | Created::StateSnapshot(_)
        | Created::Reentry { .. }
        | Created::ArbitraryStorage { .. }
        | Created::GasAssumed(_)
        | Created::PreimageAssumed(_) => panic!("a variable"),
    }
}

/// Offers `createCalldata` three one-byte calls, `a()`, `b()` and `c()`.
struct Choices;

impl Host for Choices {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn calldata(
        &self,
        _pool: &mut ExprPool,
        target: &CalldataTarget,
        _include_view: bool,
        _prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        let expected = CalldataTarget::Name {
            file: None,
            contract: String::from("X"),
        };
        if *target != expected {
            return Err(format!("asked for {target:?}"));
        }
        Ok(["a()", "b()", "c()"]
            .into_iter()
            .zip(0u8..)
            .map(|(signature, byte)| CalldataChoice {
                signature: signature.into(),
                bytes: vec![ouroboros_evm::Byte::Concrete(byte)].into(),
                condition: None,
            })
            .collect())
    }
}

fn picked(path: &Path) -> Vec<&str> {
    path.state
        .created()
        .iter()
        .map(|created| match created {
            Created::Calldata { signature, .. } => &**signature,
            Created::Var(_)
            | Created::Bytes { .. }
            | Created::Storage { .. }
            | Created::Random { .. }
            | Created::StorageSnapshot(_)
            | Created::StateSnapshot(_)
            | Created::Reentry { .. }
            | Created::ArbitraryStorage { .. }
            | Created::GasAssumed(_)
            | Created::PreimageAssumed(_) => "not calldata",
        })
        .collect()
}

#[test]
fn create_calldata_follows_each_choice_in_order() {
    let code = Asm::default()
        .call(SVM, &abi("createCalldata(string)", &[string("X")]))
        .ret(1);
    let (_, exploration) = run_with(&code, &Choices);
    let picks: Vec<Vec<&str>> = exploration.paths.iter().map(picked).collect();
    assert_eq!(picks, [["a()"], ["b()"], ["c()"]]);
    for path in &exploration.paths {
        assert!(
            matches!(path.outcome, Outcome::Halted(Halt::Return(_))),
            "{path:?}"
        );
    }
}

/// Offers one call with a new variable each time it is asked, and counts the times.
#[derive(Default)]
struct Counting(std::cell::Cell<usize>);

impl Host for Counting {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn calldata(
        &self,
        pool: &mut ExprPool,
        _target: &CalldataTarget,
        _include_view: bool,
        prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        self.0.set(self.0.get() + 1);
        let byte = pool.fresh_var(prefix, Sort::BitVec(Width::BYTE));
        Ok(vec![CalldataChoice {
            signature: "a()".into(),
            bytes: vec![ouroboros_evm::Byte::Symbolic(byte)].into(),
            condition: None,
        }])
    }
}

#[test]
fn paths_share_the_calls_offered_and_one_paths_calls_differ() {
    // Two paths meet the first cheat, and each then calls it again.
    let mut code = splits_around_create_calldata(0);
    code.truncate(code.len() - Asm::default().ret(1).len());
    let mut asm = Asm(code);
    asm.call(SVM, &abi("createCalldata(string)", &[string("X")]));
    let host = Counting::default();
    let (_, exploration) = run_with(&asm.ret(1), &host);
    assert_eq!(exploration.paths.len(), 2);
    assert_eq!(host.0.get(), 2, "one offer for each call's place on a path");
    let calls = |path: &Path| -> Vec<Created> { path.state.created().to_vec() };
    let made: Vec<Vec<Created>> = exploration.paths.iter().map(calls).collect();
    assert_eq!(made.first(), made.last());
    let [_, first, second] = made.first().unwrap().as_slice() else {
        panic!("{made:?}");
    };
    assert_ne!(first, second);
}

/// The next transaction after one that reverted names its calls from the start again, while the
/// constraints of the reverted one stay: it must not meet its variables.
#[test]
fn a_call_after_a_reverted_transaction_is_offered_anew() {
    let mut code = Asm::default();
    code.call(SVM, &abi("createCalldata(string)", &[string("X")]))
        .push(&[0])
        .push(&[0])
        .op(0xfd);
    let host = Counting::default();
    let mut pool = ExprPool::new();
    let env = Env {
        address: TEST,
        accounts: BTreeMap::new(),
        ..Env::default()
    };
    let start = State::new(&mut pool, &Program::decode(&code.0), &env);
    let tx = TxInput::new(&env);
    let mut run = |state: &State| {
        let exploration = explore_tx(&mut pool, state, &tx, &Config::default(), &host);
        let [path] = exploration.paths.as_slice() else {
            panic!("{exploration:?}");
        };
        assert!(
            matches!(path.outcome, Outcome::Halted(Halt::Revert(_))),
            "{path:?}"
        );
        path.state.clone()
    };
    let first = run(&start);
    let second = run(&first.clone().reverted_to(&start));
    assert_eq!(second.created().len(), 1);
    assert_ne!(first.created(), second.created());
}

#[test]
fn paths_share_the_inputs_they_make_and_one_paths_inputs_differ() {
    // Two paths make the same three values, the split before them.
    let mut asm = Asm(splits_around_create_calldata(0));
    asm.0.truncate(asm.0.len() - Asm::default().ret(1).len());
    for _ in 0..2 {
        asm.call(SVM, &abi("createUint256(string)", &[string("x")]));
    }
    asm.call(
        SVM,
        &abi("createBytes(uint256,string)", &[word(3), string("x")]),
    );
    let (_, exploration) = run_with(&asm.ret(1), &Counting::default());
    let [a, b] = exploration.paths.as_slice() else {
        panic!("{exploration:?}");
    };
    assert_eq!(a.state.created(), b.state.created());
    let [
        ..,
        Created::Var(first),
        Created::Var(second),
        Created::Bytes { array, .. },
    ] = a.state.created()
    else {
        panic!("{:?}", a.state.created());
    };
    assert_ne!(first, second);
    assert_ne!(first, array);
}

#[test]
fn paths_share_the_calls_execute_from_here_offers() {
    let mut code = splits_around_create_calldata(0);
    code.truncate(code.len() - Asm::default().ret(1).len());
    let mut asm = Asm(code);
    asm.call(SVM, &abi("executeFromHere()", &[]));
    let host = Counting::default();
    let config = Config {
        reentry_depth: 1,
        ..Config::default()
    };
    run_in(&asm.ret(1), &host, &[], &config);
    // One for `createCalldata`, whose second time is from inside the callback, and one for the
    // callback itself.
    assert_eq!(host.0.get(), 3);
}

/// Splits on `x`'s top bit, calls `createCalldata`, then splits on `forks` more bits of `x`.
fn splits_around_create_calldata(forks: u8) -> Vec<u8> {
    let mut code = Asm::default();
    code.call(SVM, &abi("createUint256(string)", &[string("x")]))
        .save(0x40);
    let split = |code: &mut Asm, bit: u8| {
        let after = u16::try_from(code.0.len() + 13).unwrap();
        // PUSH1 1, x >> bit, AND, PUSH2 after, JUMPI, JUMPDEST
        code.push(&[1])
            .push(&[0x40])
            .op(0x51)
            .push(&[bit])
            .op(0x1c)
            .op(0x16)
            .push_u16(after)
            .op(0x57)
            .op(0x5b);
        assert_eq!(code.0.len(), usize::from(after) + 1);
    };
    split(&mut code, 255);
    code.call(SVM, &abi("createCalldata(string)", &[string("X")]));
    for bit in 0..forks {
        split(&mut code, bit);
    }
    code.ret(1)
}

/// Each path's function and the sides of its forks, in the order they ended. `stop` builds
/// `extra` expressions each time it is asked.
fn picks_and_sides(code: &[u8], extra: usize) -> Vec<(String, Vec<ExprId>)> {
    let env = Env {
        address: TEST,
        accounts: BTreeMap::new(),
        ..Env::default()
    };
    let config = Config {
        merge_diamonds: false,
        ..Config::default()
    };
    let mut pool = ExprPool::new();
    let state = State::new(&mut pool, &Program::decode(code), &env);
    let exploration = explore_tx_until(
        &mut pool,
        &state,
        &TxInput::new(&env),
        &config,
        &Choices,
        &mut |pool, _| {
            for _ in 0..extra {
                pool.fresh_var("stop", Sort::Bool);
            }
            false
        },
    );
    (exploration.paths.iter())
        .map(|path| {
            let [_, function] = picked(path)[..] else {
                panic!("{path:?}");
            };
            (function.to_owned(), path.state.constraints().to_vec())
        })
        .collect()
}

#[test]
fn functions_taking_turns_lose_no_path() {
    let paths = picks_and_sides(&splits_around_create_calldata(11), 0);
    // Both sides of the split before the call, each function, both sides of each after it.
    assert_eq!(paths.len(), 2 * 3 * (1 << 11));
    let distinct: std::collections::BTreeSet<_> = paths.iter().collect();
    assert_eq!(distinct.len(), paths.len());
    let functions: Vec<&str> = paths
        .iter()
        .map(|(function, _)| function.as_str())
        .collect();
    let turns = functions.chunk_by(|a, b| a == b).count();
    assert!(turns > 3, "{turns} turns");
}

/// How much `stop` builds depends on when the solvers answer.
#[test]
fn what_stop_builds_changes_no_turn() {
    let code = splits_around_create_calldata(11);
    let functions = |extra| -> Vec<String> {
        (picks_and_sides(&code, extra).into_iter())
            .map(|(function, _)| function)
            .collect()
    };
    assert_eq!(functions(0), functions(3));
}

#[test]
fn create_calldata_choices_count_toward_the_path_limit() {
    let code = Asm::default()
        .call(SVM, &abi("createCalldata(string)", &[string("X")]))
        .ret(1);
    let config = Config {
        path_limit: 2,
        ..Config::default()
    };
    let (_, exploration) = run_in(&code, &Choices, &[], &config);
    let outcomes: Vec<(Vec<&str>, bool)> = exploration
        .paths
        .iter()
        .map(|path| {
            let limited = matches!(
                &path.outcome,
                Outcome::Stuck(stuck) if stuck.reason == StuckReason::PathLimit
            );
            (picked(path), limited)
        })
        .collect();
    // The third choice is cut off before it is picked.
    assert_eq!(
        outcomes,
        [(vec![], true), (vec!["a()"], false), (vec!["b()"], false)]
    );
}

#[test]
fn create_calldata_without_contract_abis_is_stuck() {
    let code = Asm::default()
        .call(
            SVM,
            &abi("createCalldata(string,bool)", &[string("X"), word(1)]),
        )
        .ret(1);
    let (_, exploration) = run(&code);
    assert!(
        matches!(
            &only(&exploration).outcome,
            Outcome::Stuck(stuck) if matches!(stuck.reason, StuckReason::Calldata(_))
        ),
        "{exploration:?}"
    );
}

/// Offers `executeFromHere` one handler function, `hit()`.
struct Handler;

impl Host for Handler {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn calldata(
        &self,
        _pool: &mut ExprPool,
        target: &CalldataTarget,
        _include_view: bool,
        _prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        if !matches!(target, CalldataTarget::Handler { .. }) {
            return Err(format!("asked for {target:?}"));
        }
        Ok(vec![CalldataChoice {
            signature: "hit()".into(),
            bytes: vec![ouroboros_evm::Byte::Concrete(0xaa)].into(),
            condition: None,
        }])
    }
}

#[test]
fn execute_from_here_returns_at_once_at_the_call_depth_limit() {
    // Calls itself until the call fails 1024 frames down; that frame runs executeFromHere
    // and returns 7, which every frame above returns in turn.
    let mut code = Asm::default();
    // PUSH1 32 PUSH0 PUSH0 PUSH0 PUSH0 ADDRESS GAS CALL
    code.push(&[32])
        .op(0x5f)
        .op(0x5f)
        .op(0x5f)
        .op(0x5f)
        .op(0x30)
        .op(0x5a)
        .op(0xf1);
    let mut failed = Asm::default();
    failed
        .call(SVM, &abi("executeFromHere()", &[]))
        .push(&[7])
        .op(0x5f)
        .op(0x52);
    let failed = failed.0;
    let tail = u16::try_from(code.0.len() + 4 + failed.len()).unwrap();
    // JUMPI past the failed call's code, to a JUMPDEST
    code.push(&tail.to_be_bytes()).op(0x57);
    code.0.extend(failed);
    let code = code.op(0x5b).ret(1);
    let (pool, exploration) = run_with(&code, &Handler);
    let reentries: Vec<Option<&str>> = exploration
        .paths
        .iter()
        .map(|path| {
            assert_eq!(returned(&pool, path), [U256::from(7u8)], "{path:?}");
            let [
                Created::Reentry {
                    call,
                    bounded: false,
                },
            ] = path.state.created()
            else {
                panic!("one unbounded reentry, got {:?}", path.state.created());
            };
            call.as_ref().map(|(signature, _)| &**signature)
        })
        .collect();
    // The path that chose hit() records no call, since none could start.
    assert_eq!(reentries, [None, None]);
}

/// Offers `executeFromHere` three functions, the second under a condition that never holds.
struct Handlers;

impl Host for Handlers {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn calldata(
        &self,
        pool: &mut ExprPool,
        _target: &CalldataTarget,
        _include_view: bool,
        _prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        let never = pool.bool_const(false);
        Ok([("a()", None), ("b()", Some(never)), ("c()", None)]
            .into_iter()
            .zip(0u8..)
            .map(|((signature, condition), byte)| CalldataChoice {
                signature: signature.into(),
                bytes: vec![ouroboros_evm::Byte::Concrete(byte)].into(),
                condition,
            })
            .collect())
    }
}

/// Calls `executeFromHere`, whose call back to the code stops at once.
fn reentering() -> Vec<u8> {
    let mut body = Asm::default();
    let body = body.call(SVM, &abi("executeFromHere()", &[])).ret(1);
    // CALLER ADDRESS EQ, then JUMPI past the body, to JUMPDEST STOP.
    let mut code = Asm::default();
    code.op(0x33).op(0x30).op(0x14);
    let tail = u16::try_from(code.0.len() + 4 + body.len()).unwrap();
    code.push(&tail.to_be_bytes()).op(0x57);
    code.0.extend(body);
    code.op(0x5b).op(0x00);
    code.0
}

#[test]
fn execute_from_here_runs_each_call_offered_and_then_none() {
    let (_, exploration) = run_with(&reentering(), &Handlers);
    let calls: Vec<Option<(&str, &[ouroboros_evm::Byte])>> = exploration
        .paths
        .iter()
        .map(|path| {
            assert!(
                matches!(path.outcome, Outcome::Halted(Halt::Return(_))),
                "{path:?}"
            );
            let [
                Created::Reentry {
                    call,
                    bounded: false,
                },
            ] = path.state.created()
            else {
                panic!("one unbounded reentry, got {:?}", path.state.created());
            };
            call.as_ref()
                .map(|(signature, bytes)| (&**signature, &**bytes))
        })
        .collect();
    let byte = |byte| [ouroboros_evm::Byte::Concrete(byte)];
    assert_eq!(
        calls,
        [
            Some(("a()", byte(0).as_slice())),
            Some(("c()", byte(2).as_slice())),
            None
        ]
    );
}

/// Offers several calls of one function, one under a condition, and one of another.
struct Overloads;

impl Host for Overloads {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn calldata(
        &self,
        pool: &mut ExprPool,
        _target: &CalldataTarget,
        _include_view: bool,
        _prefix: &str,
    ) -> Result<Vec<CalldataChoice>, String> {
        let open = pool.fresh_var("open", Sort::Bool);
        let calls = [
            ("a()", None),
            ("a()", None),
            ("a()", Some(open)),
            ("a()", None),
            ("a()", None),
            ("b()", None),
        ];
        Ok((calls.into_iter().zip(0u8..))
            .map(|((signature, condition), byte)| CalldataChoice {
                signature: signature.into(),
                bytes: vec![ouroboros_evm::Byte::Concrete(byte)].into(),
                condition,
            })
            .collect())
    }
}

#[test]
fn paths_of_one_pick_wait_as_if_each_were_its_own() {
    // The calls in the order their paths ended, and how many paths were left waiting.
    let run = |hunt| {
        let config = Config {
            hunt,
            ..Config::default()
        };
        let (_, exploration) = run_in(&reentering(), &Overloads, &[], &config);
        let calls: Vec<Option<ouroboros_evm::Byte>> = (exploration.paths.iter())
            .map(|path| match path.state.created() {
                [Created::Reentry { call, bounded: _ }] => call.as_ref().map(|(_, bytes)| bytes[0]),
                other => panic!("one reentry, got {other:?}"),
            })
            .collect();
        (calls, exploration.dropped)
    };
    let calls = |bytes: &[Option<u8>]| -> Vec<Option<ouroboros_evm::Byte>> {
        (bytes.iter())
            .map(|byte| byte.map(ouroboros_evm::Byte::Concrete))
            .collect()
    };
    let offered = [Some(0), Some(1), Some(2), Some(3), Some(4), Some(5), None];
    assert_eq!(run(None), (calls(&offered), 0));
    // By turns the newest, the oldest and the one where fewest were started.
    let hunted = [Some(0), None, Some(5), Some(1), Some(4), Some(3), Some(2)];
    assert_eq!(run(Some(u64::MAX)), (calls(&hunted), 0));
    let mut cut = Vec::new();
    for most in 3..20 {
        let (ended, dropped) = run(Some(most));
        assert_eq!(ended, calls(&hunted)[..ended.len()], "{most} steps");
        assert_eq!(ended.len() + dropped, hunted.len(), "{most} steps");
        cut.push(dropped);
    }
    cut.dedup();
    assert_eq!(cut, [5, 4, 3, 2, 1, 0]);
}

#[test]
fn nested_panics_belong_to_the_transaction_they_happened_in() {
    // CALLEE reverts with Panic(1); the test contract calls it and returns all the same.
    let mut panics = Asm::default();
    panics
        .store(0, &abi("Panic(uint256)", &[word(1)]))
        .push(&[36])
        .op(0x5f)
        .op(0xfd);
    let code = Asm::default().call(CALLEE, &[]).ret(1);
    let host = Artifacts(BTreeMap::new());
    let (mut pool, exploration) = run_among(&code, &host, &[(CALLEE, panics.0)]);
    let first = only(&exploration);
    assert!(
        matches!(first.outcome, Outcome::Halted(Halt::Return(_))),
        "{first:?}"
    );
    assert_eq!(first.state.nested_panics().len(), 1);
    let from = |to| TxInput {
        caller: Input::Concrete(BEEF),
        origin: Input::Concrete(BEEF),
        callvalue: Input::Concrete(U256::ZERO),
        gasprice: U256::ZERO,
        to,
    };
    // The next transaction starts with none, whether it runs or fails before it can.
    let call = from(To::Call {
        address: BEEF,
        calldata: Calldata::Concrete(Vec::new()),
    });
    let create = from(To::Create {
        initcode: vec![0; MAX_INITCODE_SIZE + 1],
    });
    for tx in [call, create] {
        let next = explore_tx(&mut pool, &first.state, &tx, &Config::default(), &host);
        let path = only(&next);
        assert!(path.state.nested_panics().is_empty(), "{path:?}");
    }
}

/// The reverts of an unmet expectation, which fail a test, and nothing a contract reverts
/// with on its own: the same messages as `Error(string)` aren't them.
#[test]
fn unmet_expectations_are_only_forges_messages() {
    let with = |selector: [u8; 4], message: &str| [selector.to_vec(), abi_string(message)].concat();
    for message in [
        String::from(LOWER_DEPTH),
        String::from(NOT_REVERTED),
        String::from(NOT_EMITTED),
        String::from(ANONYMOUS),
        String::from(EMIT_FAILED),
        mismatch(b"a", b""),
        mismatch(b"a", b"b"),
    ] {
        assert!(unmet(&with(CHEATCODE_ERROR, &message)), "{message}");
        assert!(!unmet(&with(ERROR, &message)), "{message}");
    }
    let (one, two) = ([B256::ZERO, B256::with_last_byte(1)], [B256::ZERO]);
    for message in [
        String::from(LOG_MISMATCH),
        emitter_mismatch(Address::ZERO, Address::with_last_byte(1)),
        log_mismatch([true; 5], (&one, &[]), (&one[..1], &[])),
        log_mismatch([true; 5], (&one, &[]), (&[one[0], two[0]], &[])),
    ] {
        assert!(unmet(&abi_string(&message)), "{message}");
        assert!(!unmet(&with(CHEATCODE_ERROR, &message)), "{message}");
    }
    assert!(!unmet(&abi_string("log emitted 2 times")));
    assert!(!unmet(&with(
        CHEATCODE_ERROR,
        "vm.sign: private key cannot be 0"
    )));
    assert!(!unmet(&[]));
    assert!(!unmet(&CHEATCODE_ERROR));
}

#[test]
fn cheat_arguments_overrun_as_forge_decodes_them() {
    let selector = |signature: &str| {
        let hash = keccak256(signature);
        [hash[0], hash[1], hash[2], hash[3]]
    };
    let filters = selector("assumeNoRevert((address,bool,bytes)[])");
    // `[(address(1), true, "")]`: the array, its element's offset, the tuple with its
    // `bytes` offset, and the empty `bytes`.
    let words: [u8; 7] = [0x20, 1, 0x20, 1, 1, 0x60, 0];
    let encoded: Vec<u8> = words
        .iter()
        .flat_map(|&word| U256::from(word).to_be_bytes::<32>())
        .collect();
    assert!(!ouroboros_evm::cheat_args_overrun(filters, &encoded));
    // Without the `bytes` length, the tuple's last field points past the end.
    assert!(ouroboros_evm::cheat_args_overrun(filters, &encoded[..192]));
    // An element offset past the end.
    let mut far = encoded.clone();
    far[95] = 0xff;
    assert!(ouroboros_evm::cheat_args_overrun(filters, &far));
    let single = selector("assumeNoRevert((address,bool,bytes))");
    // A dynamic tuple is behind an offset too.
    assert!(!ouroboros_evm::cheat_args_overrun(single, &encoded[64..]));
    assert!(ouroboros_evm::cheat_args_overrun(single, &encoded[64..128]));
    // A selector the engine doesn't run never overruns here.
    assert!(!ouroboros_evm::cheat_args_overrun([0; 4], &[]));
}

/// `blobhashes` refuses before Cancun with forge's error, and from it on sets the hashes.
#[test]
fn blobhashes_refuses_before_cancun() {
    let mut data = keccak256("blobhashes(bytes32[])")[..4].to_vec();
    for word in [32u8, 1, 0xb1] {
        data.extend_from_slice(&U256::from(word).to_be_bytes::<32>());
    }
    // The success flag at 0, the return data's size at 32.
    let code = Asm::default()
        .call_flag(VM, &data)
        .op(0x5f)
        .op(0x52)
        .op(0x3d)
        .push(&[32])
        .op(0x52)
        .ret(2);
    let message = "vm.blobhashes: `blobhashes` is not supported before the Cancun hard fork; \
                   see EIP-4844: https://eips.ethereum.org/EIPS/eip-4844";
    let refused = ouroboros_evm::cheats::cheatcode_error(message).len();
    for (hardfork, flag, size) in [(Hardfork::Shanghai, 0u8, refused), (Hardfork::Cancun, 1, 0)] {
        let config = Config {
            hardfork,
            ..Config::default()
        };
        let (pool, exploration) = run_in(&code, &Artifacts(BTreeMap::new()), &[], &config);
        assert_eq!(
            returned(&pool, only(&exploration)),
            [U256::from(flag), U256::from(size)],
            "{hardfork:?}"
        );
    }
}
