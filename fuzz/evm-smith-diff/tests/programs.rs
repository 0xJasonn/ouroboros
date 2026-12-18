//! Programs and contracts from evm-smith, run by the engine and by evm2: their halts,
//! logs and storage must match.

#![allow(
    clippy::panic,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256, address, keccak256};
use alloy_primitives::{B256, Bytes, TxKind};
use evm_smith::{
    addresses::ExecutionAddresses,
    machine::{Config as SmithConfig, Contract, ContractConfig, Machine},
};
use evm2::{
    AccountInfo, BaseEvmTypes, Evm, Inspector, InspectorConfig, OpcodeSet, Precompiles, SpecId,
    bytecode::Bytecode,
    env::BlockEnvExt,
    evm::{CacheDB, DatabaseRef, DbRef, StateChangeSink, StorageChange},
    interpreter::{InstrStop, Interpreter, Message, MessageResult, Word as Evm2Word, op},
};
use ouroboros_concrete as c;
use ouroboros_evm::alias::NoFacts;
use ouroboros_evm::{
    Account, Byte, Calldata, Config, Env, Exploration, GAS_PREFIX, Halt, InitialStorage, Input,
    MemSize, Outcome, Path, Program, ReturnData, Word, explore,
};
use ouroboros_expr::{ArrayValue, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, Width};

/// The fork evm2 runs: the engine's default, `Hardfork::Osaka`.
const SPEC: SpecId = SpecId::OSAKA;

const TARGET: Address = address!("0x1000000000000000000000000000000000000001");

/// evm-smith's default caller, which its programs may call.
const CALLER: Address = address!("0x1111111111111111111111111111111111111111");

/// What the caller holds before the transaction: evm-smith's one ether plus `u128::MAX`.
const CALLER_BALANCE: U256 = U256::from_limbs([u64::MAX, u64::MAX, 1, 0]);

/// What evm-smith generates each program for. Its calls forward gas it budgets from this.
const GAS: u64 = 1_000_000;

/// The transaction's gas before calldata: the program's and the intrinsic cost, as
/// evm-smith's runner gives it.
const TX_GAS: u64 = GAS + 21_001;

/// The block the transactions run in: low enough that the small numbers evm-smith pushes
/// fall among the 256 before it, whose hashes `BLOCKHASH` gives.
const BLOCK_NUMBER: u64 = 256;

/// The block's gas limit, which `GASLIMIT` reads: room for a transaction with the longest
/// calldata a contract is called with, all of it nonzero.
const BLOCK_GAS: u64 = TX_GAS + 16 * (4 + 32 * ARGUMENTS);

/// What a transaction pays for `calldata` before execution starts (EIP-2028), on top of
/// the budget, as evm-smith's runner adds it.
fn calldata_gas(calldata: &[u8]) -> u64 {
    calldata
        .iter()
        .map(|&byte| if byte == 0 { 4 } else { 16 })
        .sum()
}

const SEEDS: u64 = 1000;

/// One ether, what evm-smith's transaction sends.
fn value() -> U256 {
    U256::from(10u8).pow(U256::from(18u8))
}

/// The engine's environment: evm-smith's addresses, with every input but `calldata`
/// concrete and at evm2's defaults. Gas is free (price zero), so the caller pays only
/// `value`.
fn env(calldata: Calldata, value: U256) -> Env {
    Env {
        address: TARGET,
        caller: Input::Concrete(CALLER),
        origin: Input::Concrete(CALLER),
        callvalue: Input::Concrete(value),
        calldata,
        gasprice: U256::ZERO,
        coinbase: Input::Concrete(Address::ZERO),
        timestamp: Input::Concrete(U256::from(1u8)),
        number: U256::from(BLOCK_NUMBER),
        prevrandao: U256::ZERO,
        gaslimit: U256::from(BLOCK_GAS),
        chainid: U256::from(1u8),
        basefee: U256::ZERO,
        blobbasefee: U256::from(1u8),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        // A deployed contract (EIP-161 nonce one) holding the value sent.
        balance: Input::Concrete(value),
        nonce: 1,
        // The transaction bumped the caller's nonce.
        accounts: BTreeMap::from([(
            CALLER,
            Account {
                code: Vec::new(),
                storage: InitialStorage::Concrete(BTreeMap::new()),
                balance: Input::Concrete(CALLER_BALANCE - value),
                nonce: 1,
            },
        )]),
    }
}

fn config() -> Config {
    Config {
        memory_limit: MemSize::new(1 << 20),
        ..Config::default()
    }
}

/// Records what of evm2's gas the engine, which doesn't model it, can't know: whether a
/// frame below the transaction's ran out of gas, which fails the frame in evm2 where the
/// engine would go on, and what each `GAS` pushed, in order.
#[derive(Default)]
struct GasSeen {
    frame_out_of_gas: bool,
    gas: Vec<U256>,
    /// The instruction stepped into is a `GAS`.
    at_gas: bool,
}

impl GasSeen {
    fn ended(&mut self, result: &MessageResult) {
        self.frame_out_of_gas |= matches!(
            result.stop,
            InstrStop::OutOfGas
                | InstrStop::MemoryOOG
                | InstrStop::MemoryLimitOOG
                | InstrStop::PrecompileOOG
                | InstrStop::InvalidOperandOOG
                | InstrStop::ReentrancySentryOOG
        );
    }
}

impl Inspector<BaseEvmTypes> for GasSeen {
    fn inspector_config(&self) -> InspectorConfig {
        InspectorConfig::new().with_steps(OpcodeSet::from_iter([op::GAS]))
    }

    // evm2 may step other opcodes too, so each step looks at its own.
    fn step(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        self.at_gas = interp.opcode() == op::GAS;
    }

    fn step_end(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        if self.at_gas
            && let Some(gas) = interp.stack().peek(0)
        {
            self.gas.push(gas);
        }
    }

    fn call_end(
        &mut self,
        _interp: &mut Interpreter<'_, '_, BaseEvmTypes>,
        _message: &Message,
        result: &mut MessageResult,
    ) {
        self.ended(result);
    }

    fn create_end(
        &mut self,
        _interp: &mut Interpreter<'_, '_, BaseEvmTypes>,
        _message: &Message,
        result: &mut MessageResult,
    ) {
        self.ended(result);
    }
}

/// Every slot a transaction loaded or wrote, by account: its value before and after.
#[derive(Default)]
struct Slots(BTreeMap<Address, BTreeMap<U256, (U256, U256)>>);

impl StateChangeSink for Slots {
    type Error = std::convert::Infallible;

    fn storage(&mut self, change: StorageChange) -> Result<(), Self::Error> {
        self.0
            .entry(change.address)
            .or_default()
            .insert(change.key, (change.original, change.current));
        Ok(())
    }

    fn storage_read(
        &mut self,
        address: Address,
        key: Evm2Word,
        value: Evm2Word,
    ) -> Result<(), Self::Error> {
        self.0
            .entry(address)
            .or_default()
            .insert(key, (value, value));
        Ok(())
    }
}

/// What evm2 did, if it didn't run out of gas.
struct Evm2Run {
    halt: Halt,
    /// Every account's nonzero storage, for accounts with any.
    storage: BTreeMap<Address, BTreeMap<U256, U256>>,
    /// Every slot the run loaded or wrote: its value before and after. Empty for the
    /// engine's side.
    slots: BTreeMap<Address, BTreeMap<U256, (U256, U256)>>,
    /// Every slot the path wrote, with its value after, zero included. Empty for evm2's
    /// side.
    written: BTreeMap<Address, BTreeMap<U256, U256>>,
    logs: Vec<(Address, Vec<U256>, Vec<u8>)>,
    frame_out_of_gas: bool,
    /// Gas used and refunded; zero for the engine's side, which counts none.
    gas: (u64, u64),
    /// What each `GAS` pushed, in order. Empty for the engine's side.
    gas_reads: Vec<U256>,
}

fn concrete(bytes: &[u8]) -> Vec<Byte> {
    bytes.iter().copied().map(Byte::Concrete).collect()
}

/// What a transaction runs with, for inputs the engine may leave symbolic.
#[derive(Clone)]
struct TxInputs {
    caller: Address,
    value: U256,
    timestamp: U256,
    /// The target's balance during the run, the value sent already in it, as the engine
    /// models it.
    balance: U256,
    /// `CALLER`'s balance during the run, as the engine's account for it says.
    caller_balance: U256,
    /// The target's storage before the run; none for empty.
    storage: Option<ArrayValue>,
}

impl TxInputs {
    /// evm-smith's setup: its caller sends `value`, and the target starts empty.
    fn concrete(value: U256) -> Self {
        Self {
            caller: CALLER,
            value,
            timestamp: U256::from(1u8),
            balance: value,
            caller_balance: CALLER_BALANCE - value,
            storage: None,
        }
    }

    /// The target's storage before the run.
    fn initial(&self, key: U256) -> U256 {
        self.storage
            .as_ref()
            .map_or(U256::ZERO, |storage| storage.get(key))
    }
}

/// Accounts evm2 loads that nothing inserted: none exist, and the target's storage is
/// `TxInputs::storage`.
struct InitialState(TxInputs);

impl DatabaseRef for InitialState {
    type Error = std::convert::Infallible;

    fn get_account(&self, _address: &Address) -> Result<Option<AccountInfo>, Self::Error> {
        Ok(None)
    }

    fn get_code_by_hash(&self, _code_hash: &B256) -> Result<Bytecode, Self::Error> {
        Ok(Bytecode::default())
    }

    fn get_storage(&self, address: &Address, key: &Evm2Word) -> Result<Evm2Word, Self::Error> {
        Ok(if *address == TARGET {
            self.0.initial(*key)
        } else {
            U256::ZERO
        })
    }

    fn get_block_hash(&self, number: &Evm2Word) -> Result<B256, Self::Error> {
        // evm2 asks only inside the `BLOCKHASH` window, below `BLOCK_NUMBER`.
        Ok(block_hash(number.to::<u64>()))
    }
}

/// Like `evm2_run` in `crates/concrete/tests/differential.rs`, with evm-smith's setup.
fn evm2_run(code: &[u8], calldata: &[u8], inputs: &TxInputs) -> Option<Evm2Run> {
    let mut db = CacheDB::new(DbRef::new(InitialState(inputs.clone())));
    db.insert_account_info(
        &TARGET,
        AccountInfo {
            nonce: 1,
            balance: inputs.balance - inputs.value,
            ..AccountInfo::default()
        }
        .with_code(Bytecode::new_legacy(Bytes::copy_from_slice(code))),
    );
    // The transaction moves the value from the caller, so evm2's caller starts with it.
    let sent = |address| {
        if address == inputs.caller {
            inputs.value
        } else {
            U256::ZERO
        }
    };
    db.insert_account_info(
        &CALLER,
        AccountInfo {
            balance: inputs.caller_balance + sent(CALLER),
            ..AccountInfo::default()
        },
    );
    if inputs.caller != CALLER {
        db.insert_account_info(
            &inputs.caller,
            AccountInfo {
                balance: inputs.value,
                ..AccountInfo::default()
            },
        );
    }
    let block = BlockEnvExt {
        number: U256::from(BLOCK_NUMBER),
        timestamp: inputs.timestamp,
        gas_limit: U256::from(BLOCK_GAS),
        blob_basefee: U256::from(1u8),
        ..BlockEnvExt::default()
    };
    let mut evm: Evm<'_, BaseEvmTypes> = Evm::new(
        SPEC,
        block,
        evm2::ethereum::ethereum_tx_registry(SPEC),
        db,
        Precompiles::base(SPEC),
    );
    let request = alloy_consensus::TxLegacy {
        chain_id: None,
        nonce: 0,
        gas_price: 0,
        gas_limit: TX_GAS + calldata_gas(calldata),
        to: TxKind::Call(TARGET),
        value: inputs.value,
        input: Bytes::copy_from_slice(calldata),
    };
    let request = alloy_consensus::transaction::Recovered::new_unchecked(
        evm2::ethereum::TxEnvelope::Legacy(request),
        inputs.caller,
    );
    let mut seen = GasSeen::default();
    let executed = evm.transact_with_inspector(&request, &mut seen).unwrap();
    let mut slots = Slots::default();
    for account in executed.account_changes() {
        let Ok(()) = account.visit(&mut slots);
    }
    let result = executed.commit();
    let slots = slots.0;
    let storage = slots
        .iter()
        .filter_map(|(&address, touched)| {
            let present: BTreeMap<U256, U256> = touched
                .iter()
                .filter(|(_, (_, present))| !present.is_zero())
                .map(|(&key, &(_, present))| (key, present))
                .collect();
            (!present.is_empty()).then_some((address, present))
        })
        .collect();
    let logs = result
        .logs
        .iter()
        .map(|log| {
            let topics = log.topics().iter().map(|&topic| topic.into()).collect();
            (log.address, topics, log.data.data.to_vec())
        })
        .collect();
    let gas = (result.tx_gas_used(), result.final_refunded());
    // The same mapping as `evm2_run_limited` in `crates/evm/tests/vs_evm2.rs`, over evm2's stops.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "`InstrStop` is non-exhaustive; the rest are unexpected"
    )]
    let halt = match result.stop {
        InstrStop::Stop => Halt::Stop,
        InstrStop::Return => Halt::Return(concrete(&result.output).into()),
        InstrStop::Revert => Halt::Revert(concrete(&result.output).into()),
        InstrStop::OutOfGas
        | InstrStop::MemoryOOG
        | InstrStop::MemoryLimitOOG
        | InstrStop::PrecompileOOG
        | InstrStop::InvalidOperandOOG
        | InstrStop::ReentrancySentryOOG => return None,
        InstrStop::OpcodeNotFound | InstrStop::InvalidFEOpcode | InstrStop::NotActivated => {
            Halt::InvalidOpcode(0)
        }
        InstrStop::InvalidJump => Halt::InvalidJump,
        InstrStop::StackUnderflow | InstrStop::StackOverflow => Halt::StackOverflow,
        InstrStop::OutOfOffset => Halt::ReturnDataOutOfBounds,
        InstrStop::CreateInitCodeSizeLimit => Halt::InitCodeSizeLimit,
        InstrStop::StateChangeDuringStaticCall | InstrStop::CallNotAllowedInsideStatic => {
            Halt::StateChangeInStaticCall
        }
        other => panic!("unexpected stop {other:?}"),
    };
    Some(Evm2Run {
        halt,
        storage,
        slots,
        written: BTreeMap::new(),
        logs,
        frame_out_of_gas: seen.frame_out_of_gas,
        gas,
        gas_reads: seen.gas,
    })
}

/// `halt` with the details evm2 doesn't report made the same as evm2's. A copy of
/// `comparable` in `crates/evm/tests/vs_evm2.rs`.
fn comparable(halt: Halt) -> Halt {
    match halt {
        Halt::InvalidOpcode(_) => Halt::InvalidOpcode(0),
        Halt::StackUnderflow | Halt::StackOverflow => Halt::StackOverflow,
        other @ (Halt::Stop
        | Halt::Return(_)
        | Halt::Revert(_)
        | Halt::InvalidJump
        | Halt::MemoryLimit
        | Halt::StateChangeInStaticCall
        | Halt::ReturnDataOutOfBounds
        | Halt::InitCodeSizeLimit
        | Halt::InvalidDeployedCode
        | Halt::CreateCollision) => other,
    }
}

/// The hash evm2's `EmptyDB` gives block `number`, which `InitialState` gives evm2 too.
fn block_hash(number: u64) -> B256 {
    keccak256(number.to_string())
}

/// The engine's `blockhash` function, defined as [`block_hash`] for each block whose hash
/// `BLOCKHASH` can give: the model every evaluation starts from.
fn block_hashes(pool: &mut ExprPool) -> Model {
    let word = Sort::BitVec(Width::WORD);
    let fun = pool.declare_fun("blockhash", vec![word], word).unwrap();
    let mut model = Model::new();
    for number in 0..BLOCK_NUMBER {
        let hash = Value::word(U256::from_be_bytes(block_hash(number).0));
        model
            .define(pool, fun, vec![Value::word(U256::from(number))], hash)
            .unwrap();
    }
    model
}

/// What the concrete interpreter didn't compare, and how many runs it did.
#[derive(Debug, Default)]
struct ConcreteTally {
    compared: u32,
    /// What it doesn't run yet, by kind.
    unsupported: BTreeMap<String, u32>,
    memory_limit: u32,
    jump_limit: u32,
}

/// `code` run by `ouroboros-concrete` with `calldata` from evm-smith's caller, compared
/// with evm2's `theirs`, gas used and refunded included. Called only where the engine's
/// comparison passed and nothing ran out of gas in evm2.
fn check_concrete(
    code: &[u8],
    calldata: &[u8],
    value: U256,
    theirs: &Evm2Run,
    tally: &mut ConcreteTally,
    context: &str,
) {
    let fork = ouroboros_evm::Hardfork::default();
    let empty = std::rc::Rc::new(c::Code::new(&[], fork));
    let mut world = c::World::default();
    let mut target = c::Account::with_code(std::rc::Rc::new(c::Code::new(code, fork)));
    target.nonce = 1;
    world.accounts.insert(TARGET, target);
    // What evm2's caller starts with: the interpreter takes the value itself.
    let mut caller = c::Account::with_code(empty);
    caller.balance = CALLER_BALANCE;
    caller.nonce = 1;
    world.accounts.insert(CALLER, caller);
    let block = c::Block {
        timestamp: U256::from(1u8),
        number: U256::from(BLOCK_NUMBER),
        gas_limit: U256::from(BLOCK_GAS),
        chain_id: U256::from(1u8),
        blob_basefee: U256::from(1u8),
        ..c::Block::default()
    };
    let config = c::Config {
        memory_limit: 1 << 20,
        ..c::Config::default()
    };
    let mut interp = c::Interp::new(world, block, config, ());
    let outcome = interp.transact(&c::Tx {
        caller: CALLER,
        origin: CALLER,
        to: c::To::Call(TARGET),
        value,
        input: calldata.to_vec(),
        gas_price: U256::ZERO,
        gas_limit: TX_GAS + calldata_gas(calldata),
        lists: c::TxLists::default(),
    });
    let halt = match outcome {
        c::Outcome::Rejected(why) => panic!("rejected ({why:?}), {context}"),
        other @ (c::Outcome::AssertionFailed
        | c::Outcome::AssumedAway
        | c::Outcome::Diverged(_)
        | c::Outcome::Fork(_)) => {
            panic!("{other:?} without the engine's semantics or a fork, {context}")
        }
        c::Outcome::Unsupported { what, .. } => {
            *tally.unsupported.entry(format!("{what:?}")).or_default() += 1;
            return;
        }
        c::Outcome::JumpLimit => {
            tally.jump_limit += 1;
            return;
        }
        c::Outcome::Halted(halt) => match halt {
            c::Halt::MemoryLimit => {
                tally.memory_limit += 1;
                return;
            }
            c::Halt::OutOfGas => panic!("out of gas where evm2 wasn't, {context}"),
            c::Halt::Stop => Halt::Stop,
            c::Halt::Return(data) => Halt::Return(concrete(&data).into()),
            c::Halt::Revert(data) => Halt::Revert(concrete(&data).into()),
            c::Halt::InvalidOpcode(_) => Halt::InvalidOpcode(0),
            c::Halt::InvalidJump => Halt::InvalidJump,
            c::Halt::StackUnderflow | c::Halt::StackOverflow => Halt::StackOverflow,
            c::Halt::StateChangeInStaticCall => Halt::StateChangeInStaticCall,
            c::Halt::ReturnDataOutOfBounds => Halt::ReturnDataOutOfBounds,
            c::Halt::InitCodeSizeLimit => Halt::InitCodeSizeLimit,
            c::Halt::CreateCollision => Halt::CreateCollision,
            c::Halt::InvalidDeployedCode => Halt::InvalidDeployedCode,
            // Transactions here go to the target, never to a precompile.
            c::Halt::PrecompileFailed => panic!("a precompile failed, {context}"),
        },
    };
    let storage: BTreeMap<Address, BTreeMap<U256, U256>> = interp
        .world
        .accounts
        .iter()
        .filter(|(_, account)| !account.storage.is_empty())
        .map(|(&address, account)| {
            let slots = account.storage.iter().map(|(&k, &v)| (k, v)).collect();
            (address, slots)
        })
        .collect();
    let logs: Vec<(Address, Vec<U256>, Vec<u8>)> = interp
        .logs
        .iter()
        .map(|log| {
            let topics = log.topics.iter().map(|&topic| topic.into()).collect();
            (log.address, topics, log.data.clone())
        })
        .collect();
    assert_eq!(halt, theirs.halt, "concrete, {context}");
    assert_eq!(logs, theirs.logs, "concrete, {context}");
    assert_eq!(storage, theirs.storage, "concrete, {context}");
    assert_eq!(
        (interp.gas_used, interp.gas_refunded),
        theirs.gas,
        "concrete gas, {context}"
    );
    tally.compared += 1;
}

/// Why a program wasn't compared, and how often.
#[derive(Debug, Default)]
struct Skipped {
    stuck: BTreeMap<String, u32>,
    memory_limit: u32,
    /// The transaction ran out of gas in evm2.
    out_of_gas: u32,
    /// A call or create below the transaction ran out of gas in evm2.
    frame_out_of_gas: u32,
}

#[test]
fn evm_smith_programs_match_evm2() {
    let smith_config = SmithConfig {
        addresses: ExecutionAddresses {
            caller: CALLER,
            contract: TARGET,
        },
        ..SmithConfig::default()
    };
    let env = env(Calldata::Concrete(Vec::new()), value());
    let config = config();
    let mut skipped = Skipped::default();
    let mut compared = 0u32;
    let mut tally = ConcreteTally::default();
    for seed in 0..SEEDS {
        let mut machine =
            Machine::new_rng(GAS, fastrand::Rng::with_seed(seed), smith_config.clone());
        while machine.ingest_next().is_ok() {}
        let code = machine.bytecode();
        let mut pool = ExprPool::new();
        let exploration = explore(&mut pool, &Program::decode(&code), &env, &config);
        let hashes = block_hashes(&mut pool);
        let Some(theirs) = evm2_run(&code, &[], &TxInputs::concrete(value())) else {
            skipped.out_of_gas += 1;
            continue;
        };
        if theirs.frame_out_of_gas {
            skipped.frame_out_of_gas += 1;
            continue;
        }
        let context = format!("seed {seed}, code {}", alloy_primitives::hex::encode(&code));
        // Every input but `GAS` is concrete, so the paths fork only on it, and evm2's
        // values pick the path it took.
        let held = holding(&pool, &exploration, &[], None, &theirs.gas_reads, &hashes);
        let [path] = held.as_slice() else {
            panic!("{} paths hold, not one: {context}", held.len());
        };
        match &path.outcome {
            Outcome::Halted(Halt::MemoryLimit) => {
                skipped.memory_limit += 1;
                continue;
            }
            Outcome::Halted(_) => {}
            Outcome::AssertionFailed { pc } => {
                panic!("an assertion failed at {pc:?} with no cheats")
            }
            Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
            Outcome::Stuck(stuck) => {
                *skipped
                    .stuck
                    .entry(format!("{:?}", stuck.reason))
                    .or_default() += 1;
                continue;
            }
        }
        let roots = roots(&mut pool, path);
        let model = calldata_model(&pool, &roots, &[], None, &theirs.gas_reads, &hashes)
            .unwrap_or_else(|| panic!("the path read a GAS evm2's run didn't: {context}"));
        let ours = evaluate(&mut pool, path, &model);
        assert_eq!(ours.halt, theirs.halt, "{context}");
        assert_eq!(ours.logs, theirs.logs, "{context}");
        assert_eq!(ours.storage, theirs.storage, "{context}");
        compared += 1;
        check_concrete(&code, &[], value(), &theirs, &mut tally, &context);
    }
    eprintln!("compared {compared} of {SEEDS}; skipped {skipped:?}");
    eprintln!("concretely: {tally:?}");
    // The seeds are fixed, so these only change with the engine or evm-smith.
    assert!(
        compared >= 600,
        "most programs went uncompared: {skipped:?}"
    );
    assert_eq!(
        skipped.memory_limit, 0,
        "a program reached the engine's memory limit"
    );
    assert_eq!(
        skipped.out_of_gas, 0,
        "evm-smith's gas accounting fell short in evm2"
    );
    assert_eq!(
        skipped.frame_out_of_gas, 0,
        "a call or create ran out of gas in evm2, where the engine would go on"
    );
}

/// evm2's run records each slot the transaction wrote with its value before and after, and
/// each it only read with its value both times: what the storage comparison reads.
#[test]
fn evm2_runs_record_slots_before_and_after() {
    // SSTORE(0, 1), SLOAD(5), STOP.
    let code = [0x60, 0x01, 0x60, 0x00, 0x55, 0x60, 0x05, 0x54, 0x50, 0x00];
    let run = evm2_run(&code, &[], &TxInputs::concrete(value())).unwrap();
    assert_eq!(run.halt, Halt::Stop);
    let target = BTreeMap::from([
        (U256::ZERO, (U256::ZERO, U256::from(1u8))),
        (U256::from(5u8), (U256::ZERO, U256::ZERO)),
    ]);
    assert_eq!(run.slots.get(&TARGET), Some(&target));
    assert_eq!(
        run.storage,
        BTreeMap::from([(TARGET, BTreeMap::from([(U256::ZERO, U256::from(1u8))]))])
    );
}

/// ruint 1.21.0 gives `MULMOD(MAX, MAX, MAX - 1) = MAX`; the right answer is 1. evm2 and
/// the engine share ruint, so the comparison above can't catch it.
#[test]
fn ruint_computes_mulmod_right() {
    let modulus = U256::MAX - U256::from(1u8);
    assert_eq!(U256::MAX.mul_mod(U256::MAX, modulus), U256::from(1u8));
}

const CONTRACT_SEEDS: u64 = 100;

/// Calldata words after the selector that a contract's branches read.
const ARGUMENTS: u64 = 4;

/// Calldata to try on `contract`: each function's selector with arguments at and around
/// the constants its branches compare with, one cut short, an unknown selector, and none
/// at all.
fn samples(rng: &mut fastrand::Rng, contract: &Contract) -> Vec<Vec<u8>> {
    let argument = |rng: &mut fastrand::Rng| {
        let near = |rng: &mut fastrand::Rng| {
            let constant = contract.constants[rng.usize(..contract.constants.len())];
            match rng.usize(..3) {
                0 => constant,
                1 => constant + U256::from(1u8),
                _ => constant.saturating_sub(U256::from(1u8)),
            }
        };
        match rng.usize(..4) {
            0 => U256::ZERO,
            1 | 2 if !contract.constants.is_empty() => near(rng),
            _ => U256::from(rng.u16(..)),
        }
    };
    let mut samples = vec![Vec::new(), vec![0xff; 4]];
    for &selector in &contract.selectors {
        for _ in 0..3 {
            let mut data = selector.to_vec();
            for _ in 0..ARGUMENTS {
                data.extend_from_slice(&argument(rng).to_be_bytes::<32>());
            }
            samples.push(data);
        }
        // Arguments cut short: the words past the end read as zero.
        let mut data = samples.last().unwrap().clone();
        data.truncate(rng.usize(5..data.len()));
        samples.push(data);
    }
    samples
}

/// The paths of `exploration` whose constraints hold for `calldata`, `inputs` and evm2's
/// `gas`, as [`calldata_model`] gives them values.
fn holding<'a>(
    pool: &ExprPool,
    exploration: &'a Exploration,
    calldata: &[u8],
    inputs: Option<&TxInputs>,
    gas: &[U256],
    hashes: &Model,
) -> Vec<&'a Path> {
    exploration
        .paths
        .iter()
        .filter(|path| {
            let constraints = path.state.constraints();
            calldata_model(pool, constraints, calldata, inputs, gas, hashes).is_some_and(|model| {
                let mut evaluator = Evaluator::new(pool, &model);
                constraints
                    .iter()
                    .all(|&constraint| evaluator.eval(constraint) == Value::Bool(true))
            })
        })
        .collect()
}

/// Values for the input variables `roots` mention: calldata, with `inputs` the
/// transaction's other inputs, and for the `n`th `GAS` the `n`th of `gas`, what evm2's
/// pushed, added to `hashes`. None if a `GAS` is past the end of `gas`: the path read one
/// that evm2's run didn't, so it isn't the path evm2 took.
fn calldata_model(
    pool: &ExprPool,
    roots: &[ExprId],
    calldata: &[u8],
    inputs: Option<&TxInputs>,
    gas: &[U256],
    hashes: &Model,
) -> Option<Model> {
    let mut model = hashes.clone();
    for &root in roots {
        for var in pool.free_vars(root) {
            let name = pool.var_name(var);
            let value = if let Some(value) = inputs.and_then(|inputs| input_of(inputs, name)) {
                value
            } else if let Some(read) = name.strip_prefix(GAS_PREFIX) {
                let (ordinal, _) = read.split_once('#').unwrap();
                Value::word(*gas.get(ordinal.parse::<usize>().unwrap())?)
            } else if name.starts_with("calldatasize#") {
                Value::word(U256::from(calldata.len()))
            } else if name.starts_with("calldata#") {
                // Bytes past the size are unconstrained, so a solver may put anything
                // there: a filler that isn't zero checks that reads past the size give 0.
                let mut array = ArrayValue::constant(Width::WORD, Width::BYTE, U256::from(0xaau8));
                for (i, &byte) in calldata.iter().enumerate() {
                    array.set(U256::from(i), U256::from(byte));
                }
                Value::Array(array)
            } else {
                panic!("a variable no input names: {name}")
            };
            model.assign(pool, var, value).unwrap();
        }
    }
    Some(model)
}

/// The value `inputs` gives the input variable `name`, if it is one of the transaction's
/// inputs other than calldata.
fn input_of(inputs: &TxInputs, name: &str) -> Option<Value> {
    let word = |value: U256| Some(Value::word(value));
    if name.starts_with("caller#") || name.starts_with("origin#") {
        Some(Value::Bv {
            value: U256::from_be_slice(inputs.caller.as_slice()),
            width: Width::ADDRESS,
        })
    } else if name.starts_with("callvalue#") {
        word(inputs.value)
    } else if name.starts_with("timestamp#") {
        word(inputs.timestamp)
    } else if name.starts_with("balance#") {
        word(inputs.balance)
    } else if name.starts_with("storage#") {
        Some(Value::Array(inputs.storage.clone().unwrap_or_else(|| {
            ArrayValue::constant(Width::WORD, Width::WORD, U256::ZERO)
        })))
    } else {
        None
    }
}

/// A transaction any chain could run, drawn from `rng`: the caller is `CALLER` half the
/// time, so caller checks pass; the value is often 0 or 1; the target holds the value and
/// more; and its storage is empty, holds a few slots, or holds a value in every slot.
fn random_inputs(rng: &mut fastrand::Rng, contract: &Contract) -> TxInputs {
    let word = |rng: &mut fastrand::Rng| {
        U256::from_limbs([rng.u64(..), rng.u64(..), rng.u64(..), rng.u64(..)])
    };
    let caller = if rng.bool() {
        CALLER
    } else {
        Address::from(std::array::from_fn::<u8, 20, _>(|_| rng.u8(..)))
    };
    let value = match rng.u8(..4) {
        0 => U256::ZERO,
        1 => U256::from(1u8),
        2 => U256::from(rng.u64(..)),
        _ => word(rng) % (U256::MAX - CALLER_BALANCE),
    };
    let extra = if rng.bool() {
        U256::ZERO
    } else {
        U256::from(rng.u64(..))
    };
    let storage = match rng.u8(..3) {
        0 => None,
        kind => {
            let default = if kind == 1 { U256::ZERO } else { word(rng) };
            let mut storage = ArrayValue::constant(Width::WORD, Width::WORD, default);
            for _ in 0..rng.usize(..4) {
                let key = if contract.constants.is_empty() || rng.bool() {
                    U256::from(rng.u8(..16))
                } else {
                    contract.constants[rng.usize(..contract.constants.len())]
                };
                storage.set(key, word(rng));
            }
            Some(storage)
        }
    };
    TxInputs {
        caller,
        value,
        timestamp: if rng.bool() {
            U256::from(rng.u64(..))
        } else {
            word(rng)
        },
        balance: value + extra,
        caller_balance: CALLER_BALANCE,
        storage,
    }
}

fn word_value(evaluator: &mut Evaluator<'_>, word: Word) -> U256 {
    match word {
        Word::Concrete(value) => value,
        Word::Symbolic(id) => match evaluator.eval(id) {
            Value::Bv { value, width: _ } => value,
            other @ (Value::Bool(_) | Value::Array(_)) => panic!("a word evaluated to {other:?}"),
        },
    }
}

fn byte_value(evaluator: &mut Evaluator<'_>, byte: Byte) -> u8 {
    match byte {
        Byte::Concrete(byte) => byte,
        Byte::Symbolic(id) => match evaluator.eval(id) {
            Value::Bv { value, width: _ } => u8::try_from(value).unwrap(),
            other @ (Value::Bool(_) | Value::Array(_)) => panic!("a byte evaluated to {other:?}"),
        },
    }
}

fn symbolic_bytes(bytes: &[Byte]) -> impl Iterator<Item = ExprId> + '_ {
    bytes.iter().filter_map(|byte| match byte {
        Byte::Symbolic(id) => Some(*id),
        Byte::Concrete(_) => None,
    })
}

fn symbolic_word(word: Word) -> Option<ExprId> {
    match word {
        Word::Symbolic(id) => Some(id),
        Word::Concrete(_) => None,
    }
}

/// Return data's bytes. evm-smith's programs return only regions of concrete size.
fn sized(data: &ReturnData) -> &[Byte] {
    data.bytes()
        .unwrap_or_else(|| panic!("return data of symbolic size"))
}

/// Every expression a path's choice and results depend on.
fn roots(pool: &mut ExprPool, path: &Path) -> Vec<ExprId> {
    let mut roots = path.state.constraints().to_vec();
    if let Outcome::Halted(Halt::Return(data) | Halt::Revert(data)) = &path.outcome {
        roots.extend(symbolic_bytes(sized(data)));
    }
    for log in &path.logs {
        roots.extend(symbolic_word(log.address));
        roots.extend(log.topics.iter().copied().filter_map(symbolic_word));
        roots.extend(symbolic_bytes(&log.data));
    }
    for storage in path.state.storages().map(|(_, storage)| storage) {
        for key in storage.written_keys() {
            let value = storage.load(pool, key, &mut NoFacts).unwrap();
            roots.extend([key, value].into_iter().filter_map(symbolic_word));
        }
    }
    roots
}

fn evaluated_bytes(evaluator: &mut Evaluator<'_>, bytes: &[Byte]) -> Vec<Byte> {
    bytes
        .iter()
        .map(|&byte| Byte::Concrete(byte_value(evaluator, byte)))
        .collect()
}

/// The path's halt, logs, nonzero storage and written slots under `model`.
fn evaluate(pool: &mut ExprPool, path: &Path, model: &Model) -> Evm2Run {
    let written: Vec<(Address, Word)> = path
        .state
        .storages()
        .flat_map(|(address, storage)| {
            storage
                .written_keys()
                .into_iter()
                .map(move |key| (address, key))
        })
        .collect();
    let mut evaluator = Evaluator::new(pool, model);
    let halt = match &path.outcome {
        Outcome::Halted(Halt::Return(data)) => {
            Halt::Return(evaluated_bytes(&mut evaluator, sized(data)).into())
        }
        Outcome::Halted(Halt::Revert(data)) => {
            Halt::Revert(evaluated_bytes(&mut evaluator, sized(data)).into())
        }
        Outcome::Halted(halt) => comparable(halt.clone()),
        Outcome::Stuck(stuck) => panic!("a stuck path has no results: {stuck:?}"),
        Outcome::AssertionFailed { pc } => panic!("an assertion failed at {pc:?} with no cheats"),
        Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
    };
    let logs = path
        .logs
        .iter()
        .map(|log| {
            let topics = log
                .topics
                .iter()
                .map(|&topic| word_value(&mut evaluator, topic))
                .collect();
            let data = log
                .data
                .iter()
                .map(|&byte| byte_value(&mut evaluator, byte))
                .collect();
            let address = word_value(&mut evaluator, log.address);
            (Address::from_word(address.into()), topics, data)
        })
        .collect();
    let keys: Vec<(Address, U256)> = written
        .into_iter()
        .map(|(address, key)| (address, word_value(&mut evaluator, key)))
        .collect();
    drop(evaluator);
    // A write at a symbolic key may land on a slot another key also wrote, so read each
    // slot back through the store instead of taking the writes one by one.
    let values: Vec<Word> = keys
        .iter()
        .map(|&(address, key)| {
            path.state
                .storage(address)
                .unwrap()
                .load(pool, Word::Concrete(key), &mut NoFacts)
                .unwrap()
        })
        .collect();
    let mut evaluator = Evaluator::new(pool, model);
    let mut storage: BTreeMap<Address, BTreeMap<U256, U256>> = BTreeMap::new();
    let mut written: BTreeMap<Address, BTreeMap<U256, U256>> = BTreeMap::new();
    for ((address, key), value) in keys.into_iter().zip(values) {
        let value = word_value(&mut evaluator, value);
        written.entry(address).or_default().insert(key, value);
        if !value.is_zero() {
            storage.entry(address).or_default().insert(key, value);
        }
    }
    Evm2Run {
        halt,
        storage,
        slots: BTreeMap::new(),
        written,
        logs,
        frame_out_of_gas: false,
        gas: (0, 0),
        gas_reads: Vec::new(),
    }
}

/// Why a call to a contract wasn't compared, and how often.
#[derive(Debug, Default)]
struct ContractSkips {
    /// evm-smith's contract didn't fit the code size limit.
    too_large: u32,
    stuck: BTreeMap<String, u32>,
    memory_limit: u32,
    out_of_gas: u32,
    frame_out_of_gas: u32,
}

/// A contract from evm-smith explored with symbolic calldata, and the value it was sent.
struct Explored {
    contract: Contract,
    value: U256,
    pool: ExprPool,
    /// The block hashes every model starts from.
    hashes: Model,
    exploration: Exploration,
}

/// The engine's environment with the caller, origin, value, timestamp, and the target's
/// balance and storage symbolic as well as calldata. `CALLER` keeps a concrete balance.
fn symbolic_env(calldata: Calldata) -> Env {
    Env {
        caller: Input::Symbolic,
        origin: Input::Symbolic,
        callvalue: Input::Symbolic,
        timestamp: Input::Symbolic,
        storage: InitialStorage::Symbolic,
        balance: Input::Symbolic,
        accounts: BTreeMap::from([(
            CALLER,
            Account {
                code: Vec::new(),
                storage: InitialStorage::Concrete(BTreeMap::new()),
                balance: Input::Concrete(CALLER_BALANCE),
                nonce: 1,
            },
        )]),
        ..env(calldata, U256::ZERO)
    }
}

/// The contract evm-smith generates from `seed`, explored; none if it didn't fit the code
/// size limit. With `symbolic_inputs`, the environment is [`symbolic_env`].
fn explored_contract(seed: u64, symbolic_inputs: bool) -> Option<Explored> {
    let smith_config = SmithConfig {
        addresses: ExecutionAddresses {
            caller: CALLER,
            contract: TARGET,
        },
        ..SmithConfig::default()
    };
    let contract_config = ContractConfig {
        arguments: ARGUMENTS,
        ..ContractConfig::default()
    };
    let machine = Machine::new_rng(GAS, fastrand::Rng::with_seed(seed), smith_config);
    let contract = machine.contract(&contract_config).ok()?;
    // Half the contracts are called with value, which their non-payable checks reject.
    let value = if seed.is_multiple_of(2) {
        U256::ZERO
    } else {
        value()
    };
    let calldata = Calldata::Symbolic {
        max_size: MemSize::new(4 + 32 * usize::try_from(ARGUMENTS).unwrap()),
    };
    let env = if symbolic_inputs {
        symbolic_env(calldata)
    } else {
        env(calldata, value)
    };
    let mut pool = ExprPool::new();
    let exploration = explore(&mut pool, &Program::decode(&contract.code), &env, &config());
    let hashes = block_hashes(&mut pool);
    Some(Explored {
        contract,
        value,
        pool,
        hashes,
        exploration,
    })
}

/// Contracts from evm-smith, explored once, called with each sample of calldata: exactly
/// one path holds, and under that call it ends, logs and leaves storage as evm2 does.
/// With `symbolic_inputs`, the exploration leaves the caller, value, timestamp, balance and
/// storage symbolic too, and each call draws them at random.
fn contracts_under_each_input(symbolic_inputs: bool) -> (u32, usize, ContractSkips, ConcreteTally) {
    let mut tally = ConcreteTally::default();
    let mut skipped = ContractSkips::default();
    let mut compared = 0u32;
    let mut paths = 0usize;
    for seed in 0..CONTRACT_SEEDS {
        let Some(Explored {
            contract,
            value,
            mut pool,
            hashes,
            exploration,
        }) = explored_contract(seed, symbolic_inputs)
        else {
            skipped.too_large += 1;
            continue;
        };
        paths += exploration.paths.len();
        let mut rng = fastrand::Rng::with_seed(seed);
        for sample in samples(&mut rng, &contract) {
            let inputs = if symbolic_inputs {
                random_inputs(&mut rng, &contract)
            } else {
                TxInputs::concrete(value)
            };
            let model_inputs = symbolic_inputs.then_some(&inputs);
            let context = format!(
                "seed {seed}, calldata {}, caller {}, value {}, timestamp {}, balance {}, code {}",
                alloy_primitives::hex::encode(&sample),
                inputs.caller,
                inputs.value,
                inputs.timestamp,
                inputs.balance,
                alloy_primitives::hex::encode(&contract.code)
            );
            let Some(theirs) = evm2_run(&contract.code, &sample, &inputs) else {
                skipped.out_of_gas += 1;
                continue;
            };
            if theirs.frame_out_of_gas {
                skipped.frame_out_of_gas += 1;
                continue;
            }
            let held = holding(
                &pool,
                &exploration,
                &sample,
                model_inputs,
                &theirs.gas_reads,
                &hashes,
            );
            let [path] = held.as_slice() else {
                panic!("{} paths hold, not one: {context}", held.len());
            };
            match &path.outcome {
                Outcome::Halted(Halt::MemoryLimit) => {
                    skipped.memory_limit += 1;
                    continue;
                }
                Outcome::AssertionFailed { pc } => {
                    panic!("an assertion failed at {pc:?} with no cheats")
                }
                Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
                Outcome::Stuck(stuck) => {
                    *skipped
                        .stuck
                        .entry(format!("{:?}", stuck.reason))
                        .or_default() += 1;
                    continue;
                }
                Outcome::Halted(_) => {}
            }
            let roots = roots(&mut pool, path);
            let model = calldata_model(
                &pool,
                &roots,
                &sample,
                model_inputs,
                &theirs.gas_reads,
                &hashes,
            )
            .unwrap_or_else(|| panic!("the path read a GAS evm2's run didn't: {context}"));
            let ours = evaluate(&mut pool, path, &model);
            assert_eq!(ours.halt, theirs.halt, "{context}");
            assert_eq!(ours.logs, theirs.logs, "{context}");
            assert_storage_matches(&ours, &theirs, &inputs, &context);
            compared += 1;
            // Random initial storage is a function here, not a map the world can hold.
            if !symbolic_inputs {
                check_concrete(
                    &contract.code,
                    &sample,
                    value,
                    &theirs,
                    &mut tally,
                    &context,
                );
            }
        }
    }
    (compared, paths, skipped, tally)
}

/// Contracts called with each sample of calldata, every other input concrete.
#[test]
fn evm_smith_contracts_match_evm2_under_each_input() {
    let (compared, paths, skipped, tally) = contracts_under_each_input(false);
    eprintln!("compared {compared} calls over {paths} paths; skipped {skipped:?}");
    eprintln!("concretely: {tally:?}");
    // The seeds are fixed, so these only change with the engine or evm-smith.
    assert!(compared >= 700, "most calls went uncompared: {skipped:?}");
    assert_eq!(
        skipped.too_large, 0,
        "evm-smith made a contract past the size limit"
    );
    assert_eq!(
        skipped.memory_limit, 0,
        "a call reached the engine's memory limit"
    );
    assert_eq!(
        skipped.out_of_gas, 0,
        "evm-smith's gas accounting fell short in evm2"
    );
    assert_eq!(
        skipped.frame_out_of_gas, 0,
        "a call or create ran out of gas in evm2, where the engine would go on"
    );
}

/// Contracts explored with symbolic environment inputs, called with each sample of
/// calldata under random caller, value, timestamp, balance and storage.
#[test]
fn evm_smith_contracts_match_evm2_under_each_symbolic_input() {
    let (compared, paths, skipped, _) = contracts_under_each_input(true);
    eprintln!("compared {compared} calls over {paths} paths; skipped {skipped:?}");
    // The seeds are fixed, so these only change with the engine or evm-smith.
    assert!(compared >= 1000, "most calls went uncompared: {skipped:?}");
    assert_eq!(
        skipped.memory_limit, 0,
        "a call reached the engine's memory limit"
    );
    assert_eq!(
        skipped.out_of_gas, 0,
        "evm-smith's gas accounting fell short in evm2"
    );
    assert_eq!(
        skipped.frame_out_of_gas, 0,
        "a call or create ran out of gas in evm2, where the engine would go on"
    );
    assert_eq!(
        skipped.too_large, 0,
        "evm-smith made a contract past the size limit"
    );
}

/// What replaying contract paths found, and how often.
#[derive(Debug, Default)]
struct Replays {
    /// Paths with a witness, replayed under it.
    witnessed: u32,
    /// Paths Bitwuzla found inputs for, replayed under its model: those without a usable
    /// witness, and those whose witness leaves a preferred input at its default.
    solved: u32,
    /// Paths Bitwuzla proved can't hold, with the environment's assumptions: explored for
    /// nothing, or only under inputs no transaction has.
    unsat: u32,
    /// Bitwuzla couldn't decide, or decided only with `EXP` uninterpreted.
    undecided: u32,
    stuck: BTreeMap<String, u32>,
    /// The path's choice or results depend on `GAS`.
    symbolic: u32,
    /// Sides the branch checker pruned, each confirmed unsatisfiable.
    pruned: u32,
    /// The model's inputs satisfy the path only with the hash values it made up for
    /// keccak, which evm2 computes for real.
    collision_dependent: u32,
    /// Replays that ran out of gas in evm2, in the transaction or a frame below it, where
    /// the engine, which doesn't count gas, went on. A create that collides with an
    /// account takes all the gas it was given, for one.
    out_of_gas: u32,
    /// Replays whose caller wasn't `CALLER`, whose value, timestamp, or balance beyond the
    /// value wasn't the default, and whose target storage held a nonzero slot evm2 read.
    varied: [u32; 5],
}

/// The conjunction of `constraints`, as one query.
fn query(pool: &mut ExprPool, constraints: &[ExprId]) -> ouroboros_smt::Script {
    let truth = pool.bool_const(true);
    let all = constraints
        .iter()
        .fold(truth, |all, &next| pool.and(all, next).unwrap());
    ouroboros_smt::print(pool, all).unwrap()
}

/// The inputs a transaction can set, by the name the engine gives their variable.
const INPUTS: [&str; 8] = [
    "calldata#",
    "calldatasize#",
    "caller#",
    "origin#",
    "callvalue#",
    "timestamp#",
    "balance#",
    "storage#",
];

/// Every expression `roots` reach, each once.
fn subexpressions(pool: &ExprPool, roots: &[ExprId]) -> std::collections::BTreeSet<ExprId> {
    let mut seen = std::collections::BTreeSet::new();
    let mut pending = roots.to_vec();
    while let Some(id) = pending.pop() {
        if seen.insert(id) {
            pool.for_each_child(id, |child| pending.push(child));
        }
    }
    seen
}

/// The input variables `roots` mention, by name prefix: each the expression of the
/// variable itself.
fn input_vars(pool: &ExprPool, roots: &[ExprId]) -> BTreeMap<&'static str, ExprId> {
    let mut vars = BTreeMap::new();
    for id in subexpressions(pool, roots) {
        if let Node::Var(var) = pool.node(id) {
            let name = pool.var_name(*var);
            if let Some(prefix) = INPUTS.iter().find(|prefix| name.starts_with(*prefix)) {
                assert!(
                    vars.insert(*prefix, id).is_none_or(|other| other == id),
                    "two variables named {prefix}"
                );
            }
        }
    }
    vars
}

/// What the replay asks for first, so models don't all sit at the smallest values: a
/// balance beyond the value sent, and nonzero values in the slots the path reads from the
/// target's initial storage.
fn preferences(
    pool: &mut ExprPool,
    roots: &[ExprId],
    vars: &BTreeMap<&str, ExprId>,
) -> Vec<ExprId> {
    let mut preferences = Vec::new();
    if let Some(&balance) = vars.get("balance#") {
        let value = match vars.get("callvalue#") {
            Some(&value) => value,
            None => pool.word(U256::ZERO),
        };
        preferences.push(pool.ult(value, balance).unwrap());
    }
    if let Some(&storage) = vars.get("storage#") {
        let reads: Vec<ExprId> = subexpressions(pool, roots)
            .into_iter()
            .filter(|&id| matches!(*pool.node(id), Node::Select { array, index: _ } if array == storage))
            .collect();
        let zero = pool.word(U256::ZERO);
        for read in reads {
            let is_zero = pool.eq(read, zero).unwrap();
            preferences.push(pool.not(is_zero).unwrap());
        }
    }
    preferences
}

/// Whether every variable `roots` mention is an input evm2 can be given.
fn replayable(pool: &ExprPool, roots: &[ExprId]) -> bool {
    roots.iter().all(|&root| {
        pool.free_vars(root).into_iter().all(|var| {
            let name = pool.var_name(var);
            INPUTS.iter().any(|prefix| name.starts_with(prefix))
        })
    })
}

/// What every real transaction satisfies, for the inputs `vars` holds: the origin is the
/// caller, the caller is no contract (EIP-3607), the target's balance holds the value
/// sent, and the value leaves `CALLER`'s balance representable.
fn assumptions(pool: &mut ExprPool, vars: &BTreeMap<&str, ExprId>) -> Vec<ExprId> {
    let mut assumptions = Vec::new();
    if let (Some(&caller), Some(&origin)) = (vars.get("caller#"), vars.get("origin#")) {
        assumptions.push(pool.eq(caller, origin).unwrap());
    }
    for name in ["caller#", "origin#"] {
        if let Some(&sender) = vars.get(name) {
            let target = pool
                .bv_const(U256::from_be_slice(TARGET.as_slice()), Width::ADDRESS)
                .unwrap();
            let is_target = pool.eq(sender, target).unwrap();
            assumptions.push(pool.not(is_target).unwrap());
        }
    }
    if let Some(&value) = vars.get("callvalue#") {
        let most = pool.word(U256::MAX - CALLER_BALANCE);
        let too_much = pool.ult(most, value).unwrap();
        assumptions.push(pool.not(too_much).unwrap());
        if let Some(&balance) = vars.get("balance#") {
            let short = pool.ult(balance, value).unwrap();
            assumptions.push(pool.not(short).unwrap());
        }
    }
    assumptions
}

/// `vars`' values under `model`, added to `hashes`, without `model`'s function tables: a
/// solver makes up keccak outputs and block hashes, and evaluating without them computes
/// the real ones.
fn inputs_of(
    pool: &ExprPool,
    vars: &BTreeMap<&str, ExprId>,
    model: &Model,
    hashes: &Model,
) -> Model {
    let mut inputs = hashes.clone();
    for &id in vars.values() {
        let Node::Var(var) = *pool.node(id) else {
            unreachable!("input_vars holds variables only");
        };
        if let Some(value) = model.var(var) {
            inputs.assign(pool, var, value.clone()).unwrap();
        }
    }
    inputs
}

/// The value `model` gives the input variable `name`, if the path mentions it.
fn input_value(
    pool: &ExprPool,
    vars: &BTreeMap<&str, ExprId>,
    model: &Model,
    name: &str,
) -> Option<Value> {
    let &id = vars.get(name)?;
    Some(ouroboros_expr::eval(pool, model, id))
}

fn bv(value: Option<Value>) -> Option<U256> {
    match value? {
        Value::Bv { value, width: _ } => Some(value),
        other @ (Value::Bool(_) | Value::Array(_)) => panic!("an input evaluated to {other:?}"),
    }
}

/// The calldata `model` sets: `calldatasize#` bytes of `calldata#`.
fn calldata_of(pool: &ExprPool, vars: &BTreeMap<&str, ExprId>, model: &Model) -> Vec<u8> {
    let size = bv(input_value(pool, vars, model, "calldatasize#")).unwrap_or(U256::ZERO);
    let bytes = match input_value(pool, vars, model, "calldata#") {
        Some(Value::Array(bytes)) => Some(bytes),
        Some(other @ (Value::Bool(_) | Value::Bv { .. })) => panic!("calldata is {other:?}"),
        None => None,
    };
    (0..usize::try_from(size).unwrap())
        .map(|i| {
            bytes
                .as_ref()
                .map_or(0, |bytes| u8::try_from(bytes.get(U256::from(i))).unwrap())
        })
        .collect()
}

/// The transaction `model` describes. The sender is the caller, or the origin if the path
/// reads only that. Inputs the path doesn't mention take values any transaction can have:
/// `CALLER`, no value, and a balance of exactly the value sent.
fn tx_inputs_of(
    pool: &ExprPool,
    vars: &BTreeMap<&str, ExprId>,
    model: &Model,
    symbolic_inputs: bool,
    value: U256,
) -> TxInputs {
    if !symbolic_inputs {
        return TxInputs::concrete(value);
    }
    let value = bv(input_value(pool, vars, model, "callvalue#")).unwrap_or(U256::ZERO);
    let caller = bv(input_value(pool, vars, model, "caller#"))
        .or_else(|| bv(input_value(pool, vars, model, "origin#")))
        .map_or(CALLER, |sender| Address::from_word(sender.into()));
    let storage = match input_value(pool, vars, model, "storage#") {
        Some(Value::Array(storage)) => Some(storage),
        Some(other @ (Value::Bool(_) | Value::Bv { .. })) => panic!("storage is {other:?}"),
        None => None,
    };
    TxInputs {
        caller,
        value,
        timestamp: bv(input_value(pool, vars, model, "timestamp#")).unwrap_or(U256::from(1u8)),
        balance: bv(input_value(pool, vars, model, "balance#")).unwrap_or(value),
        caller_balance: CALLER_BALANCE,
        storage,
    }
}

/// The path's storage as evm2 left it: every slot the path wrote holds the same value,
/// and evm2 changed no slot the path didn't write.
fn assert_storage_matches(ours: &Evm2Run, theirs: &Evm2Run, inputs: &TxInputs, context: &str) {
    for (address, written) in &ours.written {
        for (&key, &value) in written {
            let after = theirs
                .slots
                .get(address)
                .and_then(|slots| slots.get(&key))
                .map_or_else(
                    || {
                        if *address == TARGET {
                            inputs.initial(key)
                        } else {
                            U256::ZERO
                        }
                    },
                    |&(_, after)| after,
                );
            assert_eq!(value, after, "slot {key} of {address}: {context}");
        }
    }
    for (address, slots) in &theirs.slots {
        for (key, &(before, after)) in slots {
            if before != after {
                assert!(
                    ours.written
                        .get(address)
                        .is_some_and(|written| written.contains_key(key)),
                    "evm2 changed slot {key} of {address}, which the path didn't write: {context}"
                );
            }
        }
    }
}

/// Every path of every contract, replayed: a path's witness, or else a model Bitwuzla
/// finds for it, gives the inputs under which evm2 ends, logs and leaves storage as the
/// path says. Every side the branch checker pruned is unsatisfiable. A model whose
/// inputs satisfy the path only with the keccak values it made up is a replay
/// disagreement, not a mismatch: it is counted and left out.
fn replay(symbolic_inputs: bool) -> Replays {
    let solver = ouroboros_smt::Solver::default().with_time_limit_ms(10_000);
    let mut replays = Replays::default();
    for seed in 0..CONTRACT_SEEDS {
        let Some(Explored {
            contract,
            value,
            mut pool,
            hashes,
            exploration,
        }) = explored_contract(seed, symbolic_inputs)
        else {
            continue;
        };
        let context = format!(
            "seed {seed}, code {}",
            alloy_primitives::hex::encode(&contract.code)
        );
        for side in &exploration.infeasible {
            let script = query(&mut pool, side);
            match solver.check(&pool, &script).unwrap() {
                ouroboros_smt::Verdict::Unsat => replays.pruned += 1,
                ouroboros_smt::Verdict::Sat(model) => panic!(
                    "the branch checker pruned a side with inputs {:?}: {context}",
                    calldata_of(&pool, &input_vars(&pool, side), &model)
                ),
                ouroboros_smt::Verdict::SatAbstracted(_)
                | ouroboros_smt::Verdict::Unknown { .. } => {
                    replays.undecided += 1;
                }
            }
        }
        for path in &exploration.paths {
            match &path.outcome {
                Outcome::AssertionFailed { pc } => {
                    panic!("an assertion failed at {pc:?} with no cheats")
                }
                Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
                Outcome::Stuck(stuck) => {
                    *replays
                        .stuck
                        .entry(format!("{:?}", stuck.reason))
                        .or_default() += 1;
                    continue;
                }
                Outcome::Halted(_) => {}
            }
            let roots = roots(&mut pool, path);
            if !replayable(&pool, &roots) {
                replays.symbolic += 1;
                continue;
            }
            let vars = input_vars(&pool, &roots);
            let assumptions = assumptions(&mut pool, &vars);
            let holds = |pool: &ExprPool, model: &Model| {
                let mut evaluator = Evaluator::new(pool, model);
                path.state
                    .constraints()
                    .iter()
                    .chain(&assumptions)
                    .all(|&constraint| evaluator.eval(constraint) == Value::Bool(true))
            };
            let witness = path
                .state
                .witness()
                .map(|witness| inputs_of(&pool, &vars, witness, &hashes))
                .filter(|witness| holds(&pool, witness));
            let preferred = preferences(&mut pool, &roots, &vars);
            // A witness leaves balance and storage at their defaults, so a path that reads
            // them also replays under a model that prefers other values.
            let needs_solver = witness.as_ref().is_none_or(|witness| {
                let mut evaluator = Evaluator::new(&pool, witness);
                !preferred
                    .iter()
                    .all(|&preference| evaluator.eval(preference) == Value::Bool(true))
            });
            let mut models = Vec::new();
            if let Some(witness) = witness {
                replays.witnessed += 1;
                models.push(witness);
            }
            if needs_solver {
                let mut constraints = path.state.constraints().to_vec();
                constraints.extend(&assumptions);
                let mut verdict = ouroboros_smt::Verdict::Unsat;
                if !preferred.is_empty() {
                    let mut wanted = constraints.clone();
                    wanted.extend(preferred);
                    let script = query(&mut pool, &wanted);
                    verdict = solver.check(&pool, &script).unwrap();
                }
                if models.is_empty() && matches!(verdict, ouroboros_smt::Verdict::Unsat) {
                    let script = query(&mut pool, &constraints);
                    verdict = solver.check(&pool, &script).unwrap();
                }
                match verdict {
                    ouroboros_smt::Verdict::Sat(model) => {
                        let model = inputs_of(&pool, &vars, &model, &hashes);
                        if holds(&pool, &model) {
                            replays.solved += 1;
                            models.push(model);
                        } else {
                            replays.collision_dependent += 1;
                        }
                    }
                    ouroboros_smt::Verdict::Unsat => {
                        if models.is_empty() {
                            replays.unsat += 1;
                        }
                    }
                    ouroboros_smt::Verdict::SatAbstracted(_)
                    | ouroboros_smt::Verdict::Unknown { .. } => replays.undecided += 1,
                }
            }
            for model in models {
                let calldata = calldata_of(&pool, &vars, &model);
                let inputs = tx_inputs_of(&pool, &vars, &model, symbolic_inputs, value);
                let context = format!(
                    "calldata {}, caller {}, value {}, timestamp {}, balance {}, {context}",
                    alloy_primitives::hex::encode(&calldata),
                    inputs.caller,
                    inputs.value,
                    inputs.timestamp,
                    inputs.balance,
                );
                let ours = evaluate(&mut pool, path, &model);
                let Some(theirs) = evm2_run(&contract.code, &calldata, &inputs)
                    .filter(|theirs| !theirs.frame_out_of_gas)
                else {
                    replays.out_of_gas += 1;
                    continue;
                };
                assert_eq!(ours.halt, theirs.halt, "{context}");
                assert_eq!(ours.logs, theirs.logs, "{context}");
                assert_storage_matches(&ours, &theirs, &inputs, &context);
                let read_nonzero = theirs
                    .slots
                    .get(&TARGET)
                    .is_some_and(|slots| slots.values().any(|&(before, _)| !before.is_zero()));
                for (count, varied) in replays.varied.iter_mut().zip([
                    inputs.caller != CALLER,
                    !inputs.value.is_zero(),
                    inputs.timestamp != U256::from(1u8),
                    inputs.balance != inputs.value,
                    read_nonzero,
                ]) {
                    *count += u32::from(varied);
                }
            }
        }
    }
    replays
}

fn assert_replayed(replays: &Replays) {
    assert!(
        replays.witnessed + replays.solved >= 1200,
        "too few paths replayed: {replays:?}"
    );
    assert!(replays.pruned >= 100, "too few pruned sides: {replays:?}");
    assert_eq!(replays.undecided, 0, "{replays:?}");
    assert!(
        replays.collision_dependent * 100 <= replays.witnessed + replays.solved,
        "more than 1% of models hold only with made-up hashes: {replays:?}"
    );
    assert!(
        replays.out_of_gas * 100 <= replays.witnessed + replays.solved,
        "more than 1% of replays ran out of gas in evm2: {replays:?}"
    );
}

/// The replay with only calldata symbolic.
#[test]
fn evm_smith_contract_paths_replay_through_evm2() {
    let replays = replay(false);
    eprintln!("replayed {replays:?}");
    assert_replayed(&replays);
}

/// The replay with the caller, origin, value, timestamp, and the target's balance and
/// storage symbolic too, each set in evm2 to the model's value.
#[test]
fn evm_smith_contract_paths_replay_with_symbolic_inputs() {
    let replays = replay(true);
    eprintln!("replayed with symbolic inputs {replays:?}");
    assert_replayed(&replays);
    assert!(
        replays.varied.iter().all(|&count| count > 0),
        "some input never left its default: {replays:?}"
    );
}
