//! The concrete interpreter must agree with evm2, the interpreter forge runs, and with the
//! symbolic engine on the same programs: same halt, return or revert data, storage and logs,
//! and what it records must be what an evm2 inspector sees. With evm2 also the gas used and
//! refunded, what the caller and the coinbase hold afterwards, and which transactions are
//! rejected; the engine counts no gas, so it is compared only on runs where nothing ran out
//! of it. Programs come from `programs`.
//!
//! The symbolic engine is compared exactly; evm2 up to which invalid byte it hit, which it
//! doesn't report.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;
use std::rc::Rc;

use alloy_primitives::{Address, B256, U256};
use ouroboros_concrete::{
    Account, Authorization, Block, Code, Config, Halt, Interp, Log, Outcome, Record, Rejected,
    Semantics, To, Tx as ConcreteTx, TxLists, World,
};
use ouroboros_evm::{Calldata, Env, Hardfork, InitialStorage, Input, MemSize, Program, explore};
use ouroboros_expr::ExprPool;
use proptest::prelude::*;

mod common;
#[expect(dead_code, reason = "the corpus tests' transactions")]
mod evm2state;
mod programs;
use alloy_consensus::transaction::{Recovered, TxEip4844Variant};
use alloy_consensus::{TxEip2930, TxEip4844, TxEip7702, TxLegacy};
use alloy_eips::eip2930::{AccessList, AccessListItem};
use alloy_eips::eip7702::{Authorization as Eip7702Authorization, SignedAuthorization};
use alloy_primitives::{Bytes, TxKind};
use common::{
    Oracle, comparable, engine_halt, engine_logs, engine_writes, evm2_gas, evm2_halt, evm2_logs,
};
use evm2::env::BlockEnvExt;
use evm2::ethereum::{LazyTxEip7702, TxEnvelope, ethereum_tx_registry};
use evm2::registry::HandlerError;
use evm2::{BaseEvmTypes, Evm, ExecutionConfig, Precompiles, Version};
use evm2state::{AccountState, State, apply, bytecode, db_of, spec};
use programs::{
    CALL_GAS, CALLEE, CALLER_BALANCE, CallSite, CreateSite, EMPTY, Item, TARGET, TX_GAS, Tx,
    assemble, branch_condition, call_site, caller_balance, caller_code, constant_operand,
    create_code, create_site, initcode, item, precompile, precompile_input, raw_code, returning,
    tx, word,
};

/// What a run did, in the terms all three are compared in.
#[derive(Debug, PartialEq, Eq)]
struct Run {
    halt: Halt,
    logs: Vec<Log>,
    /// Nonzero storage of the target and the callee.
    storage: [BTreeMap<U256, U256>; 2],
}

/// What a run paid and the accounts it changed past the target's and the callee's storage,
/// compared with evm2 only.
#[derive(Debug, PartialEq, Eq)]
struct Paid {
    /// Gas used and refunded.
    gas: (u64, u64),
    /// What the caller, the coinbase, the target and the callee hold afterwards.
    balances: [U256; 4],
    /// The target's and the callee's nonces, which their creates raise.
    nonces: [u64; 2],
    /// Every other account that isn't empty afterwards: those creates made, and those value
    /// went to.
    accounts: BTreeMap<Address, Created>,
}

/// An account's balance, nonce, code and nonzero storage.
type Created = AccountState;

/// What a run starts from besides the programs: the fork, the target's nonce and storage,
/// and more accounts, each with a balance, a nonce and code.
struct Setup {
    fork: Hardfork,
    target_nonce: u64,
    /// The target's slots before the transaction: their originals, for SSTORE's gas and
    /// refunds.
    target_storage: Vec<(U256, U256)>,
    accounts: Vec<(Address, U256, u64, Vec<u8>)>,
    /// The transaction's access list, blobs and authorizations.
    lists: TxLists,
}

impl Setup {
    fn osaka() -> Self {
        Self {
            fork: Hardfork::Osaka,
            target_nonce: 0,
            target_storage: Vec::new(),
            accounts: Vec::new(),
            lists: TxLists::default(),
        }
    }

    /// The accounts compared in [`Paid::accounts`]: not the target, callee, empty account,
    /// caller or coinbase.
    fn other(tx: &Tx, address: Address) -> bool {
        ![TARGET, CALLEE, EMPTY, tx.caller, tx.coinbase].contains(&address)
    }
}

/// How the concrete interpreter's transaction ended.
enum Ours {
    Ran(Box<(Run, Paid)>),
    Rejected(Rejected),
    /// At a limit, or at what it doesn't run yet.
    Skipped,
}

// ---------- the concrete interpreter ----------

const MEMORY_LIMIT: usize = 1 << 20;
const STEP_LIMIT: u64 = 10_000;

fn concrete_config(fork: Hardfork) -> Config {
    Config {
        memory_limit: MEMORY_LIMIT,
        // Fewer jumps than the engine's steps, so it never gives up first.
        jump_limit: STEP_LIMIT,
        hardfork: fork,
        code_size_limit: 0x6000,
        cheatcodes: false,
        tx_gas_cap: true,
        isolate: false,
        one_test: false,
        semantics: Semantics::Forge,
        // The fast loop from the first run, so these compare its translation.
        translate_after: 0,
    }
}

fn world(code: &[u8], callee: &[u8], tx: &Tx, setup: &Setup) -> World {
    let mut world = World::default();
    let code_of = |bytes: &[u8]| Rc::new(Code::new(bytes, setup.fork));
    let mut target = Account::with_code(code_of(code));
    target.nonce = setup.target_nonce;
    target.storage = setup.target_storage.iter().copied().collect();
    world.accounts.insert(TARGET, target);
    if !callee.is_empty() {
        world
            .accounts
            .insert(CALLEE, Account::with_code(code_of(callee)));
    }
    world
        .accounts
        .insert(EMPTY, Account::with_code(code_of(&[])));
    let mut caller = Account::with_code(code_of(&[]));
    caller.balance = CALLER_BALANCE;
    caller.nonce = 1;
    world.accounts.insert(tx.caller, caller);
    for (address, balance, nonce, code) in &setup.accounts {
        let mut account = Account::with_code(code_of(code));
        account.balance = *balance;
        account.nonce = *nonce;
        world.accounts.insert(*address, account);
    }
    world
}

/// Runs `tx` to `to` with `code` at the target and `callee` at the callee.
fn ours(code: &[u8], callee: &[u8], tx: &Tx, to: To, setup: &Setup) -> (Ours, Record) {
    ours_in(world(code, callee, tx, setup), tx, to, setup)
}

/// Runs `tx` to `to` in `world`.
fn ours_in(world: World, tx: &Tx, to: To, setup: &Setup) -> (Ours, Record) {
    let block = Block {
        coinbase: tx.coinbase,
        timestamp: tx.timestamp,
        number: tx.number,
        prevrandao: tx.prevrandao.into(),
        gas_limit: U256::from(tx.gas_limit),
        chain_id: U256::from(tx.chain_id),
        basefee: U256::from(tx.basefee),
        // evm2's default: no excess blob gas.
        blob_basefee: U256::from(1u8),
    };
    let mut interp = Interp::new(world, block, concrete_config(setup.fork), Record::default());
    let outcome = interp.transact(&ConcreteTx {
        caller: tx.caller,
        origin: tx.caller,
        to,
        value: tx.value,
        input: tx.calldata.clone(),
        gas_price: U256::from(tx.gas_price),
        gas_limit: tx.gas,
        lists: setup.lists.clone(),
    });
    let halt = match outcome {
        Outcome::Halted(Halt::MemoryLimit)
        | Outcome::Unsupported { .. }
        | Outcome::JumpLimit
        | Outcome::AssertionFailed
        | Outcome::AssumedAway
        | Outcome::Diverged(_)
        | Outcome::Fork(_) => {
            return (Ours::Skipped, interp.rec);
        }
        Outcome::Rejected(why) => return (Ours::Rejected(why), interp.rec),
        Outcome::Halted(halt) => halt,
    };
    let balances = [tx.caller, tx.coinbase, TARGET, CALLEE].map(|address| {
        interp
            .world
            .accounts
            .get(&address)
            .map_or(U256::ZERO, |account| account.balance)
    });
    let accounts = interp
        .world
        .accounts
        .iter()
        .filter(|&(&address, _)| Setup::other(tx, address))
        .map(|(&address, account)| {
            let storage: BTreeMap<U256, U256> =
                account.storage.iter().map(|(&k, &v)| (k, v)).collect();
            let code = account.code.bytes().to_vec();
            (address, (account.balance, account.nonce, code, storage))
        })
        .filter(|(_, (balance, nonce, code, storage))| {
            !balance.is_zero() || *nonce != 0 || !code.is_empty() || !storage.is_empty()
        })
        .collect();
    let paid = Paid {
        gas: (interp.gas_used, interp.gas_refunded),
        balances,
        nonces: [TARGET, CALLEE].map(|address| {
            interp
                .world
                .accounts
                .get(&address)
                .map_or(0, |account| account.nonce)
        }),
        accounts,
    };
    let storage = [TARGET, CALLEE].map(|address| {
        interp
            .world
            .accounts
            .get(&address)
            .map_or_default(|account| account.storage.iter().map(|(&k, &v)| (k, v)).collect())
    });
    let run = Run {
        halt,
        logs: interp.logs.clone(),
        storage,
    };
    (Ours::Ran(Box::new((run, paid))), interp.rec)
}

// ---------- the symbolic engine ----------

fn engine_account(code: Vec<u8>, balance: U256, nonce: u64) -> ouroboros_evm::Account {
    ouroboros_evm::Account {
        code,
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(balance),
        nonce,
    }
}

fn engine_env(tx: &Tx, callee: &[u8], setup: &Setup) -> Env {
    let mut accounts = BTreeMap::from([
        (tx.caller, engine_account(Vec::new(), caller_balance(tx), 1)),
        (EMPTY, engine_account(Vec::new(), U256::ZERO, 0)),
    ]);
    if !callee.is_empty() {
        accounts.insert(CALLEE, engine_account(callee.to_vec(), U256::ZERO, 0));
    }
    for (address, balance, nonce, code) in &setup.accounts {
        accounts.insert(*address, engine_account(code.clone(), *balance, *nonce));
    }
    Env {
        address: TARGET,
        caller: Input::Concrete(tx.caller),
        origin: Input::Concrete(tx.caller),
        callvalue: Input::Concrete(tx.value),
        calldata: Calldata::Concrete(tx.calldata.clone()),
        gasprice: U256::from(tx.gas_price),
        coinbase: Input::Concrete(tx.coinbase),
        timestamp: Input::Concrete(tx.timestamp),
        number: tx.number,
        prevrandao: tx.prevrandao.into(),
        gaslimit: U256::from(tx.gas_limit),
        chainid: U256::from(tx.chain_id),
        basefee: U256::from(tx.basefee),
        blobbasefee: U256::from(1u8),
        storage: InitialStorage::Concrete(setup.target_storage.iter().copied().collect()),
        balance: Input::Concrete(tx.value),
        nonce: setup.target_nonce,
        accounts,
    }
}

/// The engine's run, or `None` where it gave up at its step limit.
fn engine(code: &[u8], callee: &[u8], tx: &Tx, setup: &Setup) -> Option<Run> {
    let config = ouroboros_evm::Config {
        memory_limit: MemSize::new(MEMORY_LIMIT),
        step_limit: STEP_LIMIT,
        hardfork: setup.fork,
        ..ouroboros_evm::Config::default()
    };
    let mut pool = ExprPool::new();
    let exploration = explore(
        &mut pool,
        &Program::decode(code),
        &engine_env(tx, callee, setup),
        &config,
    );
    let [path] = exploration.paths.as_slice() else {
        panic!("a concrete run forked");
    };
    let halt = engine_halt(&path.outcome)?;
    let logs = engine_logs(&path.logs);
    let storage = [TARGET, CALLEE].map(|address| {
        let mut slots = engine_writes(&mut pool, path.state.storage(address));
        slots.retain(|_, value| !value.is_zero());
        slots
    });
    Some(Run {
        halt,
        logs,
        storage,
    })
}

// ---------- evm2 ----------

/// The concrete interpreter's reason for evm2's rejection.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "the rest are rejections of transaction kinds and fields the tests never send"
)]
fn rejected(why: &HandlerError) -> Rejected {
    match why {
        HandlerError::TxGasLimitGreaterThanCap { .. } => Rejected::GasLimitAboveCap,
        HandlerError::GasLimitMoreThanBlock { .. } => Rejected::GasLimitAboveBlock,
        HandlerError::FeeCapLessThanBaseFee { .. } => Rejected::GasPriceBelowBaseFee,
        HandlerError::IntrinsicGasTooLow { .. } => Rejected::IntrinsicGasAboveLimit,
        HandlerError::GasLimitBelowFloor { .. } => Rejected::FloorGasAboveLimit,
        HandlerError::NonceOverflow => Rejected::NonceOverflow,
        HandlerError::CreateInitCodeSizeLimit { .. } => Rejected::InitCodeSizeLimit,
        HandlerError::InsufficientFunds { .. } => Rejected::InsufficientFunds,
        // The registry of a fork before Cancun or Prague has no handler for the type.
        HandlerError::UnsupportedTransactionType(3) => Rejected::BlobsBeforeCancun,
        HandlerError::UnsupportedTransactionType(4) => Rejected::AuthorizationsBeforePrague,
        HandlerError::BlobFeeCapLessThanBlobBaseFee { .. } => Rejected::BlobFeeBelowBlobBaseFee,
        HandlerError::BlobVersionNotSupported => Rejected::BlobVersion,
        HandlerError::TooManyBlobs { .. } => Rejected::TooManyBlobs,
        other => panic!("unexpected rejection {other:?}"),
    }
}

fn evm2_accepts(code: &[u8]) -> bool {
    bytecode(code).is_some()
}

/// The transaction as an Ethereum envelope: the type its lists need, with the fee cap and the
/// tip both the price, so that the price is what each gas unit costs.
fn envelope(tx: &Tx, to: To, lists: &TxLists) -> TxEnvelope {
    let kind = match to {
        To::Call(to) => TxKind::Call(to),
        To::Create => TxKind::Create,
    };
    let input = Bytes::from(tx.calldata.clone());
    let access_list = AccessList(
        lists
            .access_list
            .iter()
            .map(|(address, slots)| AccessListItem {
                address: *address,
                storage_keys: slots.iter().map(|&slot| B256::from(slot)).collect(),
            })
            .collect(),
    );
    let price = u128::from(tx.gas_price);
    let call = |kind: TxKind| match kind {
        TxKind::Call(to) => to,
        TxKind::Create => {
            panic!("no transaction type carries a create with blobs or authorizations")
        }
    };
    if !lists.authorizations.is_empty() {
        let (list, authorities): (Vec<_>, Vec<_>) = lists
            .authorizations
            .iter()
            .map(|auth| {
                let inner = Eip7702Authorization {
                    chain_id: auth.chain_id,
                    address: auth.address,
                    nonce: auth.nonce,
                };
                (
                    SignedAuthorization::new_unchecked(inner, 0, U256::ZERO, U256::ZERO),
                    auth.authority,
                )
            })
            .unzip();
        let inner = TxEip7702 {
            chain_id: tx.chain_id,
            nonce: 1,
            gas_limit: tx.gas,
            max_fee_per_gas: price,
            max_priority_fee_per_gas: price,
            to: call(kind),
            value: tx.value,
            access_list,
            authorization_list: list,
            input,
        };
        return TxEnvelope::Eip7702(LazyTxEip7702::from_cached_recovered_authorizations(
            inner,
            authorities,
        ));
    }
    if !lists.blob_hashes.is_empty() {
        return TxEnvelope::Eip4844(TxEip4844Variant::TxEip4844(TxEip4844 {
            chain_id: tx.chain_id,
            nonce: 1,
            gas_limit: tx.gas,
            max_fee_per_gas: price,
            max_priority_fee_per_gas: price,
            to: call(kind),
            value: tx.value,
            access_list,
            blob_versioned_hashes: lists.blob_hashes.clone(),
            max_fee_per_blob_gas: lists.max_fee_per_blob_gas.saturating_to(),
            input,
        }));
    }
    if !access_list.is_empty() {
        return TxEnvelope::Eip2930(TxEip2930 {
            chain_id: tx.chain_id,
            nonce: 1,
            gas_price: price,
            gas_limit: tx.gas,
            to: kind,
            value: tx.value,
            access_list,
            input,
        });
    }
    TxEnvelope::Legacy(TxLegacy {
        chain_id: None,
        nonce: 1,
        gas_price: price,
        gas_limit: tx.gas,
        to: kind,
        value: tx.value,
        input,
    })
}

/// evm2's run, what it paid and what its inspector saw, or why it rejected the transaction.
fn evm2_run(
    code: &[u8],
    callee: &[u8],
    tx: &Tx,
    to: To,
    setup: &Setup,
) -> Result<(Run, Paid, Oracle), Rejected> {
    // Every account as the transaction finds it.
    let mut accounts = State::new();
    accounts.insert(
        TARGET,
        (
            U256::ZERO,
            setup.target_nonce,
            code.to_vec(),
            setup.target_storage.iter().copied().collect(),
        ),
    );
    if !callee.is_empty() {
        accounts.insert(CALLEE, (U256::ZERO, 0, callee.to_vec(), BTreeMap::new()));
    }
    accounts.insert(EMPTY, AccountState::default());
    accounts.insert(tx.caller, (CALLER_BALANCE, 1, Vec::new(), BTreeMap::new()));
    for (address, balance, nonce, code) in &setup.accounts {
        accounts.insert(*address, (*balance, *nonce, code.clone(), BTreeMap::new()));
    }
    let spec = spec(setup.fork);
    let mut version = Version::new(spec);
    version.chain_id = tx.chain_id;
    // The interpreter's memory cap is the test's: past it a frame is rejected below.
    version.memory_limit = u64::MAX;
    let block = BlockEnvExt {
        number: tx.number,
        beneficiary: tx.coinbase,
        timestamp: tx.timestamp,
        gas_limit: U256::from(tx.gas_limit),
        basefee: U256::from(tx.basefee),
        prevrandao: tx.prevrandao.into(),
        // Before Paris the same instruction is `DIFFICULTY`, which the engine and the
        // interpreter read from prevrandao: forge's defaults leave both at zero.
        difficulty: tx.prevrandao.into(),
        blob_basefee: U256::from(1u8),
        ..BlockEnvExt::default()
    };
    let mut evm: Evm<'_, BaseEvmTypes> = Evm::new_with_execution_config(
        ExecutionConfig::for_spec_and_version(spec, version),
        spec,
        block,
        ethereum_tx_registry(spec),
        db_of(&accounts),
        Precompiles::base(spec),
    );
    let request = Recovered::new_unchecked(envelope(tx, to, &setup.lists), tx.caller);
    let mut oracle = Oracle::default();
    let executed = match evm.transact_with_inspector(&request, &mut oracle) {
        Ok(executed) => executed,
        Err(why) => return Err(rejected(&why)),
    };
    let result = executed.result().clone();
    apply(&executed, &mut accounts);
    let _ = executed.commit();
    let storage = [TARGET, CALLEE].map(|address| {
        accounts
            .get(&address)
            .map_or_default(|account| account.3.clone())
    });
    let balances = [tx.caller, tx.coinbase, TARGET, CALLEE].map(|address| {
        accounts
            .get(&address)
            .map_or(U256::ZERO, |account| account.0)
    });
    let nonces =
        [TARGET, CALLEE].map(|address| accounts.get(&address).map_or(0, |account| account.1));
    let others = accounts
        .iter()
        .filter(|&(&address, _)| Setup::other(tx, address))
        .filter(|(_, (balance, nonce, code, storage))| {
            !balance.is_zero() || *nonce != 0 || !code.is_empty() || !storage.is_empty()
        })
        .map(|(&address, account)| (address, account.clone()))
        .collect();
    let paid = Paid {
        gas: evm2_gas(&result),
        balances,
        nonces,
        accounts: others,
    };
    // A create transaction's deployment reports the code it returned, even from initcode
    // that stopped, where evm2 reports the stop: the same success, told apart only here.
    let halt = match (to, evm2_halt(&result)) {
        (To::Create, Halt::Stop) => Halt::Return(result.output.to_vec()),
        (_, halt) => halt,
    };
    let run = Run {
        halt,
        logs: evm2_logs(&result),
        storage,
    };
    Ok((run, paid, oracle))
}

// ---------- the comparison ----------

/// Runs `code` (calling `callee` if there is one) on all three and compares them.
fn check(code: &[u8], callee: &[u8], tx: &Tx) -> Result<(), TestCaseError> {
    check_in(code, callee, tx, &Setup::osaka())
}

/// `tx` with its block number at most `u64::MAX`. Past it, `BLOCKHASH` reads differ in the
/// database, not in evm2: evm2's test database hashes the whole number, where forge's, and
/// so the interpreter, hashes the number capped at `u64::MAX`.
fn capped(tx: &Tx) -> Tx {
    Tx {
        number: tx.number.min(U256::from(u64::MAX)),
        ..tx.clone()
    }
}

/// [`check`] from `setup`.
fn check_in(code: &[u8], callee: &[u8], tx: &Tx, setup: &Setup) -> Result<(), TestCaseError> {
    let tx = &capped(tx);
    prop_assume!(evm2_accepts(code) && evm2_accepts(callee));
    let context = format!(
        "code {} callee {}",
        alloy_primitives::hex::encode(code),
        alloy_primitives::hex::encode(callee)
    );
    // The trace is checked against the code that ran, which shares the clone's: whether a
    // jump is reported depends on whether that code was translated by then.
    let world = world(code, callee, tx, setup);
    let (ours, record) = ours_in(world.clone(), tx, To::Call(TARGET), setup);
    if matches!(ours, Ours::Skipped) {
        return Err(TestCaseError::reject("a limit, or not run yet"));
    }
    let ours = match (ours, evm2_run(code, callee, tx, To::Call(TARGET), setup)) {
        (Ours::Skipped, _) => unreachable!("skipped above"),
        (Ours::Rejected(why), theirs) => {
            prop_assert_eq!(Err(why), theirs.map(|_| ()), "rejection, {}", &context);
            return Ok(());
        }
        (Ours::Ran(..), Err(why)) => {
            return Err(TestCaseError::fail(format!(
                "evm2 rejected it ({why:?}), {context}"
            )));
        }
        (Ours::Ran(ran), Ok((theirs, their_paid, seen))) => {
            // A nested frame halted at the cap evm2 isn't given: the frame's failure
            // matches evm2's later one, but not what ran before it.
            if seen.largest_memory > MEMORY_LIMIT {
                return Err(TestCaseError::reject("a frame past the memory cap"));
            }
            let (ours, paid) = *ran;
            let comparable_ours = Run {
                halt: comparable(ours.halt.clone()),
                logs: ours.logs.clone(),
                storage: ours.storage.clone(),
            };
            prop_assert_eq!(&comparable_ours, &theirs, "evm2, {}", &context);
            prop_assert_eq!(&paid, &their_paid, "gas and balances, {}", &context);
            let seen_record = &seen.record;
            prop_assert_eq!(
                &record.storage,
                &seen_record.storage,
                "storage keys, {}",
                &context
            );
            if let Err(why) = common::same_trace(&record.trace, &seen_record.trace, &world) {
                return Err(TestCaseError::fail(format!("trace: {why}, {context}")));
            }
            prop_assert_eq!(
                common::without_old(&record.writes),
                seen_record.writes.clone(),
                "writes, {}",
                &context
            );
            prop_assert_eq!(
                &record.hashes,
                &seen_record.hashes,
                "hash inputs, {}",
                &context
            );
            if ours.halt == Halt::OutOfGas || seen.call_out_of_gas {
                return Ok(());
            }
            ours
        }
    };
    // Compared with evm2 already, so a run the engine gives up on still counts.
    let Some(engine) = engine(code, callee, tx, setup) else {
        return Ok(());
    };
    prop_assert_eq!(&ours, &engine, "the engine, {}", &context);
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn programs_match_evm2_and_the_engine(
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(item(), 1..60),
        tx in tx(),
    ) {
        check(&assemble(&prelude, &items), &[], &tx)?;
    }

    /// The target calls a generated callee with each kind of call.
    #[test]
    fn calls_match_evm2_and_the_engine(
        sites in prop::collection::vec(call_site(), 1..=3),
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(item(), 1..60),
        tx in tx(),
    ) {
        check(&caller_code(&sites), &assemble(&prelude, &items), &tx)?;
    }

    #[test]
    fn constant_operands_match_evm2_and_the_engine(
        groups in prop::collection::vec(constant_operand(), 1..24),
        tx in tx(),
    ) {
        let items: Vec<Item> = groups.into_iter().flatten().collect();
        check(&assemble(&[], &items), &[], &tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// Generated programs on each fork: its instructions and their gas. The call and create
    /// generators use PUSH0 and RETURNDATASIZE, so
    /// [`what_each_fork_changed_matches_evm2_and_the_engine`] runs calls and creates there.
    #[test]
    fn each_fork_matches_evm2_and_the_engine(
        fork in prop::sample::select(Hardfork::ALL.to_vec()),
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(item(), 1..60),
        tx in tx(),
    ) {
        let setup = Setup { fork, ..Setup::osaka() };
        check_in(&assemble(&prelude, &items), &[], &tx, &setup)?;
    }
}

/// A transaction to `to` that runs no generated code at the target: evm2 and the
/// interpreter must end it with the same halt, gas, balances and accounts.
fn check_tx(tx: &Tx, to: To, setup: &Setup) -> Result<(), TestCaseError> {
    let tx = &capped(tx);
    let (ours, _) = ours(&[], &[], tx, to, setup);
    match (ours, evm2_run(&[], &[], tx, to, setup)) {
        (Ours::Skipped, _) => return Err(TestCaseError::reject("a limit")),
        (Ours::Rejected(why), theirs) => {
            prop_assert_eq!(Err(why), theirs.map(|_| ()), "rejection");
        }
        (Ours::Ran(..), Err(why)) => {
            return Err(TestCaseError::fail(format!("evm2 rejected it ({why:?})")));
        }
        (Ours::Ran(ran), Ok((theirs, their_paid, _))) => {
            let (ours, paid) = *ran;
            prop_assert_eq!(comparable(ours.halt), theirs.halt, "halt");
            prop_assert_eq!(paid, their_paid, "gas, balances and accounts");
        }
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// The target passes precompile inputs to precompiles, with each kind of call and as
    /// much gas as the site names.
    #[test]
    fn precompile_calls_match_evm2_and_the_engine(
        sites in prop::collection::vec((call_site(), precompile()), 1..=3),
        input in precompile_input(),
        tx in tx(),
    ) {
        let sites: Vec<CallSite> = sites
            .into_iter()
            .map(|(site, to)| CallSite { to, ..site })
            .collect();
        check(&caller_code(&sites), &[], &Tx { calldata: input, ..tx })?;
    }

    /// A transaction sent to a precompile: its halt, the gas it used and what it paid.
    #[test]
    fn transactions_to_precompiles_match_evm2(
        to in precompile(),
        input in precompile_input(),
        tx in tx(),
    ) {
        check_tx(&Tx { calldata: input, ..tx }, To::Call(to), &Setup::osaka())?;
    }
}

proptest! {
    #[test]
    fn fused_branch_conditions_match_evm2_and_the_engine(
        groups in prop::collection::vec(branch_condition(), 1..24),
        tx in tx(),
    ) {
        let items: Vec<Item> = groups.into_iter().flatten().collect();
        check(&assemble(&[], &items), &[], &tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    #[test]
    fn raw_bytecode_matches_evm2_and_the_engine(code in raw_code(), tx in tx()) {
        // `GAS` is symbolic in the engine and a constant here.
        prop_assume!(!code.contains(&0x5a));
        check(&code, &[], &tx)?;
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// The target creates from generated initcode with `CREATE` and `CREATE2`, stores what
    /// each pushed, calls what it made, and stops or, now and then, reverts all of it. Most
    /// transactions get all the gas, which deposits and later sites need.
    #[test]
    fn creates_match_evm2_and_the_engine(
        sites in prop::collection::vec(create_site(), 1..=3),
        reverts in prop::bool::weighted(0.2),
        plenty in prop::bool::weighted(0.75),
        tx in tx(),
    ) {
        let gas = if plenty { TX_GAS } else { tx.gas };
        check(&create_code(&sites, reverts), &[], &Tx { gas, ..tx })?;
    }

    /// A transaction whose input is generated initcode.
    #[test]
    fn create_transactions_match_evm2(
        init in initcode(),
        plenty in prop::bool::weighted(0.75),
        tx in tx(),
    ) {
        let gas = if plenty { TX_GAS } else { tx.gas };
        check_tx(&Tx { calldata: init, gas, ..tx }, To::Create, &Setup::osaka())?;
    }
}

// ---------- creates the generators rarely reach ----------

/// Plenty of gas, at no price, from an account none of the others is.
fn plain_tx(gas: u64) -> Tx {
    Tx {
        caller: Address::with_last_byte(0x55),
        value: U256::ZERO,
        calldata: Vec::new(),
        gas_price: 0,
        coinbase: Address::ZERO,
        timestamp: U256::from(1u8),
        number: U256::from(1u8),
        prevrandao: alloy_primitives::B256::ZERO,
        gas_limit: u64::MAX,
        chain_id: 1,
        basefee: 0,
        gas,
    }
}

fn create(op: u8, init: Vec<u8>) -> CreateSite {
    CreateSite {
        op,
        value: 0,
        salt: 0,
        size: u16::try_from(init.len()).unwrap(),
        init,
        call: false,
    }
}

/// `check_in`, then the interpreter's own run.
fn checked(code: &[u8], callee: &[u8], tx: &Tx, setup: &Setup) -> (Run, Paid) {
    check_in(code, callee, tx, setup).unwrap();
    match ours(code, callee, tx, To::Call(TARGET), setup).0 {
        Ours::Ran(ran) => *ran,
        Ours::Rejected(why) => panic!("rejected: {why:?}"),
        Ours::Skipped => panic!("skipped"),
    }
}

fn word_of(address: Address) -> U256 {
    U256::from_be_slice(address.as_slice())
}

/// Slot `key` of the target after `run`.
fn slot(run: &Run, key: u8) -> U256 {
    run.storage[0]
        .get(&U256::from(key))
        .copied()
        .unwrap_or_default()
}

#[test]
fn a_create_where_an_account_holds_wei_keeps_the_wei() {
    let init = returning(0x60, 1);
    for (op, address) in [
        (0xf0, TARGET.create(0)),
        (0xf5, TARGET.create2_from_code([0; 32], &init)),
    ] {
        let setup = Setup {
            accounts: vec![(address, U256::from(5u8), 0, Vec::new())],
            ..Setup::osaka()
        };
        let code = create_code(&[create(op, init.clone())], false);
        let (run, paid) = checked(&code, &[], &plain_tx(1_000_000), &setup);
        assert_eq!(slot(&run, 0), word_of(address), "{op:#x}");
        assert_eq!(
            paid.accounts[&address],
            (U256::from(5u8), 1, vec![0x60], BTreeMap::new()),
            "{op:#x}"
        );
    }
}

#[test]
fn a_create_onto_code_or_a_nonce_collides() {
    let init = returning(0x60, 1);
    for (op, address) in [
        (0xf0, TARGET.create(0)),
        (0xf5, TARGET.create2_from_code([0; 32], &init)),
    ] {
        for (nonce, code) in [(0, vec![0x5f]), (1, Vec::new())] {
            let setup = Setup {
                accounts: vec![(address, U256::ZERO, nonce, code)],
                ..Setup::osaka()
            };
            let creates = create_code(&[create(op, init.clone())], false);
            let (run, paid) = checked(&creates, &[], &plain_tx(1_000_000), &setup);
            assert_eq!(slot(&run, 0), U256::ZERO, "{op:#x}, nonce {nonce}");
            // The creator's nonce goes up all the same.
            assert_eq!(paid.nonces[0], 1, "{op:#x}, nonce {nonce}");
        }
    }
}

#[test]
fn a_second_create2_with_the_same_salt_and_code_collides() {
    for init in [returning(0x60, 1), returning(0, 0)] {
        let site = create(0xf5, init.clone());
        let code = create_code(&[site.clone(), site], false);
        let (run, _) = checked(&code, &[], &plain_tx(1_000_000), &Setup::osaka());
        let address = TARGET.create2_from_code([0; 32], &init);
        assert_eq!(
            [slot(&run, 0), slot(&run, 1)],
            [word_of(address), U256::ZERO]
        );
    }
}

#[test]
fn a_creator_at_the_highest_nonce_fails_and_keeps_it() {
    let setup = Setup {
        target_nonce: u64::MAX,
        ..Setup::osaka()
    };
    for op in [0xf0, 0xf5] {
        let code = create_code(&[create(op, returning(0x60, 1))], false);
        let (run, paid) = checked(&code, &[], &plain_tx(1_000_000), &setup);
        assert_eq!(slot(&run, 0), U256::ZERO, "{op:#x}");
        assert_eq!(paid.nonces[0], u64::MAX, "{op:#x}");
    }
}

#[test]
fn a_create_sending_more_than_the_balance_fails() {
    let site = CreateSite {
        value: 2,
        ..create(0xf0, returning(0x60, 1))
    };
    let tx = Tx {
        value: U256::from(1u8),
        ..plain_tx(1_000_000)
    };
    let (run, paid) = checked(&create_code(&[site], false), &[], &tx, &Setup::osaka());
    assert_eq!(slot(&run, 0), U256::ZERO);
    // Failing before the address is known, it leaves the nonce as it was.
    assert_eq!(paid.nonces[0], 0);
}

/// argotorg/hevm#1297: a create the creator can't fund fails before the nonce goes up, even
/// onto an occupied address, so the funded create after it goes to the same address and
/// collides there.
#[test]
fn an_underfunded_create_onto_an_occupied_address_keeps_the_nonce() {
    let init = returning(0x60, 1);
    for (op, address) in [
        (0xf0, TARGET.create(0)),
        (0xf5, TARGET.create2_from_code([0; 32], &init)),
    ] {
        let setup = Setup {
            accounts: vec![(address, U256::ZERO, 0, vec![0x5f])],
            ..Setup::osaka()
        };
        let underfunded = CreateSite {
            value: 2,
            ..create(op, init.clone())
        };
        let code = create_code(&[underfunded, create(op, init.clone())], false);
        let tx = Tx {
            value: U256::from(1u8),
            ..plain_tx(1_000_000)
        };
        let (run, paid) = checked(&code, &[], &tx, &setup);
        assert_eq!([slot(&run, 0), slot(&run, 1)], [U256::ZERO; 2], "{op:#x}");
        assert_eq!(paid.nonces[0], 1, "{op:#x}");
    }
}

/// argotorg/hevm#1297: a CREATE2 whose initcode reverts leaves its destination warm, so
/// EXTCODESIZE of it after costs 100, not 2600: the gas both interpreters charge is compared.
#[test]
fn a_create2_whose_initcode_reverts_leaves_its_destination_warm() {
    // PUSH0 PUSH0 REVERT
    let init = [0x5f, 0x5f, 0xfd];
    let destination = TARGET.create2_from_code([0; 32], init);
    // PUSH3 init PUSH0 MSTORE; CREATE2 of memory 29..32, salt 0, no value; PUSH0 SSTORE
    let mut code = vec![0x62, 0x5f, 0x5f, 0xfd, 0x5f, 0x52];
    code.extend([0x5f, 0x60, 0x03, 0x60, 0x1d, 0x5f, 0xf5, 0x5f, 0x55]);
    // PUSH20 destination EXTCODESIZE PUSH1 1 SSTORE STOP
    push_address(&mut code, destination);
    code.extend([0x3b, 0x60, 0x01, 0x55, 0x00]);
    let (run, _) = checked(&code, &[], &plain_tx(1_000_000), &Setup::osaka());
    assert_eq!([slot(&run, 0), slot(&run, 1)], [U256::ZERO; 2]);
}

/// Each create runs code that creates a copy of itself, and stores what its own create
/// pushed, plus one: 1024 creates succeed, and the one at depth 1025 fails. All but 1/64 of
/// the gas at each level takes more gas than Osaka's cap allows (EIP-7825), so this runs at
/// Prague. evm2 recurses once per frame, past a test thread's stack.
#[test]
fn creates_past_depth_1024_fail() {
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(|| {
            // CODESIZE PUSH0 PUSH0 CODECOPY CODESIZE PUSH0 PUSH0 CREATE PUSH1 1 ADD PUSH0
            // SSTORE STOP
            let code = [
                0x38, 0x5f, 0x5f, 0x39, 0x38, 0x5f, 0x5f, 0xf0, 0x60, 0x01, 0x01, 0x5f, 0x55, 0x00,
            ];
            let setup = Setup {
                fork: Hardfork::Prague,
                ..Setup::osaka()
            };
            let (_, paid) = checked(&code, &[], &plain_tx(1 << 52), &setup);
            assert_eq!(paid.accounts.len(), 1024);
            let deepest = paid
                .accounts
                .values()
                .filter(|(_, _, _, storage)| storage.get(&U256::ZERO) == Some(&U256::from(1u8)))
                .count();
            assert_eq!(deepest, 1);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn a_create_in_a_static_call_fails() {
    let site = CallSite {
        op: 0xfa,
        to: CALLEE,
        value: 0,
        gas: CALL_GAS,
        ret_offset: 0,
        ret_size: 0,
    };
    // PUSH0 PUSH0 PUSH0 CREATE, and the same with a salt for CREATE2.
    for callee in [
        vec![0x5f, 0x5f, 0x5f, 0xf0],
        vec![0x5f, 0x5f, 0x5f, 0x5f, 0xf5],
    ] {
        let (run, _) = checked(
            &caller_code(std::slice::from_ref(&site)),
            &callee,
            &plain_tx(1_000_000),
            &Setup::osaka(),
        );
        let Halt::Return(memory) = run.halt else {
            panic!("{:?}", run.halt);
        };
        assert_eq!(memory[0x200..0x220], [0; 32], "{callee:x?}");
    }
}

#[test]
fn a_deposit_the_gas_cant_pay_for_fails() {
    let code = create_code(&[create(0xf0, returning(0, 0x6000))], false);
    let (run, _) = checked(&code, &[], &plain_tx(3_000_000), &Setup::osaka());
    assert_eq!(slot(&run, 0), U256::ZERO);
    let (run, _) = checked(&code, &[], &plain_tx(8_000_000), &Setup::osaka());
    assert_eq!(slot(&run, 0), word_of(TARGET.create(0)));
}

#[test]
fn deployed_code_at_the_limit_is_kept_and_past_it_or_from_0xef_is_refused() {
    for (init, deploys) in [
        (returning(0, 0x6000), true),
        (returning(0, 0x6001), false),
        (returning(0xef, 1), false),
        (returning(0xee, 1), true),
    ] {
        let code = create_code(&[create(0xf0, init.clone())], false);
        let (run, _) = checked(&code, &[], &plain_tx(10_000_000), &Setup::osaka());
        let expected = if deploys {
            word_of(TARGET.create(0))
        } else {
            U256::ZERO
        };
        assert_eq!(slot(&run, 0), expected, "{init:x?}");
    }
}

#[test]
fn initcode_past_the_limit_halts_the_creating_frame() {
    for (size, halt) in [(0xc000, Halt::Stop), (0xc001, Halt::InitCodeSizeLimit)] {
        for op in [0xf0, 0xf5] {
            let site = CreateSite {
                size,
                ..create(op, Vec::new())
            };
            let code = create_code(&[site], false);
            let (run, _) = checked(&code, &[], &plain_tx(10_000_000), &Setup::osaka());
            assert_eq!(run.halt, halt, "{op:#x}, {size:#x}");
        }
    }
}

#[test]
fn an_inner_create_is_undone_by_its_creators_revert() {
    let child = returning(0x60, 1);
    for reverts in [false, true] {
        let init = programs::nested(&child, reverts);
        let code = create_code(&[create(0xf0, init)], false);
        let (run, paid) = checked(&code, &[], &plain_tx(1_000_000), &Setup::osaka());
        let outer = TARGET.create(0);
        let inner = outer.create(1);
        assert_eq!(paid.accounts.contains_key(&inner), !reverts);
        assert_eq!(slot(&run, 0) == word_of(outer), !reverts);
        // A revert's data is the return data.
        assert_eq!(slot(&run, 0x40), U256::from(if reverts { 32 } else { 0 }));
    }
}

#[test]
fn create_transactions_deploy_collide_and_are_refused_past_the_initcode_limit() {
    let tx = |init: Vec<u8>| Tx {
        calldata: init,
        ..plain_tx(10_000_000)
    };
    let deployed = tx(returning(0x60, 1));
    check_tx(&deployed, To::Create, &Setup::osaka()).unwrap();
    let address = deployed.caller.create(1);
    let taken = Setup {
        accounts: vec![(address, U256::ZERO, 1, Vec::new())],
        ..Setup::osaka()
    };
    let (collided, _) = ours(&[], &[], &deployed, To::Create, &taken);
    let Ours::Ran(ran) = collided else {
        panic!("not run");
    };
    let (run, _) = *ran;
    assert_eq!(run.halt, Halt::CreateCollision);
    check_tx(&deployed, To::Create, &taken).unwrap();
    for (size, refused) in [(0xc000, false), (0xc001, true)] {
        let long = tx(vec![0; size]);
        let (ours, _) = ours(&[], &[], &long, To::Create, &Setup::osaka());
        assert_eq!(
            matches!(ours, Ours::Rejected(Rejected::InitCodeSizeLimit)),
            refused
        );
        check_tx(&long, To::Create, &Setup::osaka()).unwrap();
    }
}

/// Initcode `computed`, `branch` and `through` jump past the part of it analysed first (the
/// prefix up to `Code`'s `reach`), and `nowhere` to a byte there that isn't a `JUMPDEST`.
#[test]
fn initcode_jumping_past_its_first_analysis_matches_evm2() {
    let with_tail = |head: &[u8]| [head, &returning(0x60, 1)].concat();
    // PUSH1 3 PUSH1 4 ADD JUMP | INVALID | 7: JUMPDEST: analysed first up to the JUMP.
    let computed = with_tail(&[0x60, 3, 0x60, 4, 0x01, 0x56, 0xfe, 0x5b]);
    // PUSH1 1 PUSH1 4 PUSH1 5 ADD JUMPI | INVALID | 9: JUMPDEST
    let branch = with_tail(&[0x60, 1, 0x60, 4, 0x60, 5, 0x01, 0x57, 0xfe, 0x5b]);
    // PUSH1 14 POP PUSH1 8 PUSH1 1 ADD JUMP | 9: JUMPDEST PUSH2 17 JUMP | 14: JUMPDEST STOP |
    // INVALID | 17: JUMPDEST. The pushed 14 takes the first analysis to 16, over the push of
    // 17 that the computed jump reaches, which must not be fused into its jump.
    let through = with_tail(&[
        0x60, 14, 0x50, 0x60, 8, 0x60, 1, 0x01, 0x56, 0x5b, 0x61, 0, 17, 0x56, 0x5b, 0x00, 0xfe,
        0x5b,
    ]);
    // PUSH1 4 PUSH1 4 ADD JUMP | INVALID | JUMPDEST | 8: the tail's PUSH1.
    let nowhere = with_tail(&[0x60, 4, 0x60, 4, 0x01, 0x56, 0xfe, 0x5b]);
    for (init, deploys) in [
        (computed, true),
        (branch, true),
        (through, true),
        (nowhere, false),
    ] {
        let tx = |gas| Tx {
            calldata: init.clone(),
            ..plain_tx(gas)
        };
        for gas in (53_300..53_500).step_by(3).chain([1_000_000]) {
            check_tx(&tx(gas), To::Create, &Setup::osaka()).unwrap();
        }
        let (ours, _) = ours(&[], &[], &tx(1_000_000), To::Create, &Setup::osaka());
        let Ours::Ran(ran) = ours else {
            panic!("not run: {init:x?}");
        };
        let expected = if deploys {
            matches!(ran.0.halt, Halt::Return(_))
        } else {
            ran.0.halt == Halt::InvalidJump
        };
        assert!(expected, "{:?} from {init:x?}", ran.0.halt);
    }
}

// ---------- SELFDESTRUCT ----------

/// `PUSH20 beneficiary SELFDESTRUCT`.
fn self_destruct(beneficiary: Address) -> Vec<u8> {
    let mut code = vec![0x73];
    code.extend_from_slice(beneficiary.as_slice());
    code.push(0xff);
    code
}

#[test]
fn a_selfdestruct_deletes_the_account_before_cancun_and_moves_its_balance() {
    // PUSH1 1 PUSH1 0 SSTORE, then SELFDESTRUCT: the slot is gone only where the account
    // is. No PUSH0, which Berlin and London lack.
    let fresh = Address::repeat_byte(0x33);
    for fork in [
        Hardfork::Berlin,
        Hardfork::London,
        Hardfork::Shanghai,
        Hardfork::Cancun,
    ] {
        for (beneficiary, value) in [
            (CALLEE, 5u8),
            (EMPTY, 5),
            (fresh, 5),
            (fresh, 0),
            (TARGET, 5),
        ] {
            let mut code = vec![0x60, 0x01, 0x60, 0x00, 0x55];
            code.extend(self_destruct(beneficiary));
            let setup = Setup {
                fork,
                target_nonce: 1,
                ..Setup::osaka()
            };
            let tx = Tx {
                value: U256::from(value),
                ..plain_tx(1_000_000)
            };
            let (run, paid) = checked(&code, &[0x00], &tx, &setup);
            let deleted = fork < Hardfork::Cancun;
            let context = format!("{fork:?}, to {beneficiary}, {value} wei");
            assert_eq!(run.halt, Halt::Stop, "{context}");
            assert_eq!(slot(&run, 0).is_zero(), deleted, "{context}");
            assert_eq!(paid.nonces[0], u64::from(!deleted), "{context}");
            if beneficiary == fresh {
                assert_eq!(
                    paid.accounts.get(&fresh).map(|account| account.0),
                    (value != 0).then(|| U256::from(value)),
                    "{context}"
                );
            }
        }
    }
}

#[test]
fn from_cancun_a_selfdestruct_deletes_only_what_the_transaction_created() {
    let child = TARGET.create(0);
    for fork in [Hardfork::Shanghai, Hardfork::Cancun, Hardfork::Osaka] {
        // The initcode stores, then self-destructs to EMPTY, sending the wei it was given.
        let mut init = vec![0x60, 0x01, 0x5f, 0x55];
        init.extend(self_destruct(EMPTY));
        let site = CreateSite {
            value: 3,
            ..create(0xf0, init)
        };
        let code = create_code(&[site], false);
        let setup = Setup {
            fork,
            ..Setup::osaka()
        };
        let tx = Tx {
            value: U256::from(3u8),
            ..plain_tx(1_000_000)
        };
        let (_, paid) = checked(&code, &[], &tx, &setup);
        assert!(!paid.accounts.contains_key(&child), "{fork:?}");
    }
}

#[test]
fn an_account_destroyed_in_a_call_its_caller_reverts_stays() {
    // An account that self-destructs to EMPTY when called, with a nonce and wei.
    let doomed = Address::repeat_byte(0x66);
    for (fork, calls, reverts) in [
        (Hardfork::Berlin, 1, false),
        (Hardfork::Berlin, 2, false),
        (Hardfork::Berlin, 1, true),
        (Hardfork::Shanghai, 1, false),
        (Hardfork::Shanghai, 1, true),
        (Hardfork::Cancun, 1, false),
    ] {
        // PUSH1 0 x5, PUSH20 doomed, GAS CALL POP, `calls` times, then STOP or REVERT.
        let mut code = Vec::new();
        for _ in 0..calls {
            code.extend([0x60, 0x00].repeat(5));
            code.push(0x73);
            code.extend_from_slice(doomed.as_slice());
            code.extend([0x5a, 0xf1, 0x50]);
        }
        code.extend(if reverts {
            vec![0x60, 0x00, 0x80, 0xfd]
        } else {
            vec![0x00]
        });
        let setup = Setup {
            fork,
            accounts: vec![(doomed, U256::from(7u8), 1, self_destruct(EMPTY))],
            ..Setup::osaka()
        };
        let (_, paid) = checked(&code, &[], &plain_tx(1_000_000), &setup);
        let deleted = fork < Hardfork::Cancun && !reverts;
        let context = format!("{fork:?}, {calls} calls, reverts {reverts}");
        assert_eq!(!paid.accounts.contains_key(&doomed), deleted, "{context}");
    }
}

#[test]
fn a_selfdestruct_in_a_static_call_or_short_of_gas_fails() {
    for (op, gas) in [(0xfa, CALL_GAS), (0xf1, 5_100), (0xf1, 7_700)] {
        let site = CallSite {
            op,
            to: CALLEE,
            value: 0,
            gas,
            ret_offset: 0,
            ret_size: 0,
        };
        // A cold beneficiary costs 2,600 more than the 5,000.
        let (run, _) = checked(
            &caller_code(std::slice::from_ref(&site)),
            &self_destruct(Address::repeat_byte(0x77)),
            &plain_tx(1_000_000),
            &Setup::osaka(),
        );
        assert!(matches!(run.halt, Halt::Return(_)), "{op:#x}, {gas}");
    }
}

/// Each instruction stream ends in padding `STOP`s, which `run` reads unchecked: running off
/// the end after a push, after a fused `JUMPI` that doesn't jump (a loop's last pass included)
/// and after a `JUMPDEST`, and jumps to the end of the code and past it, all as evm2, from too
/// little gas to plenty.
#[test]
fn running_off_the_end_and_jumping_past_it_match_evm2() {
    let programs: [&[u8]; 6] = [
        // PUSH1 1
        &[0x60, 0x01],
        // JUMPDEST CALLDATASIZE PUSH1 0 JUMPI: no calldata, so it falls off the end.
        &[0x5b, 0x36, 0x60, 0x00, 0x57],
        // PUSH1 3, then JUMPDEST PUSH1 1 SWAP1 SUB DUP1 PUSH1 2 JUMPI: three passes, then off
        // the end.
        &[
            0x60, 0x03, 0x5b, 0x60, 0x01, 0x90, 0x03, 0x80, 0x60, 0x02, 0x57,
        ],
        // PUSH1 0 PUSH1 5 JUMPI JUMPDEST
        &[0x60, 0x00, 0x60, 0x05, 0x57, 0x5b],
        // PUSH1 3 JUMP: to the end of the code.
        &[0x60, 0x03, 0x56],
        // PUSH1 255 JUMP: past it.
        &[0x60, 0xff, 0x56],
    ];
    for code in programs {
        for gas in (21_000..21_060).chain([1_000_000]) {
            check(code, &[], &plain_tx(gas)).unwrap();
        }
    }
}

// ---------- EIP-7702 delegations ----------

/// An EIP-7702 delegation to `to`.
fn delegation(to: Address) -> Vec<u8> {
    let mut code = vec![0xef, 0x01, 0x00];
    code.extend_from_slice(to.as_slice());
    code
}

/// Each call kind to an account delegating to `delegate`, twice so the second finds both
/// warm, with the target holding `code` at the delegate.
fn delegated_calls(delegate: Address, code: &[u8], fork: Hardfork) -> (Vec<u8>, Setup) {
    let authority = Address::repeat_byte(0xa7);
    let sites: Vec<CallSite> = [0xf1u8, 0xf2, 0xf4, 0xfa]
        .into_iter()
        .flat_map(|op| {
            let site = CallSite {
                op,
                to: authority,
                value: 0,
                gas: CALL_GAS,
                ret_offset: 0,
                ret_size: 0x20,
            };
            [site.clone(), site]
        })
        .collect();
    let mut accounts = vec![(authority, U256::from(3u8), 0, delegation(delegate))];
    if !code.is_empty() {
        accounts.push((delegate, U256::ZERO, 1, code.to_vec()));
    }
    let setup = Setup {
        fork,
        accounts,
        ..Setup::osaka()
    };
    (caller_code(&sites), setup)
}

/// CALLER PUSH0 SSTORE ADDRESS PUSH0 MSTORE PUSH1 32 PUSH0 RETURN: what ran where.
const WHO_RAN: [u8; 10] = [0x33, 0x5f, 0x55, 0x30, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];

#[test]
fn a_call_to_a_delegating_account_runs_its_delegates_code_in_its_own_account() {
    let delegate = Address::repeat_byte(0xd1);
    for fork in [Hardfork::Osaka, Hardfork::Cancun] {
        let (code, setup) = delegated_calls(delegate, &WHO_RAN, fork);
        let (run, paid) = checked(&code, &[], &plain_tx(1_000_000), &setup);
        // Before Prague the delegation is code like any other: each call halts on its 0xef.
        if fork < Hardfork::Prague {
            continue;
        }
        let Halt::Return(output) = &run.halt else {
            panic!("{fork:?}: {:?}", run.halt);
        };
        // The last call is a STATICCALL, whose SSTORE fails; the one before, from the
        // authority's own account, returned the authority's address.
        let authority = Address::repeat_byte(0xa7);
        let stored = &paid
            .accounts
            .get(&authority)
            .expect("the authority's storage")
            .3;
        assert_eq!(
            stored.get(&U256::ZERO),
            Some(&U256::from_be_slice(TARGET.as_slice()))
        );
        assert!(
            paid.accounts
                .get(&delegate)
                .is_none_or(|account| account.3.is_empty()),
            "{fork:?}: the delegate's storage is untouched"
        );
        assert_ne!(output, &Vec::<u8>::new());
    }
}

#[test]
fn a_delegation_to_a_precompile_a_delegation_or_nothing_runs_no_code() {
    let chained = Address::repeat_byte(0xc4);
    for (delegate, code) in [
        // The identity precompile: its code, none, runs, not the precompile.
        (Address::with_last_byte(4), Vec::new()),
        // Followed one step only: the delegate's own delegation runs, and 0xef halts.
        (chained, delegation(Address::repeat_byte(0xd1))),
        (Address::repeat_byte(0xe5), Vec::new()),
    ] {
        let (code, setup) = delegated_calls(delegate, &code, Hardfork::Osaka);
        checked(&code, &[], &plain_tx(1_000_000), &setup);
    }
}

#[test]
fn a_call_pays_for_reading_its_delegate_as_evm2_does() {
    // Gas from too little for the first call's access to plenty: each step a run halts or
    // gets further, and every one must match evm2's.
    let (code, setup) = delegated_calls(Address::repeat_byte(0xd1), &WHO_RAN, Hardfork::Osaka);
    for gas in (21_000..40_000).step_by(37) {
        check_in(&code, &[], &plain_tx(gas), &setup).unwrap();
    }
}

#[test]
fn a_transaction_to_a_delegating_account_runs_its_delegates_code_with_the_delegate_warm() {
    // Mainnet block 26559640 sent transactions to delegating accounts, which the interpreter
    // ran as code and halted on 0xef. The delegate's code reads the delegate's balance, which
    // costs 100 gas only if the transaction warmed it, then records what ran where.
    let (delegate, authority) = (Address::repeat_byte(0xd1), Address::repeat_byte(0xa7));
    let mut code = vec![0x73];
    code.extend_from_slice(delegate.as_slice());
    code.extend([0x31, 0x50]);
    code.extend(WHO_RAN);
    for fork in [Hardfork::Osaka, Hardfork::Cancun] {
        let (_, setup) = delegated_calls(delegate, &code, fork);
        for gas in (21_000..24_000).step_by(29).chain([1_000_000]) {
            check_tx(&plain_tx(gas), To::Call(authority), &setup).unwrap();
        }
        let (Ours::Ran(ran), _) = ours(&[], &[], &plain_tx(1_000_000), To::Call(authority), &setup)
        else {
            panic!("{fork:?}: not run");
        };
        let (run, paid) = *ran;
        // Before Prague the delegation is code like any other, and its 0xef halts.
        if fork < Hardfork::Prague {
            assert_eq!(run.halt, Halt::InvalidOpcode(0xef), "{fork:?}");
            continue;
        }
        assert_eq!(
            run.halt,
            Halt::Return(word_of(authority).to_be_bytes_vec()),
            "{fork:?}"
        );
        let stored = &paid
            .accounts
            .get(&authority)
            .expect("the authority's storage")
            .3;
        assert_eq!(
            stored.get(&U256::ZERO),
            Some(&word_of(plain_tx(0).caller)),
            "{fork:?}"
        );
    }
}

// ---------- typed transactions: access lists, blobs and authorizations ----------

/// Where the typed transactions' probes run.
const PROBE: Address = Address::repeat_byte(0xb0);

/// PUSH20 `address`.
fn push_address(code: &mut Vec<u8>, address: Address) {
    code.push(0x73);
    code.extend_from_slice(address.as_slice());
}

/// The accounts an access list may name: ones with code, balance or nothing, a precompile,
/// the caller and the coinbase.
fn listed_address() -> impl Strategy<Value = Address> {
    prop::sample::select(vec![
        PROBE,
        TARGET,
        EMPTY,
        Address::repeat_byte(0xa1),
        Address::repeat_byte(0xa3),
        Address::with_last_byte(4),
        Address::with_last_byte(0x55),
        Address::ZERO,
    ])
}

/// Reads the balance of each account [`listed_address`] picks from and the probe's slots 0
/// to 3, so that the gas shows which of them the access list warmed.
fn access_probe() -> Vec<u8> {
    let mut code = Vec::new();
    for address in [
        PROBE,
        TARGET,
        EMPTY,
        Address::repeat_byte(0xa1),
        Address::repeat_byte(0xa3),
        Address::with_last_byte(4),
        Address::with_last_byte(0x55),
        Address::ZERO,
    ] {
        push_address(&mut code, address);
        code.extend([0x31, 0x50]);
    }
    for key in 0..4u8 {
        code.extend([0x60, key, 0x54, 0x50]);
    }
    code
}

fn typed_setup(fork: Hardfork, probe: Vec<u8>, lists: TxLists) -> Setup {
    Setup {
        fork,
        accounts: vec![
            (PROBE, U256::ZERO, 1, probe),
            (Address::repeat_byte(0xa1), U256::from(5u8), 0, Vec::new()),
        ],
        lists,
        ..Setup::osaka()
    }
}

/// A price above the base fee, so that the coinbase earns a tip.
fn priced_tx(gas: u64) -> Tx {
    Tx {
        gas_price: 7,
        basefee: 3,
        ..plain_tx(gas)
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// An access list's accounts and slots, repeats and all, against what the probe reads.
    #[test]
    fn access_lists_match_evm2(
        list in prop::collection::vec(
            (listed_address(), prop::collection::vec(0u8..6, 0..3)),
            0..5,
        ),
        gas in prop_oneof![21_000u64..45_000, Just(1_000_000)],
    ) {
        let access_list = list
            .into_iter()
            .map(|(address, slots)| (address, slots.into_iter().map(U256::from).collect()))
            .collect();
        let lists = TxLists { access_list, ..TxLists::default() };
        let setup = typed_setup(Hardfork::Osaka, access_probe(), lists);
        check_tx(&priced_tx(gas), To::Call(PROBE), &setup)?;
    }
}

/// A blob hash of version `version`.
fn blob(version: u8, fill: u8) -> B256 {
    let mut hash = B256::repeat_byte(fill);
    hash[0] = version;
    hash
}

#[test]
fn blob_transactions_match_evm2() {
    // Stores what BLOBHASH reads at indexes 0 to 9.
    let mut probe = Vec::new();
    for index in 0..10u8 {
        probe.extend([0x60, index, 0x49, 0x60, index, 0x55]);
    }
    let blobs =
        |count: u8, version: u8| (0..count).map(|k| blob(version, k + 1)).collect::<Vec<_>>();
    let cases = [
        (Hardfork::Cancun, blobs(1, 1), U256::from(1u8)),
        (Hardfork::Osaka, blobs(3, 1), U256::from(9u8)),
        (Hardfork::Osaka, blobs(6, 1), U256::from(1u8)),
        (Hardfork::Osaka, blobs(7, 1), U256::from(1u8)),
        (Hardfork::Prague, blobs(9, 1), U256::from(1u8)),
        (Hardfork::Prague, blobs(10, 1), U256::from(1u8)),
        // Below the block's blob base fee of 1.
        (Hardfork::Osaka, blobs(2, 1), U256::ZERO),
        (
            Hardfork::Osaka,
            vec![blob(1, 1), blob(2, 2)],
            U256::from(1u8),
        ),
        (Hardfork::Shanghai, blobs(1, 1), U256::from(1u8)),
        // More than the caller holds at the cap, though not at the base fee.
        (Hardfork::Osaka, blobs(1, 1), U256::from(u128::MAX)),
    ];
    for (fork, blob_hashes, max_fee_per_blob_gas) in cases {
        let lists = TxLists {
            blob_hashes,
            max_fee_per_blob_gas,
            ..TxLists::default()
        };
        let setup = typed_setup(fork, probe.clone(), lists);
        for gas in [21_000, 21_000 + 22_100 * 3, 1_000_000] {
            check_tx(&priced_tx(gas), To::Call(PROBE), &setup).unwrap();
        }
    }
    // A caller who can pay for a blob at the block's blob base fee of 1 but, one wei short or
    // not, at its cap of 10: evm2 checks the balance against the cap.
    let gas = 100_000;
    let lists = TxLists {
        blob_hashes: vec![blob(1, 1)],
        max_fee_per_blob_gas: U256::from(10u8),
        ..TxLists::default()
    };
    let at_cap = U256::from(gas * 7 + (1 << 17) * 10);
    for balance in [at_cap - U256::from(1u8), at_cap] {
        let mut setup = typed_setup(Hardfork::Osaka, probe.clone(), lists.clone());
        setup
            .accounts
            .push((plain_tx(gas).caller, balance, 1, Vec::new()));
        check_tx(&priced_tx(gas), To::Call(PROBE), &setup).unwrap();
    }
}

#[test]
fn a_create_carrying_blobs_or_authorizations_is_rejected() {
    // No transaction type has both, so evm2 can't be asked.
    let authorization = Authorization {
        chain_id: U256::ZERO,
        address: Address::repeat_byte(0xd1),
        nonce: 0,
        authority: Some(Address::repeat_byte(0xa3)),
    };
    for lists in [
        TxLists {
            blob_hashes: vec![blob(1, 1)],
            max_fee_per_blob_gas: U256::from(1u8),
            ..TxLists::default()
        },
        TxLists {
            authorizations: vec![authorization],
            ..TxLists::default()
        },
    ] {
        let setup = typed_setup(Hardfork::Osaka, Vec::new(), lists);
        let (outcome, _) = ours(&[], &[], &priced_tx(1_000_000), To::Create, &setup);
        let Ours::Rejected(why) = outcome else {
            panic!("not rejected");
        };
        assert_eq!(why, Rejected::CreateWithBlobsOrAuthorizations);
    }
}

/// Authorities with each kind of account: an account with a balance, an empty one, none, a
/// contract, one already delegating, the caller, and a signature that recovers no one.
fn authority() -> impl Strategy<Value = Option<Address>> {
    prop::sample::select(vec![
        Some(Address::repeat_byte(0xa1)),
        Some(EMPTY),
        Some(Address::repeat_byte(0xa3)),
        Some(Address::repeat_byte(0xc0)),
        Some(Address::repeat_byte(0xa2)),
        Some(Address::with_last_byte(0x55)),
        None,
    ])
}

/// Reads the balance of each account [`authority`] picks from.
fn authority_probe() -> Vec<u8> {
    let mut code = Vec::new();
    for address in [
        Address::repeat_byte(0xa1),
        EMPTY,
        Address::repeat_byte(0xa3),
        Address::repeat_byte(0xc0),
        Address::repeat_byte(0xa2),
        Address::with_last_byte(0x55),
    ] {
        push_address(&mut code, address);
        code.extend([0x31, 0x50]);
    }
    code
}

fn authorization() -> impl Strategy<Value = Authorization> {
    (
        prop::sample::select(vec![U256::ZERO, U256::from(1u8), U256::from(5u8)]),
        prop::sample::select(vec![
            Address::repeat_byte(0xd1),
            Address::ZERO,
            Address::with_last_byte(4),
            Address::repeat_byte(0xa2),
        ]),
        prop::sample::select(vec![0u64, 1, 2, u64::MAX]),
        authority(),
    )
        .prop_map(|(chain_id, address, nonce, authority)| Authorization {
            chain_id,
            address,
            nonce,
            authority,
        })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// Authorizations, then a call to one of the authorities, which runs whatever it delegates
    /// to by then, or to a probe: the gas, which shows the authorities warmed, the refund for
    /// those that existed, the codes and nonces.
    #[test]
    fn authorizations_match_evm2(
        authorizations in prop::collection::vec(authorization(), 1..4),
        to in authority(),
        fork in prop::sample::select(vec![Hardfork::Cancun, Hardfork::Prague, Hardfork::Osaka]),
        reverts in any::<bool>(),
        gas in prop_oneof![21_000u64..120_000, Just(1_000_000)],
    ) {
        let lists = TxLists { authorizations, ..TxLists::default() };
        let mut setup = typed_setup(fork, Vec::new(), lists);
        // The delegate reads each authority's balance, whose gas shows which the authorizations
        // warmed, records what ran where, and some of the time reverts that.
        let mut code = authority_probe();
        code.extend_from_slice(&WHO_RAN[..WHO_RAN.len() - 1]);
        code.push(if reverts { 0xfd } else { 0xf3 });
        setup.accounts[0].3 = authority_probe();
        setup.accounts.extend([
            (Address::repeat_byte(0xd1), U256::ZERO, 1, code),
            (Address::repeat_byte(0xc0), U256::ZERO, 1, vec![0x00]),
            (Address::repeat_byte(0xa2), U256::from(2u8), 1, delegation(Address::repeat_byte(0xd1))),
        ]);
        // Or the probe, which reads them too.
        let to = to.unwrap_or(PROBE);
        check_tx(&priced_tx(gas), To::Call(to), &setup)?;
    }
}

/// Code as hex, for the programs taken from bug reports.
fn hex_code(code: &str) -> Vec<u8> {
    alloy_primitives::hex::decode(code).unwrap()
}

#[test]
fn restoring_one_of_two_cleared_slots_takes_back_one_refund() {
    // argotorg/hevm#1166: two slots holding 1 before the transaction, cleared, earn two equal
    // refunds of 4800, and restoring one takes back one of them, not both. With the restore
    // refund of 2800 that makes 7600, capped at a fifth of the gas used; hevm's lone 2800
    // stays under the cap.
    let code = hex_code(concat!(
        "5f5f55",   // SSTORE(0, 0)
        "5f600155", // SSTORE(1, 0)
        "60015f55", // SSTORE(0, 1)
        "00",
    ));
    let setup = Setup {
        target_storage: vec![
            (U256::ZERO, U256::from(1u8)),
            (U256::from(1u8), U256::from(1u8)),
        ],
        ..Setup::osaka()
    };
    let (run, paid) = checked(&code, &[], &plain_tx(1_000_000), &setup);
    assert_eq!(slot(&run, 0), U256::from(1u8));
    assert_eq!(slot(&run, 1), U256::ZERO);
    assert_eq!(paid.gas.1, 6_222);
}

#[test]
fn osakas_precompiles_are_warm_from_the_start() {
    // argotorg/hevm#1168: EIP-2929 warms every active precompile, Osaka's 0x0a to 0x11 and
    // 0x100 too, so BALANCE costs 100 at each.
    // 0x12 is no precompile, so it starts cold.
    let (_, cold) = checked(
        &hex_code("6012315000"),
        &[],
        &plain_tx(1_000_000),
        &Setup::osaka(),
    );
    for address in ["6009", "600a", "6011", "610100"] {
        let code = hex_code(&format!("{address}315000"));
        let (_, paid) = checked(&code, &[], &plain_tx(1_000_000), &Setup::osaka());
        assert_eq!(cold.gas.0 - paid.gas.0, 2_500, "{address}");
    }
}

#[test]
fn ecrecover_refuses_a_v_of_29_or_30() {
    // argotorg/hevm#1167: libsecp256k1's recovery ids 2 and 3 recover from r = 2, but
    // ECRECOVER takes only 27 and 28. The program returns the output word and the
    // RETURNDATASIZE.
    for v in ["1d", "1e"] {
        let code = hex_code(&format!(
            "600160005260{v}60205260026040526001606052602060806080600060015afa503d60805160005260205260406000f3"
        ));
        let (run, _) = checked(&code, &[], &plain_tx(1_000_000), &Setup::osaka());
        assert_eq!(run.halt, Halt::Return(vec![0; 64]), "v = 0x{v}");
    }
}

#[test]
fn a_push_cut_off_by_the_end_of_the_code_stops() {
    // argotorg/hevm#1280: the missing immediate bytes read as zeros, and the run stops at
    // the end of the code.
    for code in ["60", "7f01", "61ff", "5f7f0102"] {
        let (run, _) = checked(&hex_code(code), &[], &plain_tx(1_000_000), &Setup::osaka());
        assert_eq!(run.halt, Halt::Stop, "{code}");
    }
}

/// What changed between forks, on each of them: each program runs as evm2 and the engine
/// run it, where the generated programs reach most of it too rarely to test it.
#[test]
fn what_each_fork_changed_matches_evm2_and_the_engine() {
    let fresh = Address::repeat_byte(0x33);
    let push20 = |address: Address| [&[0x73][..], address.as_slice()].concat();
    // PUSH1 0 four times, PUSH1 value, PUSH20 to, PUSH gas, CALL, then the result to slot 0.
    let call = |to: Address, value: u8, gas: &[u8]| {
        let mut code = [0x60, 0x00].repeat(4);
        code.extend([0x60, value]);
        code.extend(push20(to));
        code.extend(gas);
        code.extend([0xf1, 0x60, 0x00, 0x55, 0x00]);
        code
    };
    // `op` (CREATE or CREATE2, salt 0) from `init`, of at most 32 bytes, then the address to
    // slot 0, with Frontier's instructions only.
    let create = |op: u8, init: &[u8]| {
        let len = u8::try_from(init.len()).unwrap();
        let mut code = vec![0x5f + len];
        code.extend(init);
        code.extend([0x60, 0x00, 0x52]);
        if op == 0xf5 {
            code.extend([0x60, 0x00]);
        }
        code.extend([
            0x60,
            len,
            0x60,
            32 - len,
            0x60,
            0x00,
            op,
            0x60,
            0x00,
            0x55,
            0x00,
        ]);
        code
    };
    /// Code, the wei sent and the target's storage before.
    type Program = (Vec<u8>, u8, Vec<(U256, U256)>);
    let mut programs: Vec<Program> = vec![
        // EXP of a two-byte exponent.
        (
            vec![0x61, 0x01, 0x00, 0x60, 0x02, 0x0a, 0x60, 0x00, 0x55, 0x00],
            0,
            vec![],
        ),
        // SLOAD, BALANCE and EXTCODESIZE.
        (
            [
                &[0x60, 0x00, 0x54, 0x50][..],
                &push20(CALLEE),
                &[0x31, 0x50],
                &push20(CALLEE),
                &[0x3b, 0x00],
            ]
            .concat(),
            0,
            vec![],
        ),
        // Calls to an account that doesn't exist, with wei and without.
        (call(fresh, 1, &[0x61, 0xff, 0xff]), 5, vec![]),
        (call(fresh, 0, &[0x61, 0xff, 0xff]), 0, vec![]),
        // A call asking for more gas than is left: all of it or out of gas before EIP-150.
        (
            call(CALLEE, 0, &[[0x7f].as_slice(), &[0xff; 32]].concat()),
            0,
            vec![],
        ),
        // SSTORE: set, reset, clear, and clear a slot that held a value.
        (
            vec![
                0x60, 0x01, 0x60, 0x00, 0x55, 0x60, 0x02, 0x60, 0x00, 0x55, 0x60, 0x00, 0x60, 0x00,
                0x55, 0x60, 0x00, 0x60, 0x01, 0x55, 0x00,
            ],
            0,
            vec![(U256::from(1u8), U256::from(5u8))],
        ),
        // SELFDESTRUCT to an account that doesn't exist, with wei and without.
        (self_destruct(fresh), 5, vec![]),
        (self_destruct(fresh), 0, vec![]),
        // CREATE and CREATE2 of a one-byte contract.
        (create(0xf0, &[0x60, 0x01, 0x60, 0x00, 0xf3]), 0, vec![]),
        (create(0xf5, &[0x60, 0x01, 0x60, 0x00, 0xf3]), 0, vec![]),
    ];
    // Each instruction Homestead to Istanbul added, with operands (CREATE2 is above).
    for op in [
        0x1b, 0x1c, 0x1d, 0x3d, 0x3e, 0x3f, 0x46, 0x47, 0xf4, 0xfa, 0xfd,
    ] {
        let mut code = [0x60, 0x00].repeat(7);
        code.extend([op, 0x00]);
        programs.push((code, 0, vec![]));
    }
    // A create whose 256-byte deposit costs more than the gas left: before Homestead the
    // contract stays, with no code.
    let deposit = create(0xf0, &[0x61, 0x01, 0x00, 0x60, 0x00, 0xf3]);
    for fork in Hardfork::ALL {
        let setup = Setup {
            fork,
            ..Setup::osaka()
        };
        if let Err(why) = check_in(&deposit, &[], &plain_tx(100_000), &setup) {
            panic!("{fork:?}, a deposit out of gas: {why}");
        }
        // A create transaction, whose intrinsic gas is 32000 more from Homestead.
        let tx = Tx {
            calldata: vec![0x60, 0x01, 0x60, 0x00, 0xf3],
            ..plain_tx(100_000)
        };
        if let Err(why) = check_tx(&tx, To::Create, &setup) {
            panic!("{fork:?}, a create transaction: {why}");
        }
        for (code, value, target_storage) in &programs {
            let setup = Setup {
                fork,
                target_storage: target_storage.clone(),
                ..Setup::osaka()
            };
            let tx = Tx {
                value: U256::from(*value),
                ..plain_tx(1_000_000)
            };
            if let Err(why) = check_in(code, &[], &tx, &setup) {
                panic!(
                    "{fork:?}, code {}: {why}",
                    alloy_primitives::hex::encode(code)
                );
            }
        }
    }
}
