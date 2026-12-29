//! Concrete execution must agree with evm2: same halt, same return or revert data.
//! Programs are generated as items assembled into bytecode, so memory offsets stay small
//! and jumps usually land on a `JUMPDEST`; each ends by storing the top of the stack and
//! returning all of memory.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_consensus::TxLegacy;
use alloy_consensus::transaction::Recovered;
use alloy_primitives::{Address, B256, Bytes, TxKind, U256, address};
use evm2::{
    AccountInfo, BaseEvmTypes, Evm, ExecutionConfig, Inspector, Precompiles, SpecId, Version,
    bytecode::Bytecode,
    env::BlockEnvExt,
    ethereum::TxEnvelope,
    evm::{CacheDB, DatabaseRef, DbRef, StateChangeSink, StorageChange},
    interpreter::{InstrStop, Interpreter, Word as Evm2Word},
};
use ouroboros_branch::Budget;
use ouroboros_evm::ReturnData;
use ouroboros_evm::{
    Account, Byte, Calldata, Config, Env, Halt, Hardfork, InitialStorage, Input, Log, MemSize,
    Outcome, Program, Storage, StuckReason, Word, explore,
};
use ouroboros_expr::{ArrayValue, Evaluator, ExprId, ExprPool, Model, Value as ExprValue, Width};
use proptest::prelude::*;

#[derive(Clone, Debug)]
enum Item {
    /// An instruction that takes its operands from the stack.
    Op(u8),
    Push(U256),
    /// A memory instruction with small arguments pushed just before it, the first on top.
    Mem(u8, Vec<u16>),
    /// `PUSH2 target JUMP` to the n-th `JUMPDEST`, wrapping around.
    Jump(usize),
    JumpI(usize),
    /// `PUSH2 pc JUMP` to any byte offset.
    RawJump(u16),
    /// Bytes as they are, with no `JUMPDEST` among their instructions.
    Raw(Vec<u8>),
    Dest,
}

/// Arithmetic, comparison and bit operations, and stack and memory operations whose
/// operands come from the stack as they are.
const STACK_OPS: &[u8] = &[
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x10, 0x11, 0x12, 0x13, 0x14,
    0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x50, 0x58, 0x59, 0x5f, 0x80, 0x81,
    0x82, 0x83, 0x8f, 0x90, 0x91, 0x92, 0x9f, 0x51, 0x52, 0x53, 0x30, 0x32, 0x33, 0x34, 0x35, 0x36,
    0x38, 0x3a, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0x49, 0x4a, 0x3b, 0x3d, 0x3f, 0x31, 0x47,
];

/// Halts on their own: `STOP`, `SELFDESTRUCT`, `INVALID` and bytes that are no
/// instruction.
const ENDING_OPS: &[u8] = &[0x00, 0xff, 0xfe, 0x0c, 0x21, 0x4b, 0xef];

fn word() -> impl Strategy<Value = U256> {
    let min = U256::from(1u8) << 255;
    prop_oneof![
        prop::sample::select(vec![
            U256::ZERO,
            U256::from(1u8),
            U256::from(2u8),
            U256::from(31u8),
            U256::from(32u8),
            U256::from(255u8),
            U256::from(256u16),
            U256::MAX,
            min,
            min - U256::from(1u8),
        ]),
        (0u16..300).prop_map(U256::from),
        // Small negative numbers, near where unsigned values wrap.
        (0u16..300).prop_map(|k| U256::MAX - U256::from(k)),
        // Around 2^128 and 2^64, where products wrap.
        (0u8..3, prop::sample::select(vec![64usize, 128]))
            .prop_map(|(k, shift)| (U256::from(1u8) << shift) + U256::from(k) - U256::from(1u8)),
        any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ]
}

/// The target, the callee, an empty account, or an address with no account.
fn account() -> impl Strategy<Value = Address> {
    prop::sample::select(vec![TARGET, CALLEE, EMPTY, Address::repeat_byte(0x33)])
}

fn item() -> impl Strategy<Value = Item> {
    let offset = 0u16..2048;
    let size = prop_oneof![Just(0u16), 0u16..256];
    prop_oneof![
        8 => prop::sample::select(STACK_OPS).prop_map(Item::Op),
        6 => word().prop_map(Item::Push),
        1 => prop::sample::select(ENDING_OPS).prop_map(Item::Op),
        1 => offset.clone().prop_map(|o| Item::Mem(0x51, vec![o])),
        1 => offset.clone().prop_map(|o| Item::Mem(0x52, vec![o])),
        1 => offset.clone().prop_map(|o| Item::Mem(0x53, vec![o])),
        1 => (offset.clone(), offset.clone(), size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x5e, vec![dst, src, len])),
        1 => (offset.clone(), size.clone()).prop_map(|(o, len)| Item::Mem(0xf3, vec![o, len])),
        1 => (offset.clone(), size.clone()).prop_map(|(o, len)| Item::Mem(0xfd, vec![o, len])),
        1 => (offset.clone(), 0u16..300, size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x37, vec![dst, src, len])),
        1 => (offset.clone(), 0u16..300, size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x39, vec![dst, src, len])),
        1 => (offset.clone(), size.clone()).prop_map(|(o, len)| Item::Mem(0x20, vec![o, len])),
        1 => (offset.clone(), 0u16..64, size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x3e, vec![dst, src, len])),
        1 => (account(), prop::sample::select(&[0x3bu8, 0x3f, 0x31][..])).prop_map(|(account, op)| {
            let mut code = vec![0x73];
            code.extend_from_slice(account.as_slice());
            code.push(op);
            Item::Raw(code)
        }),
        1 => (account(), offset.clone(), 0u16..300, size.clone()).prop_map(|(account, dst, src, len)| {
            let mut code: Vec<u8> = [len, src, dst].into_iter().flat_map(push2).collect();
            code.push(0x73);
            code.extend_from_slice(account.as_slice());
            code.push(0x3c);
            Item::Raw(code)
        }),
        1 => (offset, size, prop::collection::vec(any::<u16>(), 0..=4)).prop_map(|(o, len, topics)| {
            let op = 0xa0 + u8::try_from(topics.len()).unwrap();
            let mut args = vec![o, len];
            args.extend(topics);
            Item::Mem(op, args)
        }),
        1 => any::<usize>().prop_map(Item::Jump),
        1 => any::<usize>().prop_map(Item::JumpI),
        1 => (0u16..200).prop_map(Item::RawJump),
        2 => Just(Item::Dest),
    ]
}

fn push_bytes(value: U256) -> Vec<u8> {
    let len = value.byte_len();
    let mut out = vec![0x5f + u8::try_from(len).unwrap()];
    out.extend_from_slice(&value.to_be_bytes::<32>()[32 - len..]);
    out
}

fn push2(value: u16) -> [u8; 3] {
    let [hi, lo] = value.to_be_bytes();
    [0x61, hi, lo]
}

/// `prelude` pushed first, so operations have operands to work on.
fn assemble(prelude: &[U256], items: &[Item]) -> Vec<u8> {
    let len = |item: &Item| match item {
        Item::Op(_) | Item::Dest => 1,
        Item::Push(value) => push_bytes(*value).len(),
        Item::Mem(_, args) => 3 * args.len() + 1,
        Item::Jump(_) | Item::JumpI(_) | Item::RawJump(_) => 4,
        Item::Raw(bytes) => bytes.len(),
    };
    let mut code: Vec<u8> = prelude
        .iter()
        .flat_map(|&value| push_bytes(value))
        .collect();
    let mut dests = Vec::new();
    let mut pc = code.len();
    for item in items {
        if matches!(item, Item::Dest) {
            dests.push(u16::try_from(pc).unwrap());
        }
        pc += len(item);
    }
    let target = |n: usize| {
        if dests.is_empty() {
            u16::MAX
        } else {
            dests[n % dests.len()]
        }
    };
    for item in items {
        match item {
            Item::Op(op) => code.push(*op),
            Item::Push(value) => code.extend(push_bytes(*value)),
            Item::Mem(op, args) => {
                for &arg in args.iter().rev() {
                    code.extend(push2(arg));
                }
                code.push(*op);
            }
            Item::Jump(n) => {
                code.extend(push2(target(*n)));
                code.push(0x56);
            }
            Item::JumpI(n) => {
                code.extend(push2(target(*n)));
                code.push(0x57);
            }
            Item::RawJump(pc) => {
                code.extend(push2(*pc));
                code.push(0x56);
            }
            Item::Dest => code.push(0x5b),
            Item::Raw(bytes) => code.extend_from_slice(bytes),
        }
    }
    // PUSH0 MSTORE MSIZE PUSH0 RETURN
    code.extend_from_slice(&[0x5f, 0x52, 0x59, 0x5f, 0xf3]);
    code
}

fn concrete(bytes: &[u8]) -> Vec<Byte> {
    bytes.iter().copied().map(Byte::Concrete).collect()
}

const TARGET: Address = address!("0x1000000000000000000000000000000000000001");

/// The account the target calls in [`calls_match_evm2`].
const CALLEE: Address = address!("0x2000000000000000000000000000000000000002");

/// An account that exists but is empty: no code, nonce zero and balance zero.
const EMPTY: Address = address!("0x4000000000000000000000000000000000000004");

/// Osaka caps a transaction's gas at 2^24.
const TX_GAS: u64 = 16_000_000;

/// A transaction and block evm2 accepts: the caller has no code and can pay, the gas
/// price covers the basefee, and the block's gas limit covers the transaction's.
#[derive(Clone, Debug)]
struct Tx {
    caller: Address,
    value: U256,
    calldata: Vec<u8>,
    gas_price: u64,
    coinbase: Address,
    timestamp: U256,
    number: U256,
    prevrandao: B256,
    gas_limit: u64,
    chain_id: u64,
    basefee: u64,
}

fn tx() -> impl Strategy<Value = Tx> {
    let caller = any::<[u8; 20]>().prop_map(Address::from).prop_filter(
        "neither the contract nor the empty account sends",
        |caller| *caller != TARGET && *caller != EMPTY,
    );
    (
        (
            caller,
            prop_oneof![Just(U256::ZERO), any::<u64>().prop_map(U256::from)],
            prop::collection::vec(any::<u8>(), 0..100),
            0u64..1000,
            any::<[u8; 20]>().prop_map(Address::from),
            word(),
        ),
        (
            word(),
            any::<[u8; 32]>().prop_map(B256::from),
            TX_GAS..=u64::MAX,
            any::<u64>(),
            0u64..1000,
        ),
    )
        .prop_map(
            |(
                (caller, value, calldata, tip, coinbase, timestamp),
                (number, prevrandao, gas_limit, chain_id, basefee),
            )| Tx {
                caller,
                value,
                calldata,
                gas_price: basefee + tip,
                coinbase,
                timestamp,
                number,
                prevrandao,
                gas_limit,
                chain_id,
                basefee,
            },
        )
}

/// The engine's environment for `tx`, every input concrete.
fn env(tx: &Tx) -> Env {
    env_with_gas(tx, TX_GAS)
}

/// The engine's environment for `tx` with `gas`, which evm2 charges the caller for upfront.
fn env_with_gas(tx: &Tx, gas: u64) -> Env {
    let fee = U256::from(gas) * U256::from(tx.gas_price);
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
        // evm2's default: no excess blob gas.
        blobbasefee: U256::from(1u8),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        // evm2's target starts with nothing and nonce zero, and holds the value sent.
        balance: Input::Concrete(tx.value),
        nonce: 0,
        // evm2's caller exists, so `EXTCODEHASH` of it isn't zero. It has paid the value
        // and the fee, and the transaction bumped its nonce.
        accounts: BTreeMap::from([
            (
                tx.caller,
                Account {
                    code: Vec::new(),
                    storage: InitialStorage::Concrete(BTreeMap::new()),
                    balance: Input::Concrete(CALLER_BALANCE - tx.value - fee),
                    nonce: 1,
                },
            ),
            (
                EMPTY,
                Account {
                    code: Vec::new(),
                    storage: InitialStorage::Concrete(BTreeMap::new()),
                    balance: Input::Concrete(U256::ZERO),
                    nonce: 0,
                },
            ),
        ]),
    }
}

/// What the caller holds before the transaction.
const CALLER_BALANCE: U256 = U256::from_limbs([u64::MAX, u64::MAX, u64::MAX, u64::MAX >> 1]);

/// What evm2 did with a transaction.
struct Evm2Run {
    halt: Halt,
    /// The contract's nonzero storage afterwards.
    storage: BTreeMap<U256, U256>,
    /// The callee's, if there is one.
    callee_storage: BTreeMap<U256, U256>,
    /// Every account's nonzero storage, for accounts with any.
    all_storage: BTreeMap<Address, BTreeMap<U256, U256>>,
    /// Each event's emitter, topics and data.
    logs: Vec<(Address, Vec<U256>, Vec<u8>)>,
}

/// evm2 ran out of gas.
#[derive(Debug)]
struct OutOfGas {
    /// The last instruction evm2 started.
    opcode: Option<u8>,
}

/// Records the opcode of each instruction evm2 starts.
#[derive(Default)]
struct LastOpcode(Option<u8>);

impl Inspector<BaseEvmTypes> for LastOpcode {
    fn step(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        self.0 = Some(interp.opcode());
    }
}

/// What evm2 loads that nothing inserted: no account exists, and a block's hash is the
/// hash of its number in decimal, which the tests' models give `blockhash` too.
struct Unset;

impl DatabaseRef for Unset {
    type Error = std::convert::Infallible;

    fn get_account(&self, _address: &Address) -> Result<Option<AccountInfo>, Self::Error> {
        Ok(None)
    }

    fn get_code_by_hash(&self, _code_hash: &B256) -> Result<Bytecode, Self::Error> {
        Ok(Bytecode::default())
    }

    fn get_storage(&self, _address: &Address, _key: &Evm2Word) -> Result<Evm2Word, Self::Error> {
        Ok(U256::ZERO)
    }

    fn get_block_hash(&self, number: &Evm2Word) -> Result<B256, Self::Error> {
        Ok(alloy_primitives::keccak256(number.to_string().as_bytes()))
    }
}

/// Each account's slots a transaction wrote, and the accounts whose storage it wiped.
#[derive(Default)]
struct Written {
    slots: BTreeMap<Address, BTreeMap<U256, U256>>,
    wiped: Vec<Address>,
}

impl StateChangeSink for Written {
    type Error = std::convert::Infallible;

    fn storage_wipe(&mut self, address: Address) -> Result<(), Self::Error> {
        self.wiped.push(address);
        self.slots.remove(&address);
        Ok(())
    }

    fn storage(&mut self, change: StorageChange) -> Result<(), Self::Error> {
        self.slots
            .entry(change.address)
            .or_default()
            .insert(change.key, change.current);
        Ok(())
    }
}

fn spec_of(hardfork: Hardfork) -> SpecId {
    match hardfork {
        Hardfork::Frontier => SpecId::FRONTIER,
        Hardfork::Homestead => SpecId::HOMESTEAD,
        Hardfork::TangerineWhistle => SpecId::TANGERINE,
        Hardfork::SpuriousDragon => SpecId::SPURIOUS_DRAGON,
        Hardfork::Byzantium => SpecId::BYZANTIUM,
        Hardfork::Petersburg => SpecId::PETERSBURG,
        Hardfork::Istanbul => SpecId::ISTANBUL,
        Hardfork::Berlin => SpecId::BERLIN,
        Hardfork::London => SpecId::LONDON,
        Hardfork::Paris => SpecId::MERGE,
        Hardfork::Shanghai => SpecId::SHANGHAI,
        Hardfork::Cancun => SpecId::CANCUN,
        Hardfork::Prague => SpecId::PRAGUE,
        Hardfork::Osaka => SpecId::OSAKA,
    }
}

/// An evm2 for `tx`'s block under `hardfork` over `db`, with no cap on a transaction's gas
/// and with `code_size_limit` as the code size limit and twice it as the initcode limit, as
/// forge sets both; `None` keeps EIP-170's and EIP-3860's.
fn evm2_for<'a>(
    tx: &Tx,
    db: CacheDB<DbRef<Unset>>,
    code_size_limit: Option<usize>,
    hardfork: Hardfork,
) -> Evm<'a, BaseEvmTypes> {
    let spec = spec_of(hardfork);
    let mut version = Version::new(spec);
    version.chain_id = tx.chain_id;
    version.tx_gas_limit_cap = u64::MAX;
    if let Some(limit) = code_size_limit {
        version.max_code_size = limit;
        version.max_initcode_size = limit.saturating_mul(2);
    }
    let block = BlockEnvExt {
        number: tx.number,
        beneficiary: tx.coinbase,
        timestamp: tx.timestamp,
        gas_limit: U256::from(tx.gas_limit),
        basefee: U256::from(tx.basefee),
        prevrandao: tx.prevrandao.into(),
        blob_basefee: U256::from(1u8),
        ..BlockEnvExt::default()
    };
    Evm::new_with_execution_config(
        ExecutionConfig::for_spec_and_version(spec, version),
        spec,
        block,
        evm2::ethereum::ethereum_tx_registry(spec),
        db,
        Precompiles::base(spec),
    )
}

/// A call of [`TARGET`] by `tx` with `gas`, as evm2 takes it.
fn request(tx: &Tx, gas: u64) -> Recovered<TxEnvelope> {
    let request = TxLegacy {
        chain_id: Some(tx.chain_id),
        nonce: 0,
        gas_price: u128::from(tx.gas_price),
        gas_limit: gas,
        to: TxKind::Call(TARGET),
        value: tx.value,
        input: Bytes::copy_from_slice(&tx.calldata),
    };
    Recovered::new_unchecked(TxEnvelope::Legacy(request), tx.caller)
}

fn with_code(code: &[u8]) -> AccountInfo {
    AccountInfo::default().with_code(Bytecode::new_legacy(Bytes::copy_from_slice(code)))
}

/// evm2's halt for `code` run by `tx`.
fn evm2_halt(code: &[u8], tx: &Tx) -> Result<Halt, OutOfGas> {
    evm2_run(code, tx, &BTreeMap::new(), &[], TX_GAS).map(|run| run.halt)
}

/// `code` run by `tx` with `gas` over `storage` in evm2, with `callee` at [`CALLEE`]
/// unless it is empty. `fuzz/evm-smith-diff` has a copy with evm-smith's setup; keep the
/// halt mapping the same in both. There is no cap on `gas`, but the block's gas limit must cover it.
fn evm2_run(
    code: &[u8],
    tx: &Tx,
    storage: &BTreeMap<U256, U256>,
    callee: &[u8],
    gas: u64,
) -> Result<Evm2Run, OutOfGas> {
    evm2_run_limited(code, tx, storage, callee, gas, None, Hardfork::Osaka)
}

/// [`evm2_run`] under `hardfork`, with `code_size_limit` as in [`evm2_for`].
#[expect(
    clippy::panic_in_result_fn,
    reason = "the generators never reach the halts that panic; reaching one is a test bug"
)]
fn evm2_run_limited(
    code: &[u8],
    tx: &Tx,
    storage: &BTreeMap<U256, U256>,
    callee: &[u8],
    gas: u64,
    code_size_limit: Option<usize>,
    hardfork: Hardfork,
) -> Result<Evm2Run, OutOfGas> {
    let mut db = CacheDB::new(DbRef::new(Unset));
    db.insert_account_info(&TARGET, with_code(code));
    for (key, value) in storage {
        db.insert_account_storage(&TARGET, key, value);
    }
    if !callee.is_empty() {
        db.insert_account_info(&CALLEE, with_code(callee));
    }
    db.insert_account_info(&EMPTY, AccountInfo::default());
    db.insert_account_info(
        &tx.caller,
        AccountInfo {
            balance: CALLER_BALANCE,
            ..AccountInfo::default()
        },
    );
    let mut evm = evm2_for(tx, db, code_size_limit, hardfork);
    let mut last = LastOpcode::default();
    let executed = evm
        .transact_with_inspector(&request(tx, gas), &mut last)
        .unwrap();
    let mut written = Written::default();
    for account in executed.account_changes() {
        let Ok(()) = account.visit(&mut written);
    }
    let result = executed.commit();
    let storage_of = |address: Address, before: &BTreeMap<U256, U256>| {
        let mut after = if written.wiped.contains(&address) {
            BTreeMap::new()
        } else {
            before.clone()
        };
        if let Some(slots) = written.slots.get(&address) {
            after.extend(slots);
        }
        after.retain(|_, value| !value.is_zero());
        after
    };
    let after = storage_of(TARGET, storage);
    let callee_storage = storage_of(CALLEE, &BTreeMap::new());
    let mut all_storage = BTreeMap::new();
    let touched = written.slots.keys().copied().chain(std::iter::once(TARGET));
    for address in touched {
        let before = if address == TARGET {
            storage
        } else {
            &BTreeMap::new()
        };
        let slots = storage_of(address, before);
        if !slots.is_empty() {
            all_storage.insert(address, slots);
        }
    }
    let logs = result
        .logs
        .iter()
        .map(|log| {
            let topics = log.topics().iter().map(|&topic| topic.into()).collect();
            (log.address, topics, log.data.data.to_vec())
        })
        .collect();
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "`InstrStop` is non-exhaustive; the rest are unexpected"
    )]
    let halt = match result.stop {
        InstrStop::Stop | InstrStop::SelfDestruct => Halt::Stop,
        InstrStop::Return => Halt::Return(concrete(&result.output).into()),
        InstrStop::Revert => Halt::Revert(concrete(&result.output).into()),
        InstrStop::OutOfGas
        | InstrStop::MemoryOOG
        | InstrStop::MemoryLimitOOG
        | InstrStop::PrecompileOOG
        | InstrStop::InvalidOperandOOG
        | InstrStop::ReentrancySentryOOG => return Err(OutOfGas { opcode: last.0 }),
        // `NotActivated`: an opcode from a later fork, which this one doesn't define.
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
    Ok(Evm2Run {
        halt,
        storage: after,
        callee_storage,
        all_storage,
        logs,
    })
}

/// Logs with concrete topics and data, as evm2 reports them.
fn concrete_logs(logs: &[Log]) -> Vec<(Address, Vec<U256>, Vec<u8>)> {
    logs.iter()
        .map(|log| {
            let topics = log
                .topics
                .iter()
                .map(|topic| topic.concrete().unwrap())
                .collect();
            let data = log
                .data
                .iter()
                .map(|byte| byte.concrete().unwrap())
                .collect();
            let address = log.address.concrete().unwrap();
            (Address::from_word(address.into()), topics, data)
        })
        .collect()
}

/// Merges what the comparison doesn't tell apart. evm2 reports which invalid byte it hit
/// only as "not found" or "0xfe", and on chain both stack errors are the same exceptional
/// halt. The unit tests check our exact reasons.
///
/// Copied in `fuzz/evm-smith-diff`; keep the two the same.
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

fn config() -> Config {
    // Below what 16M gas can pay for (about 2.9 MB), so evm2 never fails where we pass.
    Config {
        memory_limit: MemSize::new(1 << 20),
        step_limit: 10_000,
        ..Config::default()
    }
}

/// Bytes of instructions the engine executes, without `GAS`, which is symbolic.
const IMPLEMENTED: &[u8] = &[
    0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x10, 0x11, 0x12, 0x13,
    0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x50, 0x51, 0x52, 0x53, 0x56,
    0x57, 0x58, 0x59, 0x5b, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x7f, 0x80, 0x81, 0x8f, 0x90, 0x91,
    0x9f, 0xf3, 0xfd, 0xfe, 0x30, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x41, 0x42,
    0x43, 0x44, 0x45, 0x46, 0x48, 0x49, 0x4a, 0x20, 0x54, 0x55, 0x5c, 0x5d, 0xa0, 0xa1, 0xa2, 0xa3,
    0xa4, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x31, 0x47,
];

/// Raw bytes, mostly implemented instructions, so push data runs off the end of the code,
/// jumps land in push data, and nothing is shaped by the generator.
fn raw_code() -> impl Strategy<Value = Vec<u8>> {
    let byte = prop_oneof![
        4 => prop::sample::select(IMPLEMENTED),
        1 => any::<u8>(),
    ];
    prop::collection::vec(byte, 0..64)
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    #[test]
    fn concrete_execution_matches_evm2(
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(item(), 1..60),
        tx in tx(),
    ) {
        let code = assemble(&prelude, &items);
        let mut pool = ExprPool::new();
        let exploration = explore(&mut pool, &Program::decode(&code), &env(&tx), &config());
        prop_assert_eq!(exploration.paths.len(), 1);
        let path = exploration.paths.into_iter().next().unwrap();
        prop_assert!(path.state.constraints().is_empty());
        let outcome = path.outcome;
        prop_assert!(pool.is_empty(), "a concrete run built expressions");
        let our_logs = concrete_logs(&path.logs);
        let ours = match outcome {
            Outcome::AssertionFailed { pc } => panic!("an assertion failed at {pc:?} with no cheats"),
            Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
            Outcome::Halted(Halt::MemoryLimit) => return Err(TestCaseError::reject("memory limit")),
            Outcome::Halted(halt) => halt,
            Outcome::Stuck(stuck) => {
                prop_assert_eq!(stuck.reason, StuckReason::StepLimit, "stuck at {:?}", stuck.pc);
                return Err(TestCaseError::reject("step limit"));
            }
        };
        let theirs = evm2_run(&code, &tx, &BTreeMap::new(), &[], TX_GAS);
        if let Err(out_of_gas) = &theirs && differs_only_in_order(&ours, out_of_gas) {
            return Err(TestCaseError::reject("evm2 ran out of gas first"));
        }
        let theirs = theirs.ok();
        prop_assert_eq!(
            Some(comparable(ours)),
            theirs.as_ref().map(|run| run.halt.clone()),
            "code {}",
            alloy_primitives::hex::encode(&code)
        );
        prop_assert_eq!(Some(our_logs), theirs.map(|run| run.logs));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(4096))]

    #[test]
    fn raw_bytecode_matches_evm2(code in raw_code(), tx in tx()) {
        let exploration = explore(&mut ExprPool::new(), &Program::decode(&code), &env(&tx), &config());
        // A condition on GAS forks; evm2 follows one side, so only single paths compare.
        let [path] = exploration.paths.as_slice() else {
            return Err(TestCaseError::reject("forked"));
        };
        let outcome = path.outcome.clone();
        let ours = match outcome {
            Outcome::AssertionFailed { pc } => panic!("an assertion failed at {pc:?} with no cheats"),
            Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
            Outcome::Halted(Halt::MemoryLimit) | Outcome::Stuck(_) => {
                return Err(TestCaseError::reject("not comparable"));
            }
            Outcome::Halted(halt) => halt,
        };
        // GAS is symbolic: output it reached holds its bytes, where evm2 has the number.
        if let Halt::Return(data) | Halt::Revert(data) = &ours
            && data.bytes().is_none_or(|bytes| bytes.iter().any(|byte| matches!(byte, Byte::Symbolic(_))))
        {
            return Err(TestCaseError::reject("output from GAS"));
        }
        let theirs = evm2_halt(&code, &tx);
        if let Err(out_of_gas) = &theirs && differs_only_in_order(&ours, out_of_gas) {
            return Err(TestCaseError::reject("evm2 ran out of gas first"));
        }
        prop_assert_eq!(
            Some(comparable(ours)),
            theirs.ok(),
            "code {}",
            alloy_primitives::hex::encode(&code)
        );
    }
}

/// Whether evm2 running out of gas where we halt with `ours` is only a matter of order.
/// A `LOG` with a huge size and too few topics underflows the stack before it touches
/// memory, but evm2 charges for the memory between popping the offset and size and
/// popping the topics. Either way the transaction fails and every bit of gas is spent.
fn differs_only_in_order(ours: &Halt, theirs: &OutOfGas) -> bool {
    *ours == Halt::StackUnderflow
        && theirs
            .opcode
            .is_some_and(|opcode| (0xa0..=0xa4).contains(&opcode))
}

/// A memory operand: a constant, or a calldata word masked to `mask`, which is symbolic
/// when calldata is.
#[derive(Clone, Debug)]
enum Operand {
    Const(u16),
    Calldata { word: u8, mask: u16 },
}

/// A stored value: a constant or a whole calldata word.
#[derive(Clone, Debug)]
enum Value {
    Const(U256),
    Calldata(u8),
}

#[derive(Clone, Debug)]
enum MemItem {
    Store(Operand, Value),
    Store8(Operand, Value),
    /// `MLOAD` at the operand, stored at a constant offset so the result shows.
    Load(Operand, u16),
    MCopy {
        dst: Operand,
        src: Operand,
        size: Operand,
    },
    CalldataCopy {
        dst: Operand,
        src: Operand,
        size: Operand,
    },
    CodeCopy {
        dst: Operand,
        src: Operand,
        size: Operand,
    },
    /// `MSIZE`, stored at a constant offset.
    MSize(u16),
    /// `mstore(at, or(and(mload(at), mask), value))`, as solc writes a selector over a word.
    Merge(Operand, U256, Value),
    /// The item, skipped when the low bit of a calldata word is set.
    Unless(u8, Box<MemItem>),
}

/// Offsets below 256 and sizes below 64, so every access fits in what the program returns.
fn operand(mask: u16) -> impl Strategy<Value = Operand> {
    prop_oneof![
        (0..=mask).prop_map(Operand::Const),
        (0u8..4).prop_map(move |word| Operand::Calldata { word, mask }),
    ]
}

fn value() -> impl Strategy<Value = Value> {
    prop_oneof![
        word().prop_map(Value::Const),
        (0u8..4).prop_map(Value::Calldata)
    ]
}

/// Runs of ones, as masks keeping or clearing whole fields, or any word.
fn mask() -> impl Strategy<Value = U256> {
    prop_oneof![
        (0usize..=256, 0usize..256).prop_map(|(bits, at)| {
            let ones = if bits >= 256 {
                U256::MAX
            } else {
                (U256::from(1u8) << bits) - U256::from(1u8)
            };
            ones << at
        }),
        word(),
    ]
}

fn mem_item() -> impl Strategy<Value = MemItem> {
    let offset = || operand(0xff);
    let size = || operand(0x3f);
    let leaf = prop_oneof![
        (offset(), value()).prop_map(|(at, v)| MemItem::Store(at, v)),
        (offset(), value()).prop_map(|(at, v)| MemItem::Store8(at, v)),
        (offset(), 0u16..0x100).prop_map(|(at, dst)| MemItem::Load(at, dst)),
        (offset(), offset(), size()).prop_map(|(dst, src, size)| MemItem::MCopy { dst, src, size }),
        (offset(), operand(0x7f), size()).prop_map(|(dst, src, size)| MemItem::CalldataCopy {
            dst,
            src,
            size
        }),
        (offset(), operand(0x7f), size()).prop_map(|(dst, src, size)| MemItem::CodeCopy {
            dst,
            src,
            size
        }),
        (0u16..0x100).prop_map(MemItem::MSize),
        (offset(), mask(), value()).prop_map(|(at, mask, v)| MemItem::Merge(at, mask, v)),
    ];
    leaf.prop_recursive(1, 4, 1, |inner| {
        (0u8..4, inner).prop_map(|(word, item)| MemItem::Unless(word, Box::new(item)))
    })
}

fn emit_operand(code: &mut Vec<u8>, operand: &Operand) {
    match operand {
        Operand::Const(value) => code.extend(push2(*value)),
        Operand::Calldata { word, mask } => {
            // PUSH1 32w CALLDATALOAD PUSH2 mask AND
            code.extend_from_slice(&[0x60, 32 * word, 0x35]);
            code.extend(push2(*mask));
            code.push(0x16);
        }
    }
}

fn emit_value(code: &mut Vec<u8>, value: &Value) {
    match value {
        Value::Const(value) => code.extend(push_bytes(*value)),
        Value::Calldata(word) => code.extend_from_slice(&[0x60, 32 * word, 0x35]),
    }
}

fn emit_store(code: &mut Vec<u8>, op: u8, at: &Operand, value: &Value) {
    emit_value(code, value);
    emit_operand(code, at);
    code.push(op);
}

/// The operands pushed in order, so the first ends up deepest.
fn emit_copy(code: &mut Vec<u8>, op: u8, operands: [&Operand; 3]) {
    for operand in operands {
        emit_operand(code, operand);
    }
    code.push(op);
}

fn emit(code: &mut Vec<u8>, item: &MemItem) {
    match item {
        MemItem::Store(at, value) => emit_store(code, 0x52, at, value),
        MemItem::Store8(at, value) => emit_store(code, 0x53, at, value),
        MemItem::Load(at, dst) => {
            emit_operand(code, at);
            code.push(0x51);
            code.extend(push2(*dst));
            code.push(0x52);
        }
        MemItem::MCopy { dst, src, size } => emit_copy(code, 0x5e, [size, src, dst]),
        MemItem::CalldataCopy { dst, src, size } => emit_copy(code, 0x37, [size, src, dst]),
        MemItem::CodeCopy { dst, src, size } => emit_copy(code, 0x39, [size, src, dst]),
        MemItem::MSize(dst) => {
            code.push(0x59);
            code.extend(push2(*dst));
            code.push(0x52);
        }
        MemItem::Merge(at, mask, value) => {
            emit_value(code, value);
            code.extend(push_bytes(*mask));
            emit_operand(code, at);
            // MLOAD AND OR
            code.extend_from_slice(&[0x51, 0x16, 0x17]);
            emit_operand(code, at);
            code.push(0x52);
        }
        MemItem::Unless(word, item) => {
            // PUSH1 32w CALLDATALOAD PUSH1 1 AND PUSH2 skip JUMPI <item> JUMPDEST
            code.extend_from_slice(&[0x60, 32 * word, 0x35, 0x60, 0x01, 0x16]);
            let jump_at = code.len();
            code.extend(push2(0));
            code.push(0x57);
            emit(code, item);
            let skip = u16::try_from(code.len()).unwrap();
            code[jump_at + 1..jump_at + 3].copy_from_slice(&skip.to_be_bytes());
            code.push(0x5b);
        }
    }
}

/// The items, then returning the first 0x160 bytes of memory, which covers every access.
fn assemble_mem(items: &[MemItem]) -> Vec<u8> {
    let mut code = Vec::new();
    for item in items {
        emit(&mut code, item);
    }
    // PUSH2 0x160 PUSH0 RETURN
    code.extend(push2(0x160));
    code.extend_from_slice(&[0x5f, 0xf3]);
    code
}

/// A model in which the calldata variables hold `calldata`, over every variable the
/// paths mention.
/// Assigns the calldata variables from `calldata` and the initial storage variable from
/// `storage`.
fn inputs_model(
    pool: &ExprPool,
    roots: &[ExprId],
    calldata: &[u8],
    storage: &BTreeMap<U256, U256>,
) -> Model {
    let mut model = Model::new();
    let mut seen = Vec::new();
    for &root in roots {
        for var in pool.free_vars(root) {
            if seen.contains(&var) {
                continue;
            }
            seen.push(var);
            let name = pool.var_name(var);
            let value = if name.starts_with("calldatasize#") {
                ExprValue::word(U256::from(calldata.len()))
            } else if name.starts_with("calldata#") {
                // Bytes past the size are unconstrained, so a solver may put anything
                // there: a filler that isn't zero checks that reads past the size give 0.
                let mut array = ArrayValue::constant(Width::WORD, Width::BYTE, U256::from(0xaau8));
                for (i, &byte) in calldata.iter().enumerate() {
                    array.set(U256::from(i), U256::from(byte));
                }
                ExprValue::Array(array)
            } else if name.starts_with("storage#") {
                let mut array = ArrayValue::constant(Width::WORD, Width::WORD, U256::ZERO);
                for (&key, &value) in storage {
                    array.set(key, value);
                }
                ExprValue::Array(array)
            } else {
                panic!("an input other than calldata: {name}");
            };
            model.assign(pool, var, value).unwrap();
        }
    }
    model
}

fn byte_value(evaluator: &mut Evaluator<'_>, byte: Byte) -> u8 {
    match byte {
        Byte::Concrete(byte) => byte,
        Byte::Symbolic(id) => match evaluator.eval(id) {
            ExprValue::Bv { value, width: _ } => u8::try_from(value).unwrap(),
            other @ (ExprValue::Bool(_) | ExprValue::Array(_)) => {
                panic!("a byte evaluated to {other:?}")
            }
        },
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Explored with symbolic calldata, at least one path holds for the transaction's
    /// calldata, and under it each that does returns what evm2 returns. More than one can: a
    /// load's split on where writes landed has a side for a copy that starts at a place, which
    /// a copy too short to reach the load from there is on beside the side where it missed.
    #[test]
    fn symbolic_memory_matches_evm2_under_each_input(
        items in prop::collection::vec(mem_item(), 1..12),
        tx in tx(),
    ) {
        symbolic_paths_match_evm2(&assemble_mem(&items), &tx)?;
    }

    /// A constructor whose arguments are symbolic calldata: it returns its code size, a
    /// copy of its code from `offset`, possibly past the end, and a mark if `threshold`
    /// exceeds its first argument word, all of which evm2 agrees with under each input.
    #[test]
    fn symbolic_constructor_arguments_match_evm2(
        args in 0u16..=64,
        offset in 0u16..140,
        size in 0u8..=48,
        threshold in prop::option::of(any::<u8>()),
        tx in tx(),
    ) {
        symbolic_matches_evm2(&constructor_creator(args, offset, size, threshold), &tx)?;
    }

    /// A CREATE2 whose salt and constructor argument are symbolic calldata, at an address
    /// only a hash of them gives, then a call to it and the same CREATE2 again: evm2
    /// agrees on the address, what the account sees as ADDRESS, SELFBALANCE and the
    /// CALLER of its callee, and the second create's failure, under each input.
    #[test]
    fn create2_at_a_symbolic_address_matches_evm2(tx in tx()) {
        symbolic_matches_evm2(&CREATE2_PROBER, &tx)?;
    }
}

/// Returns, when called with one byte, its caller. Otherwise CREATE2s, with the call's
/// value, salt calldata word 0, from a constructor that deploys a probe, followed by
/// calldata word 1 as its argument; calls the new account; makes the same CREATE2 again
/// with no value; and returns the address, the probe's ADDRESS, SELFBALANCE and the
/// CALLER this contract saw when the probe called back, then the second create's result.
const CREATE2_PROBER: [u8; 98] = [
    // CALLDATASIZE PUSH1 1 EQ PUSH1 57 JUMPI
    0x36, 0x60, 0x01, 0x14, 0x60, 0x39, 0x57,
    // PUSH1 33 PUSH1 65 PUSH0 CODECOPY: the constructor and probe at memory 0.
    0x60, 0x21, 0x60, 0x41, 0x5f, 0x39,
    // PUSH1 32 CALLDATALOAD PUSH1 33 MSTORE: the argument after them.
    0x60, 0x20, 0x35, 0x60, 0x21, 0x52,
    // PUSH0 CALLDATALOAD PUSH1 65 PUSH0 CALLVALUE CREATE2 DUP1 PUSH1 100 MSTORE
    0x5f, 0x35, 0x60, 0x41, 0x5f, 0x34, 0xf5, 0x80, 0x60, 0x64, 0x52,
    // PUSH1 96 PUSH1 132 PUSH0 PUSH0 PUSH0 DUP6 GAS CALL POP POP
    0x60, 0x60, 0x60, 0x84, 0x5f, 0x5f, 0x5f, 0x85, 0x5a, 0xf1, 0x50, 0x50,
    // PUSH0 CALLDATALOAD PUSH1 65 PUSH0 PUSH0 CREATE2 PUSH1 228 MSTORE
    0x5f, 0x35, 0x60, 0x41, 0x5f, 0x5f, 0xf5, 0x60, 0xe4, 0x52,
    // PUSH1 160 PUSH1 100 RETURN
    0x60, 0xa0, 0x60, 0x64, 0xf3,
    // 57: JUMPDEST CALLER PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    0x5b, 0x33, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    // 65, the constructor: PUSH1 23 PUSH1 10 PUSH0 CODECOPY PUSH1 23 PUSH0 RETURN
    0x60, 0x17, 0x60, 0x0a, 0x5f, 0x39, 0x60, 0x17, 0x5f, 0xf3,
    // The probe: PUSH1 32 PUSH1 64 PUSH1 1 PUSH0 PUSH0 CALLER GAS CALL POP, a call back
    // to its creator; ADDRESS PUSH0 MSTORE SELFBALANCE PUSH1 32 MSTORE PUSH1 96 PUSH0
    // RETURN.
    0x60, 0x20, 0x60, 0x40, 0x60, 0x01, 0x5f, 0x5f, 0x33, 0x5a, 0xf1, 0x50, 0x30, 0x5f, 0x52, 0x47,
    0x60, 0x20, 0x52, 0x60, 0x60, 0x5f, 0xf3,
];

/// Explored with symbolic calldata, exactly one path of `code` holds for `tx`'s calldata,
/// and under it that path ends as `code` does in evm2.
fn symbolic_matches_evm2(code: &[u8], tx: &Tx) -> Result<(), TestCaseError> {
    let holding = symbolic_paths_match_evm2(code, tx)?;
    prop_assert_eq!(holding, 1, "paths holding for the calldata");
    Ok(())
}

/// Explored with symbolic calldata, how many paths of `code` hold for `tx`'s calldata, at least
/// one, each of which ends under it as `code` does in evm2.
fn symbolic_paths_match_evm2(code: &[u8], tx: &Tx) -> Result<usize, TestCaseError> {
    let mut pool = ExprPool::new();
    let env = Env {
        calldata: Calldata::Symbolic {
            max_size: MemSize::new(1 << 16),
        },
        ..env(tx)
    };
    // The repair budget decides only whether a side gets a witness, never whether it
    // is dropped, so a small one keeps every path and saves time.
    let config = Config {
        branch_budget: Budget {
            repairs: 4,
            ..Budget::default()
        },
        ..config()
    };
    let exploration = explore(&mut pool, &Program::decode(code), &env, &config);
    let mut roots = Vec::new();
    for path in &exploration.paths {
        roots.extend_from_slice(path.state.constraints());
        if let Outcome::Halted(
            Halt::Return(ReturnData::Bytes(data)) | Halt::Revert(ReturnData::Bytes(data)),
        ) = &path.outcome
        {
            roots.extend(data.iter().filter_map(|byte| match byte {
                Byte::Symbolic(id) => Some(*id),
                Byte::Concrete(_) => None,
            }));
        }
    }
    let model = inputs_model(&pool, &roots, &tx.calldata, &BTreeMap::new());
    let mut evaluator = Evaluator::new(&pool, &model);
    let mut holding = Vec::new();
    for path in &exploration.paths {
        let holds = path
            .state
            .constraints()
            .iter()
            .all(|&constraint| evaluator.eval(constraint) == ExprValue::Bool(true));
        if holds {
            holding.push(path);
        }
    }
    prop_assert!(!holding.is_empty(), "no path holds for the calldata");
    let theirs = evm2_halt(code, tx).ok();
    for path in &holding {
        let ours = match &path.outcome {
            Outcome::AssertionFailed { pc } => {
                return Err(TestCaseError::fail(format!(
                    "an assertion failed at {pc:?} with no cheats"
                )));
            }
            Outcome::AssumedAway => {
                return Err(TestCaseError::fail(
                    "an assume excluded a side with no cheats",
                ));
            }
            Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => Halt::Return(
                data.iter()
                    .map(|&byte| Byte::Concrete(byte_value(&mut evaluator, byte)))
                    .collect::<Vec<_>>()
                    .into(),
            ),
            Outcome::Halted(halt) => halt.clone(),
            Outcome::Stuck(stuck) => {
                prop_assert_eq!(stuck.reason.clone(), StuckReason::StepLimit);
                return Err(TestCaseError::reject("step limit"));
            }
        };
        prop_assert_eq!(
            Some(ours),
            theirs.clone(),
            "code {}",
            alloy_primitives::hex::encode(code)
        );
    }
    Ok(holding.len())
}

/// Creates a contract from a constructor followed by the first `args` bytes of calldata,
/// then returns what the constructor reverted with: its `CODESIZE`, then `size` bytes of
/// its code from `offset`, and with `threshold`, a mark at byte 0 unless `threshold`
/// exceeds its first argument word.
fn constructor_creator(args: u16, offset: u16, size: u8, threshold: Option<u8>) -> Vec<u8> {
    let mut constructor = vec![
        0x38, 0x5f, 0x52, // CODESIZE PUSH0 MSTORE
        0x60, size, 0x61, // PUSH1 size PUSH2 offset PUSH1 32 CODECOPY
    ];
    constructor.extend(offset.to_be_bytes());
    constructor.extend([0x60, 0x20, 0x39]);
    // The branch's PUSH2s take the constructor's length and the JUMPDEST's offset, which
    // come after it: placeholders, filled once the length is known.
    let branch_at = constructor.len();
    if let Some(threshold) = threshold {
        // PUSH1 32 PUSH2 len PUSH1 0x80 CODECOPY PUSH1 0x80 MLOAD PUSH1 threshold GT
        // PUSH2 dest JUMPI PUSH1 0xaa PUSH0 MSTORE8 JUMPDEST
        constructor.extend([
            0x60, 0x20, 0x61, 0, 0, 0x60, 0x80, 0x39, 0x60, 0x80, 0x51, 0x60, threshold, 0x11,
            0x61, 0, 0, 0x57, 0x60, 0xaa, 0x5f, 0x53, 0x5b,
        ]);
    }
    // PUSH1 32+size PUSH0 REVERT
    constructor.extend([0x60, 32 + size, 0x5f, 0xfd]);
    let len = u16::try_from(constructor.len()).unwrap();
    if threshold.is_some() {
        let dest = u16::try_from(branch_at + 22).unwrap();
        constructor[branch_at + 3..branch_at + 5].copy_from_slice(&len.to_be_bytes());
        constructor[branch_at + 15..branch_at + 17].copy_from_slice(&dest.to_be_bytes());
    }
    const CREATOR_LEN: u16 = 29;
    // PUSH2 len PUSH2 CREATOR_LEN PUSH0 CODECOPY: the constructor at memory 0.
    let mut code = vec![0x61];
    code.extend(len.to_be_bytes());
    code.push(0x61);
    code.extend(CREATOR_LEN.to_be_bytes());
    code.extend([0x5f, 0x39]);
    // PUSH1 args PUSH0 PUSH2 len CALLDATACOPY: the arguments after it.
    code.extend([0x60, u8::try_from(args).unwrap(), 0x5f, 0x61]);
    code.extend(len.to_be_bytes());
    code.push(0x37);
    // PUSH2 len+args PUSH0 PUSH0 CREATE POP
    code.push(0x61);
    code.extend((len + args).to_be_bytes());
    code.extend([0x5f, 0x5f, 0xf0, 0x50]);
    // RETURNDATASIZE PUSH0 PUSH0 RETURNDATACOPY RETURNDATASIZE PUSH0 RETURN
    code.extend([0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xf3]);
    assert_eq!(code.len(), usize::from(CREATOR_LEN));
    code.extend(constructor);
    code
}

#[derive(Clone, Debug)]
enum StorageItem {
    Store {
        transient: bool,
        key: Key,
        value: Value,
    },
    /// A load, stored in memory at `32 * dst` so the result shows.
    Load { transient: bool, key: Key, dst: u8 },
    /// The item, skipped when the low bit of a calldata word is set.
    Unless(u8, Box<StorageItem>),
}

#[derive(Clone, Debug)]
enum Key {
    Slot(Operand),
    /// A field of a mapping's value, as Solidity computes it: `keccak256(key . slot) +
    /// offset`.
    Mapping {
        key: Operand,
        slot: u8,
        offset: u8,
    },
    /// A mapping of mappings: `keccak256(outer . keccak256(inner . slot))`.
    Nested {
        inner: Operand,
        outer: Operand,
        slot: u8,
    },
    /// A field of an element of an array of two-word structs:
    /// `keccak256(slot) + 2 * index + offset`.
    Element {
        index: Operand,
        slot: u8,
        offset: u8,
    },
}

/// Slots and mapping keys from 0 to 3, so that different operands often alias.
fn key() -> impl Strategy<Value = Key> {
    prop_oneof![
        operand(3).prop_map(Key::Slot),
        (operand(3), 0u8..2, 0u8..2).prop_map(|(key, slot, offset)| Key::Mapping {
            key,
            slot,
            offset
        }),
        (operand(3), operand(3), 0u8..2).prop_map(|(inner, outer, slot)| Key::Nested {
            inner,
            outer,
            slot
        }),
        (operand(3), 0u8..2, 0u8..2).prop_map(|(index, slot, offset)| Key::Element {
            index,
            slot,
            offset
        }),
    ]
}

/// `keccak256(key . slot)` with `key` on the stack: key PUSH0 MSTORE, the slot (pushed
/// by `slot`) PUSH1 32 MSTORE, PUSH1 64 PUSH0 KECCAK256.
fn emit_hash(code: &mut Vec<u8>, slot: impl FnOnce(&mut Vec<u8>)) {
    code.extend_from_slice(&[0x5f, 0x52]);
    slot(code);
    code.extend_from_slice(&[0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20]);
}

fn emit_key(code: &mut Vec<u8>, key: &Key) {
    match key {
        Key::Slot(slot) => emit_operand(code, slot),
        Key::Mapping { key, slot, offset } => {
            emit_operand(code, key);
            emit_hash(code, |code| code.extend_from_slice(&[0x60, *slot]));
            // PUSH1 offset ADD
            code.extend_from_slice(&[0x60, *offset, 0x01]);
        }
        Key::Nested { inner, outer, slot } => {
            emit_operand(code, inner);
            emit_hash(code, |code| code.extend_from_slice(&[0x60, *slot]));
            // The inner hash goes to 32 as the outer one's slot: PUSH1 32 MSTORE.
            code.extend_from_slice(&[0x60, 0x20, 0x52]);
            emit_operand(code, outer);
            // outer PUSH0 MSTORE PUSH1 64 PUSH0 KECCAK256
            code.extend_from_slice(&[0x5f, 0x52, 0x60, 0x40, 0x5f, 0x20]);
        }
        Key::Element {
            index,
            slot,
            offset,
        } => {
            // index PUSH1 2 MUL, PUSH1 slot PUSH0 MSTORE PUSH1 32 PUSH0 KECCAK256 ADD,
            // PUSH1 offset ADD
            emit_operand(code, index);
            code.extend_from_slice(&[0x60, 0x02, 0x02, 0x60, *slot, 0x5f, 0x52]);
            code.extend_from_slice(&[0x60, 0x20, 0x5f, 0x20, 0x01, 0x60, *offset, 0x01]);
        }
    }
}

/// The inputs of the hashes in the slot `key` names with every operand a constant, so a
/// test can hand them to the pool as setUp's concrete execution would.
fn concrete_slot(key: &Key, value: impl Fn(&Operand) -> u16) -> (U256, Vec<Vec<u8>>) {
    let word = |value: U256| value.to_be_bytes::<32>().to_vec();
    let hash = |input: &[u8]| U256::from_be_bytes(alloy_primitives::keccak256(input).0);
    match key {
        Key::Slot(slot) => (U256::from(value(slot)), Vec::new()),
        Key::Mapping { key, slot, offset } => {
            let input = [word(U256::from(value(key))), word(U256::from(*slot))].concat();
            (hash(&input) + U256::from(*offset), vec![input])
        }
        Key::Nested { inner, outer, slot } => {
            let first = [word(U256::from(value(inner))), word(U256::from(*slot))].concat();
            let second = [word(U256::from(value(outer))), word(hash(&first))].concat();
            (hash(&second), vec![first, second])
        }
        Key::Element {
            index,
            slot,
            offset,
        } => {
            let input = word(U256::from(*slot));
            let element = U256::from(2 * value(index) + u16::from(*offset));
            (hash(&input) + element, vec![input])
        }
    }
}

fn storage_item() -> impl Strategy<Value = StorageItem> {
    let leaf = prop_oneof![
        (any::<bool>(), key(), value()).prop_map(|(transient, key, value)| {
            StorageItem::Store {
                transient,
                key,
                value,
            }
        }),
        (any::<bool>(), key(), 0u8..8).prop_map(|(transient, key, dst)| {
            StorageItem::Load {
                transient,
                key,
                dst,
            }
        }),
    ];
    leaf.prop_recursive(1, 4, 1, |inner| {
        (0u8..4, inner).prop_map(|(word, item)| StorageItem::Unless(word, Box::new(item)))
    })
}

fn emit_storage(code: &mut Vec<u8>, item: &StorageItem) {
    match item {
        StorageItem::Store {
            transient,
            key,
            value,
        } => {
            emit_value(code, value);
            emit_key(code, key);
            code.push(if *transient { 0x5d } else { 0x55 });
        }
        StorageItem::Load {
            transient,
            key,
            dst,
        } => {
            emit_key(code, key);
            code.push(if *transient { 0x5c } else { 0x54 });
            code.extend(push2(32 * u16::from(*dst)));
            code.push(0x52);
        }
        StorageItem::Unless(word, item) => {
            // PUSH1 32w CALLDATALOAD PUSH1 1 AND PUSH2 skip JUMPI <item> JUMPDEST
            code.extend_from_slice(&[0x60, 32 * word, 0x35, 0x60, 0x01, 0x16]);
            let jump_at = code.len();
            code.extend(push2(0));
            code.push(0x57);
            emit_storage(code, item);
            let skip = u16::try_from(code.len()).unwrap();
            code[jump_at + 1..jump_at + 3].copy_from_slice(&skip.to_be_bytes());
            code.push(0x5b);
        }
    }
}

/// The items, then returning, or reverting with, the 8 words the loads store to.
fn assemble_storage(items: &[StorageItem], revert: bool) -> Vec<u8> {
    let mut code = Vec::new();
    for item in items {
        emit_storage(&mut code, item);
    }
    // PUSH2 0x100 PUSH0 RETURN, or REVERT
    code.extend(push2(0x100));
    code.extend_from_slice(&[0x5f, if revert { 0xfd } else { 0xf3 }]);
    code
}

/// Some slots set before the run, as setUp would leave them: plain slots 0 to 3, and
/// mapping, nested mapping and array slots at keys 0 to 3, which collide with the stored
/// ones. Each comes with the inputs of its hashes.
fn initial_storage() -> impl Strategy<Value = Vec<(U256, U256, Vec<Vec<u8>>)>> {
    let slot = key().prop_map(|key| {
        concrete_slot(&key, |operand| match operand {
            Operand::Const(value) => *value,
            Operand::Calldata { word, .. } => u16::from(*word),
        })
    });
    prop::collection::vec((slot, word()), 0..6).prop_map(|slots| {
        slots
            .into_iter()
            .map(|((slot, inputs), value)| (slot, value, inputs))
            .collect()
    })
}

fn word_value(evaluator: &mut Evaluator<'_>, word: Word) -> U256 {
    match word {
        Word::Concrete(value) => value,
        Word::Symbolic(id) => match evaluator.eval(id) {
            ExprValue::Bv { value, width: _ } => value,
            other @ (ExprValue::Bool(_) | ExprValue::Array(_)) => {
                panic!("a word evaluated to {other:?}")
            }
        },
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    /// Explored with symbolic calldata, and storage that starts either as the given
    /// values or as an unknown array the model then fixes to them, exactly one path holds
    /// for the transaction, and under it that path returns what evm2 returns and leaves
    /// storage as evm2 does, a revert's writes discarded.
    #[test]
    fn storage_matches_evm2_under_each_input(
        items in prop::collection::vec(storage_item(), 1..12),
        slots in initial_storage(),
        symbolic_start in any::<bool>(),
        revert in any::<bool>(),
        tx in tx(),
    ) {
        let code = assemble_storage(&items, revert);
        let mut pool = ExprPool::new();
        // setUp's concrete execution would have computed these hashes in the pool.
        for (_, _, inputs) in &slots {
            for input in inputs {
                pool.keccak_bytes(input);
            }
        }
        let initial: BTreeMap<U256, U256> =
            slots.iter().map(|&(slot, value, _)| (slot, value)).collect();
        let env = Env {
            calldata: Calldata::Symbolic { max_size: MemSize::new(1 << 16) },
            storage: if symbolic_start {
                InitialStorage::Symbolic
            } else {
                InitialStorage::Concrete(initial.clone())
            },
            ..env(&tx)
        };
        let config = Config {
            branch_budget: Budget { repairs: 4, ..Budget::default() },
            ..config()
        };
        let exploration = explore(&mut pool, &Program::decode(&code), &env, &config);
        let Ok(Evm2Run { halt: theirs, storage: their_storage, .. }) =
            evm2_run(&code, &tx, &initial, &[], TX_GAS)
        else {
            return Err(TestCaseError::reject("evm2 ran out of gas"));
        };
        // Every variable is in a constraint, the return data or a stored value.
        let mut roots = Vec::new();
        for path in &exploration.paths {
            roots.extend_from_slice(path.state.constraints());
            if let Outcome::Halted(Halt::Return(ReturnData::Bytes(data)) | Halt::Revert(ReturnData::Bytes(data))) = &path.outcome {
                roots.extend(data.iter().filter_map(|byte| match byte {
                    Byte::Symbolic(id) => Some(*id),
                    Byte::Concrete(_) => None,
                }));
            }
            for key in path.state.storage(TARGET).unwrap().written_keys() {
                let value = path.state.storage(TARGET).unwrap().load(&mut pool, key, &mut ouroboros_evm::alias::NoFacts).unwrap();
                for word in [key, value] {
                    if let Word::Symbolic(id) = word {
                        roots.push(id);
                    }
                }
            }
        }
        if symbolic_start {
            for key in initial.keys().chain(their_storage.keys()) {
                for path in &exploration.paths {
                    if let Word::Symbolic(id) = path.state.storage(TARGET).unwrap().load(&mut pool, Word::Concrete(*key), &mut ouroboros_evm::alias::NoFacts).unwrap() {
                        roots.push(id);
                    }
                }
            }
        }
        let model = inputs_model(&pool, &roots, &tx.calldata, &initial);
        let mut evaluator = Evaluator::new(&pool, &model);
        let holding: Vec<_> = exploration
            .paths
            .iter()
            .filter(|path| {
                path.state.constraints()
                    .iter()
                    .all(|&constraint| evaluator.eval(constraint) == ExprValue::Bool(true))
            })
            .collect();
        prop_assert_eq!(holding.len(), 1, "paths holding for the calldata");
        let path = holding[0];
        let ours = match &path.outcome {
            Outcome::AssertionFailed { pc } => panic!("an assertion failed at {pc:?} with no cheats"),
            Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
            Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => Halt::Return(
                data.iter().map(|&byte| Byte::Concrete(byte_value(&mut evaluator, byte))).collect::<Vec<_>>().into(),
            ),
            Outcome::Halted(Halt::Revert(ReturnData::Bytes(data))) => Halt::Revert(
                data.iter().map(|&byte| Byte::Concrete(byte_value(&mut evaluator, byte))).collect::<Vec<_>>().into(),
            ),
            Outcome::Halted(halt) => halt.clone(),
            Outcome::Stuck(stuck) => panic!("stuck: {stuck:?}"),
        };
        prop_assert_eq!(&ours, &theirs, "code {}", alloy_primitives::hex::encode(&code));
        let mut keys: Vec<U256> = path.state.storage(TARGET).unwrap()
            .written_keys()
            .into_iter()
            .map(|key| word_value(&mut evaluator, key))
            .collect();
        keys.extend(initial.keys().chain(their_storage.keys()));
        drop(evaluator);
        let values: Vec<Word> = keys
            .iter()
            .map(|&key| path.state.storage(TARGET).unwrap().load(&mut pool, Word::Concrete(key), &mut ouroboros_evm::alias::NoFacts).unwrap())
            .collect();
        let mut evaluator = Evaluator::new(&pool, &model);
        for (key, value) in keys.into_iter().zip(values) {
            let expected = their_storage.get(&key).copied().unwrap_or(U256::ZERO);
            prop_assert_eq!(
                word_value(&mut evaluator, value),
                expected,
                "slot {} of code {}",
                key,
                alloy_primitives::hex::encode(&code)
            );
        }
    }
}

/// The gas each call in [`caller_code`] forwards: more than a generated callee can spend,
/// so it never runs out where the engine succeeds, and few enough that a callee halting
/// exceptionally, which burns all of it in evm2, leaves the next call enough.
const CALL_GAS: u32 = 3_000_000;

/// A call the target makes to [`CALLEE`]: the opcode, the value `CALL` and `CALLCODE`
/// send, and where the return data goes.
#[derive(Clone, Debug)]
struct CallSite {
    op: u8,
    value: u8,
    ret_offset: u16,
    ret_size: u16,
}

fn call_site() -> impl Strategy<Value = CallSite> {
    (
        prop::sample::select(&[0xf1u8, 0xf2, 0xf4, 0xfa][..]),
        prop_oneof![2 => Just(0u8), 1 => any::<u8>()],
        0u16..0x100,
        prop_oneof![Just(0u16), 0u16..0x40],
    )
        .prop_map(|(op, value, ret_offset, ret_size)| CallSite {
            op,
            value,
            ret_offset,
            ret_size,
        })
}

/// Callee code: generated items with storage and transient storage access, which shows
/// whose storage a call uses and what a failed call rolls back.
fn callee_item() -> impl Strategy<Value = Item> {
    let key = 0u16..4;
    prop_oneof![
        12 => item(),
        1 => key.clone().prop_map(|key| Item::Mem(0x54, vec![key])),
        1 => (key.clone(), any::<u16>()).prop_map(|(key, value)| Item::Mem(0x55, vec![key, value])),
        1 => key.clone().prop_map(|key| Item::Mem(0x5c, vec![key])),
        1 => (key, any::<u16>()).prop_map(|(key, value)| Item::Mem(0x5d, vec![key, value])),
        1 => Just(Item::Op(0x3d)),
    ]
}

/// Code that passes its calldata to [`CALLEE`] at each call site, with [`CALL_GAS`], then
/// returns its memory: the calldata, what each call copied back, each call's success at
/// 0x200 onwards, its own balance at 0x2a0, and the last call's return data size at 0x2c0
/// and its data from 0x2e0.
fn caller_code(sites: &[CallSite]) -> Vec<u8> {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37];
    for (i, site) in (0u16..).zip(sites) {
        code.extend(push2(site.ret_size));
        code.extend(push2(site.ret_offset));
        // CALLDATASIZE PUSH0: the arguments.
        code.extend([0x36, 0x5f]);
        if matches!(site.op, 0xf1 | 0xf2) {
            code.extend([0x60, site.value]);
        }
        code.push(0x73);
        code.extend_from_slice(CALLEE.as_slice());
        code.push(0x62);
        code.extend_from_slice(&CALL_GAS.to_be_bytes()[1..]);
        code.push(site.op);
        code.extend(push2(0x200 + 0x20 * i));
        code.push(0x52);
    }
    // SELFBALANCE PUSH2 0x2a0 MSTORE
    code.extend([0x47, 0x61, 0x02, 0xa0, 0x52]);
    // RETURNDATASIZE PUSH2 0x2c0 MSTORE
    code.extend([0x3d, 0x61, 0x02, 0xc0, 0x52]);
    // RETURNDATASIZE PUSH0 PUSH2 0x2e0 RETURNDATACOPY
    code.extend([0x3d, 0x5f, 0x61, 0x02, 0xe0, 0x3e]);
    // RETURNDATASIZE PUSH2 0x2e0 ADD PUSH0 RETURN
    code.extend([0x3d, 0x61, 0x02, 0xe0, 0x01, 0x5f, 0xf3]);
    code
}

/// An account's nonzero storage, every key and value concrete.
fn concrete_storage(pool: &mut ExprPool, storage: Option<&Storage>) -> BTreeMap<U256, U256> {
    let mut out = BTreeMap::new();
    let Some(storage) = storage else {
        return out;
    };
    for key in storage.written_keys() {
        let value = storage
            .load(pool, key, &mut ouroboros_evm::alias::NoFacts)
            .unwrap()
            .concrete()
            .unwrap();
        if !value.is_zero() {
            out.insert(key.concrete().unwrap(), value);
        }
    }
    out
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// The target calls a generated callee with each kind of call: their halts, return
    /// data, storage and logs match evm2's.
    #[test]
    fn calls_match_evm2(
        sites in prop::collection::vec(call_site(), 1..=3),
        prelude in prop::collection::vec(word(), 0..24),
        items in prop::collection::vec(callee_item(), 1..60),
        tx in tx(),
    ) {
        let callee = assemble(&prelude, &items);
        prop_assume!(tx.caller != CALLEE);
        let code = caller_code(&sites);
        let mut env = env(&tx);
        env.accounts.insert(
            CALLEE,
            Account {
                code: callee.clone(),
                storage: InitialStorage::Concrete(BTreeMap::new()),
                balance: Input::Concrete(U256::ZERO),
                nonce: 0,
            },
        );
        let mut pool = ExprPool::new();
        let exploration = explore(&mut pool, &Program::decode(&code), &env, &config());
        let [path] = exploration.paths.as_slice() else {
            panic!("a concrete run forked");
        };
        let ours = match &path.outcome {
            Outcome::AssertionFailed { pc } => panic!("an assertion failed at {pc:?} with no cheats"),
            Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
            Outcome::Halted(Halt::MemoryLimit) => return Err(TestCaseError::reject("memory limit")),
            Outcome::Halted(halt) => comparable(halt.clone()),
            Outcome::Stuck(stuck) => {
                prop_assert_eq!(&stuck.reason, &StuckReason::StepLimit, "stuck at {:?}", stuck.pc);
                return Err(TestCaseError::reject("step limit"));
            }
        };
        let Ok(theirs) = evm2_run(&code, &tx, &BTreeMap::new(), &callee, TX_GAS) else {
            return Err(TestCaseError::reject("evm2 ran out of gas"));
        };
        let context = format!(
            "caller {} callee {}",
            alloy_primitives::hex::encode(&code),
            alloy_primitives::hex::encode(&callee)
        );
        prop_assert_eq!(&ours, &theirs.halt, "{}", context);
        prop_assert_eq!(concrete_logs(&path.logs), theirs.logs, "{}", context);
        prop_assert_eq!(
            concrete_storage(&mut pool, path.state.storage(TARGET)),
            theirs.storage,
            "{}",
            context
        );
        prop_assert_eq!(
            concrete_storage(&mut pool, path.state.storage(CALLEE)),
            theirs.callee_storage,
            "{}",
            context
        );
    }
}

/// A `CREATE`, or a `CREATE2` with a salt, from one of two initcodes, sending a value.
#[derive(Clone, Debug)]
struct CreateSite {
    initcode: usize,
    salt: Option<u8>,
    value: u8,
}

fn create_site() -> impl Strategy<Value = CreateSite> {
    (
        0usize..2,
        prop::option::of(0u8..2),
        prop_oneof![2 => Just(0u8), 1 => any::<u8>()],
    )
        .prop_map(|(initcode, salt, value)| CreateSite {
            initcode,
            salt,
            value,
        })
}

/// Generated initcode, which returns its memory; with `ef_first`, memory starts with 0xef,
/// which EIP-3541 forbids as code.
fn initcode() -> impl Strategy<Value = Vec<u8>> {
    (
        prop::collection::vec(word(), 0..24),
        prop::collection::vec(callee_item(), 1..60),
        prop::bool::weighted(0.2),
    )
        .prop_map(|(prelude, items, ef_first)| {
            let mut code = assemble(&prelude, &items);
            if ef_first {
                // PUSH1 0xef PUSH0 MSTORE8, before the ending's MSIZE PUSH0 RETURN.
                let at = code.len() - 3;
                code.splice(at..at, [0x60, 0xef, 0x5f, 0x53]);
            }
            code
        })
}

/// Gas for [`creates_match_evm2`]. A `CREATE` forwards all but 1/64 of the gas left, and
/// initcode that halts exceptionally burns it, so later creates need the 1/64 to be
/// plenty. Memory past [`CREATE_MEMORY_LIMIT`] is more than this can pay for.
const CREATE_TX_GAS: u64 = 1 << 28;

/// About 12 MB is all [`CREATE_TX_GAS`] pays for, so evm2 never fails on memory first.
const CREATE_MEMORY_LIMIT: usize = 1 << 24;

/// Where [`creator_code`] copies the initcode to.
const INITCODE_AT: u16 = 0x800;

/// Code that creates from the site's initcode, among its own last bytes, at each site, then
/// returns its
/// memory from 0x400 to 0x800: each created address from 0x400, then for the last one
/// its code size at 0x480, code hash at 0x4a0 and balance at 0x4c0, the create's return
/// data size at 0x4e0, 64 bytes a call to it returns at 0x500, that call's success at
/// 0x540, the creator's balance at 0x560, and the create's return data from 0x600.
fn creator_code(sites: &[CreateSite], initcodes: &[Vec<u8>; 2]) -> Vec<u8> {
    let assemble = |data_at: u16| {
        let mut code = Vec::new();
        for (i, site) in (0u16..).zip(sites) {
            let len = u16::try_from(initcodes[site.initcode].len()).unwrap();
            let data_at = if site.initcode == 0 {
                data_at
            } else {
                data_at + u16::try_from(initcodes[0].len()).unwrap()
            };
            // PUSH2 len PUSH2 data_at PUSH2 INITCODE_AT CODECOPY
            code.extend(push2(len));
            code.extend(push2(data_at));
            code.extend(push2(INITCODE_AT));
            code.push(0x39);
            if let Some(salt) = site.salt {
                code.extend([0x60, salt]);
            }
            // PUSH2 len PUSH2 INITCODE_AT PUSH1 value CREATE(2)
            code.extend(push2(len));
            code.extend(push2(INITCODE_AT));
            code.extend([
                0x60,
                site.value,
                if site.salt.is_some() { 0xf5 } else { 0xf0 },
            ]);
            // DUP1 PUSH2 at MSTORE
            code.push(0x80);
            code.extend(push2(0x400 + 0x20 * i));
            code.push(0x52);
        }
        // DUP1 EXTCODESIZE, DUP1 EXTCODEHASH, DUP1 BALANCE, each stored.
        for (op, at) in [(0x3b, 0x480u16), (0x3f, 0x4a0), (0x31, 0x4c0)] {
            code.extend([0x80, op]);
            code.extend(push2(at));
            code.push(0x52);
        }
        // RETURNDATASIZE PUSH2 0x4e0 MSTORE
        code.extend([0x3d, 0x61, 0x04, 0xe0, 0x52]);
        // RETURNDATASIZE PUSH0 PUSH2 0x600 RETURNDATACOPY
        code.extend([0x3d, 0x5f, 0x61, 0x06, 0x00, 0x3e]);
        // PUSH1 0x40 PUSH2 0x500 PUSH0 PUSH0 PUSH0 DUP6 PUSH3 CALL_GAS CALL
        code.extend([0x60, 0x40, 0x61, 0x05, 0x00, 0x5f, 0x5f, 0x5f, 0x85, 0x62]);
        code.extend_from_slice(&CALL_GAS.to_be_bytes()[1..]);
        code.push(0xf1);
        // PUSH2 0x540 MSTORE SELFBALANCE PUSH2 0x560 MSTORE
        code.extend([0x61, 0x05, 0x40, 0x52, 0x47, 0x61, 0x05, 0x60, 0x52]);
        // PUSH2 0x400 DUP1 RETURN
        code.extend([0x61, 0x04, 0x00, 0x80, 0xf3]);
        code
    };
    let data_at = u16::try_from(assemble(0).len()).unwrap();
    let mut code = assemble(data_at);
    for initcode in initcodes {
        code.extend_from_slice(initcode);
    }
    code
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// The target creates from generated initcode once or twice: the addresses, deployed
    /// code, balances, storage and logs match evm2's.
    #[test]
    fn creates_match_evm2(
        sites in prop::collection::vec(create_site(), 1..=2),
        initcodes in [initcode(), initcode()],
        tx in tx(),
    ) {
        let code = creator_code(&sites, &initcodes);
        let tx = Tx {
            gas_limit: tx.gas_limit.max(CREATE_TX_GAS),
            ..tx
        };
        let env = env_with_gas(&tx, CREATE_TX_GAS);
        let config = Config {
            memory_limit: MemSize::new(CREATE_MEMORY_LIMIT),
            ..config()
        };
        let mut pool = ExprPool::new();
        let exploration = explore(&mut pool, &Program::decode(&code), &env, &config);
        // The deployed code is whatever memory the initcode returned, so running it can
        // fork on GAS or reach an instruction the engine doesn't run.
        let [path] = exploration.paths.as_slice() else {
            return Err(TestCaseError::reject("forked"));
        };
        let ours = match &path.outcome {
            Outcome::AssertionFailed { pc } => panic!("an assertion failed at {pc:?} with no cheats"),
            Outcome::AssumedAway => panic!("an assume excluded a side with no cheats"),
            Outcome::Halted(Halt::MemoryLimit) => return Err(TestCaseError::reject("memory limit")),
            Outcome::Halted(halt) => comparable(halt.clone()),
            Outcome::Stuck(_) => return Err(TestCaseError::reject("stuck")),
        };
        let Ok(theirs) = evm2_run(&code, &tx, &BTreeMap::new(), &[], CREATE_TX_GAS) else {
            return Err(TestCaseError::reject("evm2 ran out of gas"));
        };
        let context = format!("code {}", alloy_primitives::hex::encode(&code));
        prop_assert_eq!(&ours, &theirs.halt, "{}", context);
        prop_assert_eq!(concrete_logs(&path.logs), theirs.logs, "{}", context);
        let mut our_storage = BTreeMap::new();
        for (address, storage) in path.state.storages() {
            let slots = concrete_storage(&mut pool, Some(storage));
            if !slots.is_empty() {
                our_storage.insert(address, slots);
            }
        }
        prop_assert_eq!(our_storage, theirs.all_storage, "{}", context);
    }
}

/// A block number around the edges of `BLOCKHASH`'s window of 256 blocks before
/// `number`, or anywhere. Block numbers stay below 2^63, as on any real chain.
fn requested(number: u64) -> impl Strategy<Value = U256> {
    prop_oneof![
        prop_oneof![Just(256u64), Just(257), 0u64..=258]
            .prop_map(move |back| U256::from(number.saturating_sub(back))),
        (0u64..=2).prop_map(move |ahead| U256::from(number + ahead)),
        any::<u64>().prop_map(U256::from),
        word(),
    ]
}

fn block_number() -> impl Strategy<Value = u64> {
    prop_oneof![0u64..300, (0u64..=i64::MAX as u64)]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    /// `BLOCKHASH` of a pushed number and of a calldata word: under a model giving
    /// `blockhash(n)` evm2's hash for the number asked, the engine returns what evm2
    /// returns, and zero outside the window without building an expression.
    #[test]
    fn block_hashes_match_evm2(
        (number, asked) in block_number().prop_flat_map(|number| (Just(number), requested(number))),
        tx in tx(),
    ) {
        let tx = Tx {
            number: U256::from(number),
            calldata: asked.to_be_bytes::<32>().to_vec(),
            ..tx
        };
        // BLOCKHASH, stored and returned.
        let tail = [0x40, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];
        let pushed: Vec<u8> = push_bytes(asked).into_iter().chain(tail).collect();
        let loaded: Vec<u8> = [0x5f, 0x35].into_iter().chain(tail).collect();
        let in_window = asked < tx.number && tx.number - asked <= U256::from(256u16);
        for (code, calldata, concrete) in [
            (&pushed, Calldata::Concrete(tx.calldata.clone()), true),
            (&loaded, Calldata::Symbolic { max_size: MemSize::new(32) }, false),
        ] {
            let mut pool = ExprPool::new();
            let env = Env { calldata, ..env(&tx) };
            let exploration = explore(&mut pool, &Program::decode(code), &env, &config());
            let [path] = exploration.paths.as_slice() else {
                panic!("{} paths", exploration.paths.len());
            };
            let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &path.outcome else {
                panic!("{:?}", path.outcome);
            };
            if concrete && !in_window {
                prop_assert!(data.iter().all(|byte| matches!(byte, Byte::Concrete(0))));
            }
            let roots: Vec<ExprId> = data
                .iter()
                .filter_map(|byte| match byte {
                    Byte::Symbolic(id) => Some(*id),
                    Byte::Concrete(_) => None,
                })
                .collect();
            let mut model = inputs_model(&pool, &roots, &tx.calldata, &BTreeMap::new());
            let fun = pool
                .declare_fun("blockhash", vec![ouroboros_expr::Sort::BitVec(Width::WORD)], ouroboros_expr::Sort::BitVec(Width::WORD))
                .unwrap();
            if let Ok(asked) = u64::try_from(asked) {
                let hash = alloy_primitives::keccak256(asked.to_string().as_bytes());
                model
                    .define(&pool, fun, vec![ExprValue::word(U256::from(asked))], ExprValue::word(hash.into()))
                    .unwrap();
            }
            let mut evaluator = Evaluator::new(&pool, &model);
            let ours = Halt::Return(
                data.iter().map(|&byte| Byte::Concrete(byte_value(&mut evaluator, byte))).collect::<Vec<_>>().into(),
            );
            prop_assert_eq!(
                Some(ours),
                evm2_halt(code, &tx).ok(),
                "asked {} in block {}",
                asked,
                number
            );
        }
    }
}

/// A transaction that changes nothing the size tests look at.
fn plain_tx() -> Tx {
    Tx {
        caller: address!("0x3000000000000000000000000000000000000003"),
        value: U256::ZERO,
        calldata: Vec::new(),
        gas_price: 0,
        coinbase: Address::ZERO,
        timestamp: U256::from(1u8),
        number: U256::from(1u8),
        prevrandao: B256::ZERO,
        gas_limit: TX_GAS,
        chain_id: 1,
        basefee: 0,
    }
}

/// `code` run by the engine and by evm2 with the same code size limit: the engine's halt
/// and evm2's.
fn both_with_limit(code: &[u8], code_size_limit: Option<usize>) -> (Halt, Halt) {
    both_under(code, code_size_limit, Hardfork::Osaka)
}

/// [`both_with_limit`] under `hardfork`.
fn both_under(code: &[u8], code_size_limit: Option<usize>, hardfork: Hardfork) -> (Halt, Halt) {
    let tx = plain_tx();
    let engine_config = Config {
        code_size_limit: code_size_limit.unwrap_or_else(|| Config::default().code_size_limit),
        hardfork,
        ..config()
    };
    let exploration = explore(
        &mut ExprPool::new(),
        &Program::decode(code),
        &env(&tx),
        &engine_config,
    );
    let [path] = exploration.paths.as_slice() else {
        panic!("one path, got {:?}", exploration.paths);
    };
    let Outcome::Halted(ours) = path.outcome.clone() else {
        panic!("expected a halt, got {:?}", path.outcome);
    };
    let theirs = evm2_run_limited(
        code,
        &tx,
        &BTreeMap::new(),
        &[],
        TX_GAS,
        code_size_limit,
        hardfork,
    )
    .unwrap()
    .halt;
    (comparable(ours), theirs)
}

/// Each fork the engine runs.
const FORKS: [Hardfork; 7] = [
    Hardfork::Berlin,
    Hardfork::London,
    Hardfork::Paris,
    Hardfork::Shanghai,
    Hardfork::Cancun,
    Hardfork::Prague,
    Hardfork::Osaka,
];

/// Each byte is an instruction in the same forks as in evm2: after seven `PUSH1 0`s, so no
/// instruction lacks operands, it halts as `INVALID` does in both or in neither.
/// `SELFDESTRUCT`, in every fork, is left out: the engine doesn't run it.
#[test]
fn each_forks_instructions_are_evm2s() {
    let tx = plain_tx();
    for hardfork in FORKS {
        let engine_config = Config {
            hardfork,
            ..config()
        };
        for byte in 0..=0xfe {
            let mut code = [0x60, 0].repeat(7);
            code.push(byte);
            let exploration = explore(
                &mut ExprPool::new(),
                &Program::decode(&code),
                &env(&tx),
                &engine_config,
            );
            let ours = exploration
                .paths
                .iter()
                .any(|path| matches!(path.outcome, Outcome::Halted(Halt::InvalidOpcode(_))));
            let theirs =
                evm2_run_limited(&code, &tx, &BTreeMap::new(), &[], TX_GAS, None, hardfork)
                    .is_ok_and(|run| run.halt == Halt::InvalidOpcode(0));
            assert_eq!(ours, theirs, "{byte:#04x} under {hardfork:?}");
        }
    }
}

#[test]
fn each_forks_precompiles_are_evm2s() {
    for hardfork in FORKS {
        let ours: Vec<Address> = (0u16..0x200)
            .map(|index| Address::from_word(B256::from(U256::from(index))))
            .filter(|&address| hardfork.has_precompile(address))
            .collect();
        let mut theirs: Vec<Address> = Precompiles::<BaseEvmTypes>::base(spec_of(hardfork))
            .as_map()
            .addresses()
            .collect();
        theirs.sort();
        assert_eq!(ours, theirs, "{hardfork:?}");
    }
}

/// EIP-3860's limit on initcode holds from Shanghai only.
#[test]
fn the_initcode_limit_starts_at_shanghai_as_in_evm2() {
    let [_, a, b, c] = 0xc001u32.to_be_bytes();
    // PUSH3 size PUSH1 0 PUSH1 0 CREATE PUSH1 0 MSTORE PUSH1 32 PUSH1 0 RETURN, without
    // PUSH0, which forks before Shanghai don't have.
    let code = [
        0x62, a, b, c, 0x60, 0, 0x60, 0, 0xf0, 0x60, 0, 0x52, 0x60, 32, 0x60, 0, 0xf3,
    ];
    for fork in FORKS {
        let (ours, theirs) = both_under(&code, None, fork);
        assert_eq!(ours, theirs, "{fork:?}");
        assert_eq!(
            ours == Halt::InitCodeSizeLimit,
            fork >= Hardfork::Shanghai,
            "{fork:?}"
        );
    }
}

/// A `CREATE` whose initcode returns `size` zero bytes, then returns what `CREATE` pushed.
fn create_deploying(size: u32) -> Vec<u8> {
    let [_, a, b, c] = size.to_be_bytes();
    // PUSH3 size PUSH0 RETURN, left in the low bytes of memory word 0.
    let initcode = [0x62, a, b, c, 0x5f, 0xf3];
    let mut code = vec![0x65];
    code.extend(initcode);
    // PUSH0 MSTORE PUSH1 6 PUSH1 26 PUSH0 CREATE PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend([
        0x5f, 0x52, 0x60, 6, 0x60, 26, 0x5f, 0xf0, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3,
    ]);
    code
}

/// A `CREATE` of `size` zero bytes of initcode, then returns what `CREATE` pushed.
fn create_of_initcode(size: u32) -> Vec<u8> {
    let [_, a, b, c] = size.to_be_bytes();
    // PUSH3 size PUSH0 PUSH0 CREATE PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    vec![
        0x62, a, b, c, 0x5f, 0x5f, 0xf0, 0x5f, 0x52, 0x60, 32, 0x5f, 0xf3,
    ]
}

#[test]
fn code_size_limits_match_evm2() {
    // EIP-170's limit (no limit set), a smaller one, and one past EIP-170's.
    for (limit, size) in [(None, 0x6000), (Some(0x100), 0x100), (Some(0x7000), 0x7000)] {
        for size in [size, size + 1] {
            let (ours, theirs) = both_with_limit(&create_deploying(size), limit);
            assert_eq!(ours, theirs, "deploying {size:#x} bytes under {limit:?}");
        }
    }
}

#[test]
fn initcode_size_limits_match_evm2() {
    for (limit, size) in [(None, 0xc000), (Some(0x100), 0x200), (Some(0x7000), 0xe000)] {
        for size in [size, size + 1] {
            let (ours, theirs) = both_with_limit(&create_of_initcode(size), limit);
            assert_eq!(ours, theirs, "initcode of {size:#x} bytes under {limit:?}");
        }
    }
}

/// EIP-3860's limit counts symbolic initcode bytes as it counts concrete ones.
#[test]
fn initcode_with_symbolic_bytes_at_the_size_limit_matches_evm2() {
    for size in [0xc000u32, 0xc001] {
        // PUSH7 (CODESIZE PUSH0 MSTORE PUSH1 32 PUSH0 REVERT) PUSH0 MSTORE: the constructor
        // at memory 25.
        let mut code = vec![0x66, 0x38, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xfd, 0x5f, 0x52];
        // PUSH1 64 PUSH0 PUSH3 dest CALLDATACOPY: 64 bytes of calldata ending the initcode.
        let [_, d1, d2, d3] = (25 + size - 64).to_be_bytes();
        code.extend([0x60, 0x40, 0x5f, 0x62, d1, d2, d3, 0x37]);
        // PUSH3 size PUSH1 25 PUSH0 CREATE POP, then return the return data.
        let [_, s1, s2, s3] = size.to_be_bytes();
        code.extend([0x62, s1, s2, s3, 0x60, 25, 0x5f, 0xf0, 0x50]);
        code.extend([0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xf3]);
        let tx = Tx {
            calldata: (1..=64).collect(),
            ..plain_tx()
        };
        symbolic_matches_evm2(&code, &tx).unwrap();
    }
}

/// Stores `words` from offset 0 and a marker at `0x80`, calls `ecrecover` on the first
/// `in_size` bytes with `0x80..0xa0` as its output, and returns that output, the return
/// data's size and the call's result.
fn ecrecover_code(words: [U256; 4], in_size: u8) -> Vec<u8> {
    let mut code = Vec::new();
    for (index, word) in words.into_iter().enumerate() {
        code.push(0x7f);
        code.extend(word.to_be_bytes::<32>());
        code.extend([0x60, u8::try_from(index * 32).unwrap(), 0x52]);
    }
    code.push(0x7f);
    code.extend([0xaa; 32]);
    code.extend([0x60, 0x80, 0x52]);
    // STATICCALL(0x100000, 1, 0, in_size, 0x80, 0x20)
    code.extend([0x60, 0x20, 0x60, 0x80, 0x60, in_size, 0x5f, 0x60, 0x01]);
    code.extend([0x62, 0x10, 0x00, 0x00, 0xfa]);
    // MSTORE(0xc0, result), MSTORE(0xa0, RETURNDATASIZE), RETURN(0x80, 0x60)
    code.extend([
        0x60, 0xc0, 0x52, 0x3d, 0x60, 0xa0, 0x52, 0x60, 0x60, 0x60, 0x80, 0xf3,
    ]);
    code
}

fn fixed_tx() -> Tx {
    Tx {
        caller: Address::with_last_byte(0xca),
        value: U256::ZERO,
        calldata: Vec::new(),
        gas_price: 0,
        coinbase: Address::ZERO,
        timestamp: U256::from(1u8),
        number: U256::from(1u8),
        prevrandao: B256::ZERO,
        gas_limit: TX_GAS,
        chain_id: 1,
        basefee: 0,
    }
}

/// `ecrecover` on `words` in the engine and in evm2.
fn ecrecover_both(words: [U256; 4], in_size: u8) -> (Halt, Halt) {
    let code = ecrecover_code(words, in_size);
    let mut pool = ExprPool::new();
    let exploration = explore(
        &mut pool,
        &Program::decode(&code),
        &env(&fixed_tx()),
        &config(),
    );
    assert_eq!(exploration.paths.len(), 1);
    let path = exploration.paths.into_iter().next().unwrap();
    let Outcome::Halted(ours) = path.outcome else {
        panic!("{:?}", path.outcome);
    };
    let theirs = evm2_run(&code, &fixed_tx(), &BTreeMap::new(), &[], TX_GAS).unwrap();
    (comparable(ours), theirs.halt)
}

#[test]
fn ecrecover_matches_evm2_on_valid_and_invalid_signatures() {
    let n = ouroboros_expr::crypto::SECP256K1_ORDER;
    let digest = U256::from_be_bytes(alloy_primitives::keccak256("digest").0);
    let signed = ouroboros_expr::crypto::sign(U256::from(0x42u8), digest).unwrap();
    let (v, r, s) = (signed.v, signed.r, signed.s);
    let twin = U256::from(55u8) - v;
    let cases = [
        ([digest, v, r, s], 128),
        ([digest, twin, r, n - s], 128),
        ([digest, twin, r, s], 128),
        ([digest, U256::from(26u8), r, s], 128),
        ([digest, U256::from(29u8), r, s], 128),
        ([digest, v + (U256::from(1u8) << 8usize), r, s], 128),
        ([digest, v, U256::ZERO, s], 128),
        ([digest, v, r, n], 128),
        // Too short: `s` reads as zero.
        ([digest, v, r, s], 96),
    ];
    for (words, in_size) in cases {
        let (ours, theirs) = ecrecover_both(words, in_size);
        assert_eq!(ours, theirs, "{words:?} {in_size}");
    }
    // The valid one returned the signer, the invalid ones left the marker.
    let (Halt::Return(ReturnData::Bytes(valid)), _) = ecrecover_both([digest, v, r, s], 128) else {
        panic!("returns");
    };
    let signer = ouroboros_expr::crypto::address(U256::from(0x42u8)).unwrap();
    let expected: Vec<Byte> = signer
        .to_be_bytes::<32>()
        .into_iter()
        .map(Byte::Concrete)
        .collect();
    assert_eq!(valid.get(..32).unwrap(), expected.as_slice());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn ecrecover_matches_evm2_on_random_signatures(
        digest in word(),
        v in prop_oneof![Just(U256::from(27u8)), Just(U256::from(28u8)), word()],
        r in word(),
        s in word(),
    ) {
        let (ours, theirs) = ecrecover_both([digest, v, r, s], 128);
        prop_assert_eq!(ours, theirs);
    }
}

/// Code that sends 1 wei to `to`, then returns the call's result, its own balance and
/// `to`'s.
fn send_one_wei(to: Address) -> Vec<u8> {
    let mut push_to = vec![0x73];
    push_to.extend_from_slice(to.as_slice());
    // PUSH0 PUSH0 PUSH0 PUSH0 PUSH1 1 PUSH20 to GAS CALL PUSH0 MSTORE
    let mut code = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x01];
    code.extend(&push_to);
    code.extend([0x5a, 0xf1, 0x5f, 0x52]);
    // SELFBALANCE PUSH1 32 MSTORE, PUSH20 to BALANCE PUSH1 64 MSTORE, RETURN(0, 96)
    code.extend([0x47, 0x60, 0x20, 0x52]);
    code.extend(&push_to);
    code.extend([0x31, 0x60, 0x40, 0x52, 0x60, 0x60, 0x5f, 0xf3]);
    code
}

/// A transfer that overflows its receiver's balance saturates it, as evm2 and forge 1.10.1 do:
/// the call succeeds and the receiver holds `2^256 - 1`. (revm fails that call, having taken
/// the wei already.)
#[test]
fn a_transfer_that_overflows_its_receiver_saturates_as_in_evm2() {
    let rich = address!("0x3000000000000000000000000000000000000003");
    for held in [U256::MAX, U256::MAX - U256::from(1u8)] {
        let code = send_one_wei(rich);
        let tx = fixed_tx();
        let mut env = env(&tx);
        env.balance = Input::Concrete(U256::from(1u8));
        env.accounts.insert(
            rich,
            Account {
                code: Vec::new(),
                storage: InitialStorage::Concrete(BTreeMap::new()),
                balance: Input::Concrete(held),
                nonce: 0,
            },
        );
        let exploration = explore(
            &mut ExprPool::new(),
            &Program::decode(&code),
            &env,
            &config(),
        );
        let [path] = exploration.paths.as_slice() else {
            panic!("a concrete run forked");
        };
        let ours = comparable(match &path.outcome {
            Outcome::Halted(halt) => halt.clone(),
            other
            @ (Outcome::Stuck(_) | Outcome::AssertionFailed { .. } | Outcome::AssumedAway) => {
                panic!("{other:?}")
            }
        });

        let mut db = CacheDB::new(DbRef::new(Unset));
        db.insert_account_info(
            &TARGET,
            AccountInfo {
                balance: U256::from(1u8),
                ..with_code(&code)
            },
        );
        db.insert_account_info(
            &rich,
            AccountInfo {
                balance: held,
                ..AccountInfo::default()
            },
        );
        db.insert_account_info(
            &tx.caller,
            AccountInfo {
                balance: CALLER_BALANCE,
                ..AccountInfo::default()
            },
        );
        let mut evm = evm2_for(&tx, db, None, Hardfork::Osaka);
        let result = evm.transact(&request(&tx, TX_GAS)).unwrap().commit();
        // The call's result, the payer's balance and the receiver's.
        let expected: Vec<u8> = [U256::from(1u8), U256::ZERO, U256::MAX]
            .iter()
            .flat_map(U256::to_be_bytes::<32>)
            .collect();
        assert_eq!(
            ours,
            Halt::Return(concrete(&expected).into()),
            "holding {held}"
        );
        assert_eq!(result.stop, InstrStop::Return, "holding {held}");
        assert_eq!(result.output.to_vec(), expected, "holding {held}");
    }
}

#[test]
fn the_precompiles_are_evm2s_for_osaka() {
    let ours: Vec<Address> = ouroboros_evm::precompiles().collect();
    let mut theirs: Vec<Address> = Precompiles::<BaseEvmTypes>::base(SpecId::OSAKA)
        .as_map()
        .addresses()
        .collect();
    theirs.sort();
    assert_eq!(ours, theirs);
}

/// Stores `header`'s words, copies the first `size` bytes of calldata after them, calls
/// the precompile at `address` with both, and returns the call's result, the return
/// data's size and the return data.
fn precompile_code(address: u16, header: &[U256], size: u16) -> Vec<u8> {
    let mut code = Vec::new();
    for (index, word) in (0u16..).zip(header) {
        code.push(0x7f);
        code.extend(word.to_be_bytes::<32>());
        code.extend(push2(index * 32));
        code.push(0x52);
    }
    let start = u16::try_from(header.len() * 32).unwrap();
    // PUSH2 size PUSH0 PUSH2 start CALLDATACOPY
    code.extend(push2(size));
    code.push(0x5f);
    code.extend(push2(start));
    code.push(0x37);
    // STATICCALL(0xf00000, address, 0, start + size, 0, 0)
    code.extend([0x5f, 0x5f]);
    code.extend(push2(start + size));
    code.push(0x5f);
    code.extend(push2(address));
    code.extend([0x62, 0xf0, 0x00, 0x00, 0xfa]);
    // MSTORE(0x2000, result), MSTORE(0x2020, RETURNDATASIZE)
    code.extend([0x61, 0x20, 0x00, 0x52, 0x3d, 0x61, 0x20, 0x20, 0x52]);
    // RETURNDATACOPY(0x2040, 0, RETURNDATASIZE)
    code.extend([0x3d, 0x5f, 0x61, 0x20, 0x40, 0x3e]);
    // RETURN(0x2000, RETURNDATASIZE + 0x40)
    code.extend([0x3d, 0x60, 0x40, 0x01, 0x61, 0x20, 0x00, 0xf3]);
    code
}

/// A word for a bn254 coordinate or scalar: ones that make points on the curve (the
/// generator `(1, 2)` and the point at infinity) and edges of the field, or any word.
fn bn254_word() -> impl Strategy<Value = U256> {
    let p = U256::from_be_slice(&alloy_primitives::hex!(
        "30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47"
    ));
    prop_oneof![
        3 => prop::sample::select(vec![U256::ZERO, U256::from(1u8), U256::from(2u8)]),
        1 => prop::sample::select(vec![p - U256::from(1u8), p, p - U256::from(2u8)]),
        1 => word(),
    ]
}

/// A precompile's small address and an input for it: lengths it takes and lengths it
/// doesn't, bn254 points that are valid and ones that aren't, and `blake2f` inputs with
/// few rounds, so evm2 has the gas the engine doesn't count. `modexp`'s lengths come
/// first, as a header the code stores: the engine needs them concrete.
fn precompile_input() -> impl Strategy<Value = (u16, Vec<U256>, Vec<u8>)> {
    let bytes = |len: std::ops::Range<usize>| prop::collection::vec(any::<u8>(), len);
    let at_length = |address: u16, lengths: Vec<usize>| {
        prop::sample::select(lengths).prop_flat_map(move |len| {
            prop::collection::vec(any::<u8>(), len)
                .prop_map(move |input| (address, Vec::new(), input))
        })
    };
    let bn254 = |address: u16, words: usize| {
        prop::collection::vec(bn254_word(), words).prop_map(move |words| {
            let input = words.iter().flat_map(U256::to_be_bytes::<32>).collect();
            (address, Vec::new(), input)
        })
    };
    let blake2f = (0u8..12, bytes(208..209), 0u8..3).prop_map(|(rounds, middle, flag)| {
        let mut input = vec![0, 0, 0, rounds];
        input.extend(middle);
        input.push(flag);
        (9u16, Vec::new(), input)
    });
    let modexp =
        (0u8..40, 0u8..40, 0u8..40, bytes(0..120)).prop_map(|(base, exp, modulus, rest)| {
            let header = [base, exp, modulus].map(U256::from).to_vec();
            (5u16, header, rest)
        });
    let any_length = (
        prop::sample::select(vec![
            2u16, 3, 4, 6, 7, 8, 9, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf, 0x10, 0x11, 0x100,
        ]),
        bytes(0..300),
    )
        .prop_map(|(address, input)| (address, Vec::new(), input));
    prop_oneof![
        any_length,
        at_length(2, vec![0, 1, 32, 55, 64, 100]),
        at_length(3, vec![0, 32, 64, 100]),
        at_length(4, vec![0, 1, 32, 100]),
        modexp,
        bn254(6, 4),
        bn254(6, 3),
        bn254(7, 3),
        bn254(7, 2),
        at_length(8, vec![0, 192]),
        blake2f,
        at_length(0xa, vec![192]),
        at_length(0xb, vec![256]),
        at_length(0xc, vec![160]),
        at_length(0xd, vec![512]),
        at_length(0xe, vec![288]),
        at_length(0xf, vec![384]),
        at_length(0x10, vec![64]),
        at_length(0x11, vec![128]),
        at_length(0x100, vec![160]),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// A precompile called with concrete input, and with symbolic calldata on the path
    /// that holds for that input, returns what evm2's does.
    #[test]
    fn precompiles_match_evm2((address, header, input) in precompile_input()) {
        let size = u16::try_from(input.len()).unwrap();
        let code = precompile_code(address, &header, size);
        let tx = Tx {
            calldata: input,
            ..fixed_tx()
        };
        let mut pool = ExprPool::new();
        let exploration = explore(&mut pool, &Program::decode(&code), &env(&tx), &config());
        let [path] = exploration.paths.as_slice() else {
            panic!("{} paths with concrete input", exploration.paths.len());
        };
        let Outcome::Halted(ours) = path.outcome.clone() else {
            panic!("{:?}", path.outcome);
        };
        let theirs = evm2_halt(&code, &tx).unwrap();
        prop_assert_eq!(comparable(ours), theirs);
        symbolic_matches_evm2(&code, &tx)?;
    }
}
