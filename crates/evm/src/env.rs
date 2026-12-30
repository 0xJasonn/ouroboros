//! What a transaction runs in: its sender, value and calldata, the block, the
//! contract's own address, and the other accounts it can call. Each input is either
//! pinned to a value or left symbolic.

use std::collections::BTreeMap;

use alloy_primitives::{Address, U256, address};
use ouroboros_expr::ExprId;

use crate::memory::{Byte, MemSize};
use crate::storage::InitialStorage;

/// An input that is either a fixed value or a fresh symbol for each run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input<T> {
    Concrete(T),
    Symbolic,
    /// A word the caller built, so it can name and constrain it: a variable for an address,
    /// zero-extended to a word.
    Given(ExprId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Calldata {
    Concrete(Vec<u8>),
    /// Bytes of a fixed length, any of them symbolic: an ABI encoding of symbolic
    /// arguments.
    Bytes(Vec<Byte>),
    /// Symbolic bytes with a symbolic size of at most `max_size`. Bytes past the size read
    /// as zero, whatever the array holds there.
    Symbolic {
        max_size: MemSize,
    },
    /// Symbolic bytes and size the caller made, a `Word -> Byte` array and a word, so it can
    /// read them back from a model. The caller bounds the size: nothing here does.
    Given {
        bytes: ExprId,
        size: ExprId,
    },
}

/// An account other than the transaction's target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    pub code: Vec<u8>,
    pub storage: InitialStorage,
    pub balance: Input<U256>,
    pub nonce: u64,
}

/// The defaults follow `hevm symbolic`: the caller, origin, value, timestamp, coinbase,
/// calldata and the contract's storage and balance are symbolic; other block values are Foundry's
/// defaults, as halmos uses them, but for the gas limit, which forge makes
/// [`GAS_LIMIT`](crate::forge_env::GAS_LIMIT).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Env {
    pub address: Address,
    pub caller: Input<Address>,
    pub origin: Input<Address>,
    pub callvalue: Input<U256>,
    pub calldata: Calldata,
    pub gasprice: U256,
    pub coinbase: Input<Address>,
    pub timestamp: Input<U256>,
    pub number: U256,
    pub prevrandao: U256,
    pub gaslimit: U256,
    pub chainid: U256,
    pub basefee: U256,
    pub blobbasefee: U256,
    /// The contract's storage before the run.
    pub storage: InitialStorage,
    /// The contract's balance during the run, the value sent already in it.
    pub balance: Input<U256>,
    /// The contract's nonce, which sets the address its `CREATE` makes.
    pub nonce: u64,
    /// Every other account that exists, even without code: `EXTCODEHASH` of one without code
    /// is the hash of no bytes, or zero if its nonce and balance are zero too. A call to an
    /// address that isn't here, or to an account without code, succeeds and returns nothing,
    /// unless a precompile or the cheats are there.
    pub accounts: BTreeMap<Address, Account>,
}

impl Default for Env {
    fn default() -> Self {
        Self {
            // Foundry's default test contract address.
            address: address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496"),
            caller: Input::Symbolic,
            origin: Input::Symbolic,
            callvalue: Input::Symbolic,
            calldata: Calldata::Symbolic {
                // hevm's default `--max-buf-size` is 2^24.
                max_size: MemSize::new(1 << 24),
            },
            gasprice: U256::ZERO,
            coinbase: Input::Symbolic,
            timestamp: Input::Symbolic,
            number: U256::from(1u8),
            prevrandao: U256::ZERO,
            gaslimit: U256::from(i64::MAX),
            chainid: U256::from(31337u16),
            basefee: U256::ZERO,
            // The minimum: no excess blob gas.
            blobbasefee: U256::from(1u8),
            storage: InitialStorage::Symbolic,
            balance: Input::Symbolic,
            // EIP-161: a contract starts with nonce 1.
            nonce: 1,
            accounts: BTreeMap::new(),
        }
    }
}
