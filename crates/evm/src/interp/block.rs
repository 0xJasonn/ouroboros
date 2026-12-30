//! forge's block cheats, as forge 1.8.5 runs them at Osaka, and `BLOCKHASH`'s values.
//!
//! `vm.setBlockhash` sets what `BLOCKHASH` gives a block, kept, as forge keeps it, outside
//! the world, so a frame that fails doesn't undo it.
//!
//! `vm.roll` to a later block also writes the hashes of the blocks it skips into the EIP-2935
//! history contract, as forge does from Prague on. Where the engine can't tell which blocks
//! those are, because a block number is symbolic, the contract's storage becomes an unknown
//! array instead: every value it could hold, so a PASS still holds, and a counterexample that
//! needs a wrong hash fails to replay.

use alloy_primitives::{Address, U256, address, hex};
use ouroboros_expr::{BinOp, ExprId, ExprPool};

use super::cheat::{Ret, arg, cheatcode_error, concrete_arg};
use super::{Exit, Machine, Next, Storage, StuckReason};
use crate::memory::Byte;
use crate::storage::InitialStorage;
use crate::word::{self, Word, well_sorted};

/// The EIP-2935 history contract, which forge's test world starts with.
pub const HISTORY: Address = address!("0x0000F90827F1C53a10cb7A02335B175320002935");

/// The history contract's code, as EIP-2935 deploys it.
pub const HISTORY_CODE: &[u8] = &hex!(
    "3373fffffffffffffffffffffffffffffffffffffffe14604657602036036042575f35600143038111604257611fff81430311604257611fff9006545f5260205ff35b5f5ffd5b5f35611fff60014303065500"
);

/// How many blocks the history contract keeps, and so how many slots it has.
pub const HISTORY_SERVE_WINDOW: u64 = 8191;

/// The blocks whose hashes `roll` from block `current` to `number` writes into the history
/// contract: those from the current one up to `number`, the last [`HISTORY_SERVE_WINDOW`] at
/// most, each at slot `block % HISTORY_SERVE_WINDOW`.
pub fn history_filled(current: U256, number: U256) -> impl Iterator<Item = U256> {
    let window = U256::from(HISTORY_SERVE_WINDOW);
    let first = current.max(number.saturating_sub(window));
    std::iter::successors((first < number).then_some(first), move |&block| {
        let next = block + U256::from(1u8);
        (next < number).then_some(next)
    })
}

/// A block cheat besides `warp`, `roll`, `setBlockhash` and the blob hashes'.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockCheat {
    Coinbase,
    /// `fee(uint256)`.
    Fee,
    ChainId,
    /// `prevrandao(bytes32)` or `prevrandao(uint256)`.
    Prevrandao,
    /// `difficulty(uint256)`, which forge rejects from Paris on.
    Difficulty,
    GetBlockNumber,
    GetBlockTimestamp,
}

impl BlockCheat {
    /// For a cheat whose argument must fit in 64 bits: its name and what forge's error says.
    pub fn limited(self) -> Option<(&'static str, &'static str)> {
        match self {
            Self::Fee => Some(("fee", "base fee must be less than 2^64")),
            Self::ChainId => Some(("chainId", "chain ID must be less than 2^64")),
            Self::Coinbase
            | Self::Prevrandao
            | Self::Difficulty
            | Self::GetBlockNumber
            | Self::GetBlockTimestamp => None,
        }
    }
}

/// When a cheat limited to 64 bits rejects its `args`: the argument is above `2^64 - 1`.
pub(super) fn too_large(pool: &mut ExprPool, args: &[Byte]) -> ExprId {
    let value = arg(pool, args, 0).expr(pool);
    let max = pool.word(U256::from(u64::MAX));
    well_sorted(pool.ult(max, value))
}

impl Machine {
    pub(super) fn block_cheat(
        &mut self,
        pool: &mut ExprPool,
        cheat: BlockCheat,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        if let Some((name, message)) = cheat.limited() {
            let rejected = too_large(pool, args);
            match self.decided(pool, rejected) {
                Some(true) => {
                    let data = cheatcode_error(&format!("vm.{name}: {message}"));
                    return self.cheat_return(pool, ret, data, false);
                }
                Some(false) => {}
                // The call split on it already.
                None => return Err(Exit::Stuck(StuckReason::SymbolicCheatArgument)),
            }
        }
        let value = arg(pool, args, 0);
        let returned = match cheat {
            BlockCheat::Coinbase => {
                self.block.coinbase = super::account::account_key(pool, value);
                None
            }
            BlockCheat::Fee => {
                self.block.basefee = value;
                None
            }
            BlockCheat::ChainId => {
                self.block.chainid = value;
                None
            }
            BlockCheat::Prevrandao => {
                self.block.prevrandao = value;
                None
            }
            BlockCheat::Difficulty => {
                let data = cheatcode_error(super::cheat::table::DIFFICULTY_AFTER_PARIS);
                return self.cheat_return(pool, ret, data, false);
            }
            BlockCheat::GetBlockNumber => Some(self.block.number),
            BlockCheat::GetBlockTimestamp => Some(self.block.timestamp),
        };
        let data = returned.map_or_else(Vec::new, |value| word::to_bytes(pool, value));
        self.cheat_return(pool, ret, data, true)
    }

    /// `setBlockhash(number, hash)` from `args`, or forge's error for a number it rejects.
    /// Within the history contract's window, its slot gets the hash too, which a failed
    /// frame does undo, as forge writes it through the journal.
    pub(super) fn set_block_hash(
        &mut self,
        pool: &mut ExprPool,
        args: &[Byte],
    ) -> Result<Option<&'static str>, Exit> {
        let number = concrete_arg(pool, args, 0)?;
        let Word::Concrete(current) = self.block.number else {
            return Err(Exit::Stuck(StuckReason::SymbolicCheatArgument));
        };
        let key = match super::cheat::table::set_blockhash_block(number, current) {
            Ok(key) => key,
            Err(message) => return Ok(Some(message)),
        };
        let hash = arg(pool, args, 1);
        self.block_hashes.insert(key, hash);
        let window = U256::from(HISTORY_SERVE_WINDOW);
        if self.has_history_code() && number < current && current - number <= window {
            self.world
                .storage
                .entry(HISTORY)
                .or_insert_with(Storage::zero)
                .store(Word::Concrete(number % window), hash);
        }
        Ok(None)
    }

    /// `BLOCKHASH(number)`: what `setBlockhash` gave the block if it did, while the block is
    /// one of the 256 before the current one; otherwise [`word::block_hash`].
    pub(super) fn block_hash(&self, pool: &mut ExprPool, number: Word) -> Word {
        let mut hash = word::block_hash(pool, self.block.number, number);
        for (&set, &value) in &self.block_hashes {
            let (current, wanted) = (self.block.number.expr(pool), number.expr(pool));
            let set = pool.word(U256::from(set));
            let same = well_sorted(pool.eq(wanted, set));
            let before = well_sorted(pool.ult(set, current));
            let back = well_sorted(pool.bin(BinOp::Sub, current, set));
            let most = pool.word(U256::from(256u16));
            let far = well_sorted(pool.ult(most, back));
            let near = well_sorted(pool.not(far));
            let in_range = well_sorted(pool.and(before, near));
            let cond = well_sorted(pool.and(same, in_range));
            let (value, other) = (value.expr(pool), hash.expr(pool));
            let id = well_sorted(pool.ite(cond, value, other));
            hash = Word::from_expr(pool, id);
        }
        hash
    }

    fn has_history_code(&self) -> bool {
        self.world
            .code
            .get(&HISTORY)
            .is_some_and(|program| program.code() == HISTORY_CODE)
    }

    /// Whether `roll(number)` moves to a later block, which fills the history contract, as
    /// a Bool; `None` if the history contract no longer holds the system code, so nothing
    /// is filled. A roll splits on it before its call pops its operands.
    pub(super) fn rolls_forward(&self, pool: &mut ExprPool, number: Word) -> Option<ExprId> {
        if !self.has_history_code() {
            return None;
        }
        let (current, number) = (self.block.number.expr(pool), number.expr(pool));
        Some(well_sorted(pool.ult(current, number)))
    }

    /// `roll(number)`: moves to block `number`, first filling the history contract with the
    /// hashes of the blocks from the current one up to it, the last 8191 at most.
    pub(super) fn roll(&mut self, pool: &mut ExprPool, number: Word) {
        let current = self.block.number;
        let Some(later) = self.rolls_forward(pool, number) else {
            self.block.number = number;
            return;
        };
        self.block.number = number;
        match (self.decided(pool, later), current, number) {
            (Some(false), _, _) => {}
            (Some(true), Word::Concrete(current), Word::Concrete(number)) => {
                let window = U256::from(HISTORY_SERVE_WINDOW);
                let storage = self
                    .world
                    .storage
                    .entry(HISTORY)
                    .or_insert_with(Storage::zero);
                for block in history_filled(current, number) {
                    // As forge, which reads the hash from its database.
                    let hash = u64::try_from(block)
                        .ok()
                        .and_then(|key| self.block_hashes.get(&key).copied())
                        .unwrap_or_else(|| Word::Concrete(word::known_block_hash(pool, block)));
                    storage.store(Word::Concrete(block % window), hash);
                }
            }
            (Some(true) | None, _, _) => {
                let storage = Storage::new(pool, &InitialStorage::Symbolic, "history");
                self.world.storage.insert(HISTORY, storage);
                self.history_unknown = true;
            }
        }
    }
}
