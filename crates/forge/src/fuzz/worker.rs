//! What the symbolic worker (`descent`) keeps beside the campaign: the kept states its
//! descents may start from and the storages they have been in ([`Jobs`]), the hash inputs the
//! campaign's calls hashed ([`Preimages`]), and a state as the engine's environment
//! ([`env_of`]).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::hash::{DefaultHasher, Hash, Hasher};

use alloy_primitives::{Address, U256};
use ouroboros_concrete::{Block, State, Trace, Tree, World};
use ouroboros_evm::{Account, Calldata, Env, InitialStorage, Input};

/// The most kept states waiting for a descent: past it, the oldest leaves.
const MAX_WAITING: usize = 64;

/// A kept state a descent may start from, with its serial and its storage's key.
#[derive(Clone, Copy)]
struct Candidate {
    state: State,
    serial: u64,
    storage: u64,
}

/// The kept states descents start from, the rarest of those waiting first, as the campaign
/// weights the states it picks, and the storages descents have been in: each once, as
/// ItyFuzz's known states (`CmpFeedback::known_states`) and Foundry's worker trying again per
/// new storage. The keys are hashes: a collision only makes a descent pass up one state.
#[derive(Default)]
pub(super) struct Jobs {
    /// The storages a descent started from or went into, by key.
    asked: BTreeSet<u64>,
    /// The states kept since, the newest last, at most [`MAX_WAITING`].
    waiting: Vec<Candidate>,
}

impl Jobs {
    /// Offers `state`, just kept with `world`, unless a descent has been in its storage or a
    /// waiting state has it.
    pub(super) fn offer(&mut self, state: State, serial: u64, world: &World) {
        let storage = storage_key(world);
        if self.asked.contains(&storage) || self.waiting.iter().any(|c| c.storage == storage) {
            return;
        }
        if self.waiting.len() == MAX_WAITING {
            self.waiting.remove(0);
        }
        self.waiting.push(Candidate {
            state,
            serial,
            storage,
        });
    }

    /// How many states wait.
    pub(super) fn waiting(&self) -> usize {
        self.waiting.len()
    }

    /// The waiting state `tree` still holds that `rarity` ranks highest, the newest among
    /// equals, setUp's only once no other waits, with its serial; it leaves the waiting ones
    /// and its storage counts as asked.
    pub(super) fn next(
        &mut self,
        tree: &Tree,
        rarity: impl Fn(State) -> u32,
    ) -> Option<(State, u64)> {
        self.waiting.retain(|candidate| {
            tree.serial(candidate.state) == Some(candidate.serial)
                && !self.asked.contains(&candidate.storage)
        });
        let (at, _) = self
            .waiting
            .iter()
            .enumerate()
            .max_by_key(|&(at, candidate)| {
                (candidate.state != State::ROOT, rarity(candidate.state), at)
            })?;
        let candidate = self.waiting.remove(at);
        self.asked.insert(candidate.storage);
        Some((candidate.state, candidate.serial))
    }

    /// Counts `world`'s storage as one a descent went into: whether none had.
    pub(super) fn ask(&mut self, world: &World) -> bool {
        self.asked.insert(storage_key(world))
    }
}

/// A key of `world`'s storage that doesn't depend on the order its slots were written, zero
/// slots left out as absent.
pub(super) fn storage_key(world: &World) -> u64 {
    world
        .accounts
        .iter()
        .flat_map(|(address, account)| {
            account
                .storage
                .iter()
                .filter(|(_, value)| !value.is_zero())
                .map(move |slot| (address, slot))
        })
        .fold(0, |key, slot| {
            // A fixed-key hasher: the key is the same from run to run.
            let mut hasher = DefaultHasher::new();
            slot.hash(&mut hasher);
            key ^ hasher.finish()
        })
}

/// `world` and `block` as the engine's environment of a call to `target` from `sender` with
/// `value`: every account's code, storage, balance and nonce, and the block, all concrete; a
/// fork's account holds the slots read so far, and the engine fetches the rest.
pub(super) fn env_of(
    world: &World,
    block: &Block,
    (target, sender, value): (Address, Address, U256),
) -> Env {
    let storage = |account: &ouroboros_concrete::Account| {
        let slots = account
            .storage
            .iter()
            .map(|(&key, &value)| (key, value))
            .collect();
        // A fork's account holds only the slots read so far: the engine reads the rest
        // from the fork, as the concrete world does, not as zero.
        if account.storage.is_remote() {
            InitialStorage::Fork(slots)
        } else {
            InitialStorage::Concrete(slots)
        }
    };
    let mut accounts = BTreeMap::new();
    let mut own = None;
    for (&address, account) in &world.accounts {
        if address == target {
            own = Some(account);
            continue;
        }
        accounts.insert(
            address,
            Account {
                code: account.code.bytes().to_vec(),
                storage: storage(account),
                balance: Input::Concrete(account.balance),
                nonce: account.nonce,
            },
        );
    }
    Env {
        address: target,
        caller: Input::Concrete(sender),
        origin: Input::Concrete(sender),
        callvalue: Input::Concrete(value),
        calldata: Calldata::Concrete(Vec::new()),
        gasprice: U256::ZERO,
        coinbase: Input::Concrete(block.coinbase),
        timestamp: Input::Concrete(block.timestamp),
        number: block.number,
        prevrandao: block.prevrandao,
        gaslimit: block.gas_limit,
        chainid: block.chain_id,
        basefee: block.basefee,
        blobbasefee: block.blob_basefee,
        storage: own.map_or(InitialStorage::Concrete(BTreeMap::new()), storage),
        // The engine's balance is the contract's during the run, the value already in it.
        balance: Input::Concrete(
            own.map_or(U256::ZERO, |account| account.balance)
                .saturating_add(value),
        ),
        nonce: own.map_or(1, |account| account.nonce),
        accounts,
    }
}

/// The most hash inputs the campaign keeps for the engine's requests, the newest.
const MAX_PREIMAGES: usize = 16_384;

/// The inputs the campaign's calls hashed, each once, the newest [`MAX_PREIMAGES`]: the
/// samples of Keccak's values (Godefroid's uninterpreted function samples, PLDI 2011) a request
/// starts with, so that a symbolic hash may equal any hash the campaign computed, a mapping
/// entry's, a commitment's or a typed-data hash's, and nothing else.
#[derive(Default)]
pub(super) struct Preimages {
    seen: BTreeSet<Vec<u8>>,
    newest: VecDeque<Vec<u8>>,
}

impl Preimages {
    /// Learns the hash inputs `trace` recorded.
    pub(super) fn learn(&mut self, trace: &Trace) {
        let pairs = trace.pairs.iter().map(|pair| {
            let mut input = pair.key.to_be_bytes::<32>().to_vec();
            input.extend(pair.base.to_be_bytes::<32>());
            input
        });
        for input in pairs.chain(trace.inputs.iter().cloned()) {
            if self.seen.contains(&input) {
                continue;
            }
            if self.newest.len() == MAX_PREIMAGES
                && let Some(oldest) = self.newest.pop_front()
            {
                self.seen.remove(&oldest);
            }
            self.seen.insert(input.clone());
            self.newest.push_back(input);
        }
    }

    /// Every input kept, the oldest first.
    pub(super) fn all(&self) -> Vec<Vec<u8>> {
        self.newest.iter().cloned().collect()
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use ouroboros_concrete::{Code, Config, Interp};
    use ouroboros_evm::Hardfork;

    /// A world whose one account holds `value` at slot 0.
    fn holding(value: u64) -> World {
        let mut world = World::default();
        let mut account =
            ouroboros_concrete::Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)));
        account.storage.insert(U256::ZERO, U256::from(value));
        world.accounts.insert(Address::repeat_byte(1), account);
        world
    }

    /// setUp's state starts a descent only once no other kept state waits, however rare.
    #[test]
    fn setup_state_starts_a_descent_only_once_no_other_waits() {
        let interp = Interp::new(World::default(), Block::default(), Config::default(), ());
        let mut tree = Tree::new(&interp);
        let kept = tree.keep(&interp);
        let mut jobs = Jobs::default();
        jobs.offer(State::ROOT, tree.serial(State::ROOT).unwrap(), &holding(1));
        jobs.offer(kept, tree.serial(kept).unwrap(), &holding(2));
        let rarest_root = |state: State| u32::from(state == State::ROOT);
        assert_eq!(
            jobs.next(&tree, rarest_root).map(|(state, _)| state),
            Some(kept)
        );
        assert_eq!(
            jobs.next(&tree, rarest_root).map(|(state, _)| state),
            Some(State::ROOT)
        );
        assert_eq!(jobs.next(&tree, rarest_root), None);
    }

    /// A storage a descent went into starts no descent, waiting or offered later, and counts
    /// as new once.
    #[test]
    fn a_storage_a_descent_went_into_starts_none() {
        let interp = Interp::new(World::default(), Block::default(), Config::default(), ());
        let mut tree = Tree::new(&interp);
        let (a, b) = (tree.keep(&interp), tree.keep(&interp));
        let mut jobs = Jobs::default();
        jobs.offer(a, tree.serial(a).unwrap(), &holding(1));
        assert!(jobs.ask(&holding(1)));
        assert!(!jobs.ask(&holding(1)));
        jobs.offer(b, tree.serial(b).unwrap(), &holding(1));
        assert_eq!(jobs.next(&tree, |_| 0), None);
        jobs.offer(b, tree.serial(b).unwrap(), &holding(2));
        assert_eq!(jobs.next(&tree, |_| 0).map(|(state, _)| state), Some(b));
    }
}
