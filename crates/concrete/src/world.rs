//! The state transactions change, in flat maps with an undo journal: a snapshot is the
//! journal's length, and reverting to it undoes the changes made since, newest first.
//! Measured against persistent maps, whose first write after a snapshot copies the path to
//! the slot.
//!
//!
//! Warmth (EIP-2929) is a stamp: the number of the last transaction that touched an account or
//! slot, warm when it is the current one's, so nothing is cleared between transactions. Each
//! storage slot also keeps its value from when the transaction first touched it, which prices
//! `SSTORE` (EIP-2200), so a slot access is one lookup in its account's storage.
//!
//! A transaction owns a range of [`EPOCHS`] stamps, so that forge's `isolate` can make
//! everything cold again inside it: a later epoch, with only stamps from it warm. Each
//! transaction, and each isolated call, starts with an epoch of its own that is never warm: a
//! slot stamped with it is loaded, its original set, but cold, as forge 1.10.1's
//! `setArbitraryStorage` leaves the slots it writes.

use std::rc::Rc;
use std::sync::Arc;

use alloy_primitives::{Address, U256};
use indexmap::IndexMap;
use std::sync::atomic::{AtomicU64, Ordering};

use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};

use ouroboros_evm::Hardfork;
use ouroboros_fork::{FetchError, Fork};

use crate::Code;
use crate::code::heap;
use crate::word::{eq, is_zero};

/// The first stamp of the next transaction's range, so that every stamp an account or slot
/// carries when a transaction begins, in any world, is below that transaction's; 0 is never
/// one.
static TRANSACTIONS: AtomicU64 = AtomicU64::new(1);

/// The stamps each transaction owns: its own and the epochs forge's `isolate` starts in it. A
/// transaction with more epochs than this shares the last, which leaves warm what forge would
/// make cold; at 2^30 gas it would need over 10 million `STATICCALL`s first.
const EPOCHS: u64 = 1 << 24;

/// A storage slot, with what the current transaction needs of it.
#[derive(Clone, Copy, Debug)]
struct Slot {
    value: U256,
    /// The value when the stamped transaction first touched it.
    original: U256,
    stamp: u64,
}

/// An account's storage: its nonzero slots between transactions. During one it also holds the
/// zero slots that transaction touched. A fork's account is `remote`: a slot it doesn't hold
/// is read from the fork, so it keeps the slots that became zero.
#[derive(Clone, Debug, Default)]
pub struct Storage {
    slots: IndexMap<U256, Slot, FxBuildHasher>,
    remote: bool,
}

impl Storage {
    /// The storage of an account fetched from a fork, none of it fetched yet.
    pub fn remote() -> Self {
        Self {
            remote: true,
            ..Self::default()
        }
    }

    pub fn is_remote(&self) -> bool {
        self.remote
    }

    pub fn get(&self, key: &U256) -> Option<&U256> {
        self.slots.get(key).map(|slot| &slot.value)
    }

    /// Sets slot `key` to `value`, returning the old value.
    pub fn insert(&mut self, key: U256, value: U256) -> Option<U256> {
        let slot = Slot {
            value,
            original: value,
            stamp: 0,
        };
        self.slots.insert(key, slot).map(|old| old.value)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&U256, &U256)> {
        self.slots.iter().map(|(key, slot)| (key, &slot.value))
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// The bytes it holds on the heap, by capacity: each entry with its hash, and the index
    /// table's slot and control byte.
    pub fn heap_bytes(&self) -> usize {
        self.slots.capacity() * (size_of::<(usize, U256, Slot)>() + size_of::<usize>() + 1)
    }

    /// The slot at position `at`, as `iter` orders them: a random slot in constant time.
    pub fn get_index(&self, at: usize) -> Option<(&U256, &U256)> {
        self.slots
            .get_index(at)
            .map(|(key, slot)| (key, &slot.value))
    }
}

impl FromIterator<(U256, U256)> for Storage {
    fn from_iter<I: IntoIterator<Item = (U256, U256)>>(slots: I) -> Self {
        let mut storage = Self::default();
        for (key, value) in slots {
            storage.insert(key, value);
        }
        storage
    }
}

#[derive(Clone, Debug)]
pub struct Account {
    pub code: Rc<Code>,
    /// Nonzero slots only, between transactions.
    pub storage: Storage,
    pub balance: U256,
    pub nonce: u64,
}

impl Account {
    /// An account with `code` and nothing else.
    pub fn with_code(code: Rc<Code>) -> Self {
        Self {
            code,
            storage: Storage::default(),
            balance: U256::ZERO,
            nonce: 0,
        }
    }

    /// EIP-161: no code, nonce or balance.
    pub(crate) fn is_empty(&self) -> bool {
        self.code.bytes().is_empty() && self.nonce == 0 && is_zero(self.balance)
    }
}

/// One change, with what it replaced.
#[derive(Clone, Debug)]
enum Undo {
    /// The last account was created.
    Created,
    /// The last account was fetched from the fork. A revert drops it, to be fetched again;
    /// [`World::delta`] carries it whole, as a created one.
    Fetched,
    /// A slot's value.
    Slot {
        account: usize,
        key: U256,
        old: U256,
    },
    /// A slot's warm stamp.
    WarmSlot {
        account: usize,
        key: U256,
        old: u64,
    },
    /// A whole slot, which a cheat replaced: value, original and stamp.
    WholeSlot {
        account: usize,
        key: U256,
        old: Slot,
    },
    /// An account's warm stamp.
    Warm {
        account: usize,
        old: u64,
    },
    /// An address with no account became warm: its stamp before, 0 if it had none.
    WarmAbsent {
        address: Address,
        old: u64,
    },
    Nonce {
        account: usize,
        old: u64,
    },
    Balance {
        account: usize,
        old: U256,
    },
    /// The code of an account changed: by a create, a cheat, a delegation or `SELFDESTRUCT`.
    Code {
        account: usize,
        old: Rc<Code>,
    },
    Transient {
        key: (Address, U256),
        old: Option<U256>,
    },
    /// The last account [`World::created`] lists was added.
    MarkedCreated,
    /// The last account [`World::destroyed`] lists was added.
    Destroyed,
    /// Before EIP-161, the end of a transaction deleted the account ([`World::gone`]).
    Gone {
        account: usize,
    },
    /// The deleted account was made again.
    Revived {
        account: usize,
    },
}

/// What one transaction changed between two states, both ways ([`World::delta`]): applied
/// to the state before, it gives the state after, and unapplied there, the state before.
/// Accounts are by index; the ones the transaction created follow the `base` that existed.
#[derive(Clone, Debug, Default)]
pub struct Delta {
    base: usize,
    created: Vec<(Address, Account)>,
    /// (account, key, old, new); zero is a slot storage doesn't hold.
    slots: Vec<(usize, U256, U256, U256)>,
    balances: Vec<(usize, U256, U256)>,
    nonces: Vec<(usize, u64, u64)>,
    codes: Vec<(usize, Rc<Code>, Rc<Code>)>,
    /// (account, whether it is gone after): those deleted or made again ([`World::gone`]).
    gone: Vec<(usize, bool)>,
}

impl Delta {
    /// Whether it changes nothing.
    pub fn is_empty(&self) -> bool {
        self.entries() == 0
    }

    /// How many changes it holds, a created account counting as one: what applying it
    /// costs, before the slots of created accounts.
    pub fn entries(&self) -> usize {
        self.created.len()
            + self.slots.len()
            + self.balances.len()
            + self.nonces.len()
            + self.codes.len()
            + self.gone.len()
    }

    /// The bytes it holds on the heap, by capacity: its entries, and the storage and code of
    /// the accounts it created and of the codes it set, which it keeps alive.
    pub fn bytes(&self) -> usize {
        let created: usize = self
            .created
            .iter()
            .map(|(_, account)| account.storage.heap_bytes() + account.code.heap_bytes())
            .sum();
        let codes: usize = self.codes.iter().map(|(_, _, new)| new.heap_bytes()).sum();
        heap(&self.created)
            + heap(&self.slots)
            + heap(&self.balances)
            + heap(&self.nonces)
            + heap(&self.codes)
            + created
            + codes
    }

    /// Lets go of the analyses of the code the transaction deployed and ran: about twenty
    /// times the code's size, and wasted on a contract no later transaction calls, as those a
    /// test deploys for itself. The first later transaction to run the code from here analyses
    /// it again, for all that follow.
    pub(crate) fn drop_analyses(&mut self) {
        let created = self
            .created
            .iter_mut()
            .map(|(_, account)| &mut account.code);
        for code in created.chain(self.codes.iter_mut().map(|(_, _, new)| new)) {
            if code.is_analysed() {
                *code = Rc::new(code.unrun());
            }
        }
    }

    /// Whether it holds code, whose analysis can grow [`Delta::bytes`] after the transaction.
    pub(crate) fn holds_code(&self) -> bool {
        !self.created.is_empty() || !self.codes.is_empty()
    }

    /// What it holds by kind, for a record of the states a fuzzer keeps.
    pub fn shape(&self) -> Shape {
        let mut accounts: Vec<usize> = self.slots.iter().map(|&(id, ..)| id).collect();
        accounts.sort_unstable();
        accounts.dedup();
        Shape {
            created: self.created.len(),
            created_slots: self
                .created
                .iter()
                .map(|(_, account)| account.storage.len())
                .sum(),
            slots: self.slots.len(),
            slot_accounts: accounts.len(),
            balances: self.balances.len(),
            nonces: self.nonces.len(),
            codes: self.codes.len(),
        }
    }
}

/// A slot this transaction has loaded, as [`World::loaded_slots`] lists it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Loaded {
    pub(crate) key: U256,
    pub(crate) value: U256,
    /// When it was last touched: it is warm if at least the world's `warm`.
    pub(crate) stamp: u64,
}

/// What `SSTORE` prices: the slot's value when the transaction began, before this write, and
/// whether this was its first touch.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SStore {
    pub(crate) original: U256,
    pub(crate) present: U256,
    pub(crate) cold: bool,
}

/// Everything a transaction changes.
#[derive(Clone, Debug, Default)]
pub struct World {
    /// Set up between transactions. A transaction changes them through the journal, but for the
    /// slots `World::seed_slot` sets, and `World::commit` removes the slots it left at zero.
    pub accounts: IndexMap<Address, Account, FxBuildHasher>,
    /// EIP-1153 storage; emptied at the start of each transaction. Looked up, never iterated.
    transient: FxHashMap<(Address, U256), U256>,
    /// Slots this transaction may have left at zero, by account index and key, for
    /// [`World::commit`] to remove; some more than once.
    zeros: Vec<(usize, U256)>,
    /// By account index, the stamp of the last touch of the account (EIP-2929): it is warm
    /// when that is at least [`World::warm`], so nothing is cleared between transactions. As
    /// long as `accounts` during a transaction.
    stamps: Vec<u64>,
    /// The stamps of the addresses this transaction touched that have no account. Looked up,
    /// never iterated.
    absent: FxHashMap<Address, u64>,
    /// What a touch stamps: the transaction's first stamp (from [`TRANSACTIONS`]) or a later
    /// epoch of it.
    stamp: u64,
    /// Accounts and slots stamped at or after this are warm.
    warm: u64,
    /// A slot stamped at or after this keeps its original value: one stamped before takes its
    /// value as the original when touched.
    since: u64,
    /// The transaction's last stamp.
    last: u64,
    /// The caller's state while a call forge's `isolate` runs as a transaction of its own.
    child: Option<Child>,
    /// The accounts a create made in the transaction, by index, which `SELFDESTRUCT`
    /// deletes from Cancun on (EIP-6780). A call `isolate` runs adds to them: forge 1.8.6
    /// merges its state into the outer transaction's, marks and all.
    created: Vec<usize>,
    /// The accounts `SELFDESTRUCT` deletes when the transaction ends, by index.
    destroyed: Vec<usize>,
    /// Before EIP-161, where an account that exists empty differs from none, the accounts
    /// the end of a transaction deleted, by index: their entries stay, empty, so that
    /// indices hold, until something makes the account again. Looked up, never iterated.
    gone: FxHashSet<usize>,
    /// What stays warm through [`World::mark_cold`]: by account, whether it is warm, and its
    /// warm slots; what was warm in the earlier transaction a revert went back to, as forge
    /// 1.10.1's prewarm set.
    prewarm: IndexMap<Address, (bool, Vec<U256>), FxBuildHasher>,
    journal: Vec<Undo>,
    /// The chain state accounts and slots this world doesn't hold come from, and the
    /// hardfork its code is decoded for.
    fork: Option<(Arc<Fork>, Hardfork)>,
    /// The first fetch that failed since [`World::take_fork_error`]: the value read in its
    /// place was zero, so the run that read it has no meaning.
    fork_error: Option<FetchError>,
}

/// What a call forge's `isolate` runs changes that forge's `merge_child_state` puts back.
#[derive(Clone, Debug, Default)]
struct Child {
    /// The caller's [`World::since`] and [`World::warm`].
    since: u64,
    warm: u64,
    /// The original values of slots the caller had touched, which the child's own first
    /// touch replaced: forge keeps the caller's.
    originals: Vec<(usize, U256, U256)>,
    /// The stamps of accounts and addresses the caller had loaded but held cold, which the
    /// child warmed: forge keeps an account's warmth from the caller where the caller has
    /// the account, and only slots warm in either.
    cold: Vec<(Address, u64)>,
    /// The caller's transient storage: the child starts with none, and what it writes there
    /// is dropped.
    transient: FxHashMap<(Address, U256), U256>,
}

impl World {
    /// Starts a transaction: the journal of the last one is dropped, and with it the way back.
    pub(crate) fn begin(&mut self) {
        self.journal.clear();
        self.transient.clear();
        self.zeros.clear();
        self.absent.clear();
        self.stamp = TRANSACTIONS.fetch_add(EPOCHS, Ordering::Relaxed);
        self.since = self.stamp;
        self.last = self.stamp + (EPOCHS - 1);
        self.next_epoch();
        self.warm = self.stamp;
        self.child = None;
        self.created.clear();
        self.destroyed.clear();
        self.prewarm.clear();
        // Accounts may have been added or removed since the last transaction.
        self.stamps.resize(self.accounts.len(), 0);
    }

    /// Keeps the accounts `SELFDESTRUCT` destroyed when the transaction ends.
    pub(crate) fn spare_destroyed(&mut self) {
        self.destroyed.clear();
    }

    /// Ends a transaction: the accounts `SELFDESTRUCT` destroyed lose their code, storage,
    /// nonce and balance, through the journal so that [`World::delta`] has them, and with
    /// `delete`, before EIP-161, are [`World::gone`]; then the zero slots it touched leave
    /// storage.
    pub(crate) fn commit(&mut self, empty: &Rc<Code>, delete: bool) {
        for id in std::mem::take(&mut self.destroyed) {
            if delete && self.gone.insert(id) {
                self.journal.push(Undo::Gone { account: id });
            }
            self.set_balance_at(id, |_| U256::ZERO);
            self.set_nonce_at(id, 0);
            self.set_code_at(id, Rc::clone(empty));
            let keys: Vec<U256> = self
                .accounts
                .get_index(id)
                .map_or_default(|(_, account)| account.storage.slots.keys().copied().collect());
            for key in keys {
                self.poke_slot(id, key, U256::ZERO);
            }
        }
        self.created.clear();
        for (account, key) in self.zeros.drain(..) {
            if let Some((_, account)) = self.accounts.get_index_mut(account)
                && !account.storage.remote
                && account
                    .storage
                    .slots
                    .get(&key)
                    .is_some_and(|slot| is_zero(slot.value))
            {
                account.storage.slots.swap_remove(&key);
            }
        }
    }

    pub(crate) fn snapshot(&self) -> usize {
        self.journal.len()
    }

    /// Undoes every change made since `snapshot`.
    pub(crate) fn revert(&mut self, snapshot: usize) {
        while self.journal.len() > snapshot {
            let Some(undo) = self.journal.pop() else {
                break;
            };
            match undo {
                Undo::Created | Undo::Fetched => {
                    self.accounts.pop();
                    self.stamps.truncate(self.accounts.len());
                }
                Undo::Gone { account } => {
                    self.gone.remove(&account);
                }
                Undo::Revived { account } => {
                    self.gone.insert(account);
                }
                Undo::Slot { account, key, old } => {
                    if let Some(slot) = self.storage_slot(account, key) {
                        slot.value = old;
                    }
                }
                // A slot the undone change created stays, at zero, until `commit`.
                Undo::WarmSlot { account, key, old } => {
                    if let Some(slot) = self.storage_slot(account, key) {
                        slot.stamp = old;
                    }
                }
                Undo::WholeSlot { account, key, old } => {
                    if let Some(slot) = self.storage_slot(account, key) {
                        *slot = old;
                    }
                }
                Undo::Warm { account, old } => {
                    if let Some(stamp) = self.stamps.get_mut(account) {
                        *stamp = old;
                    }
                }
                Undo::WarmAbsent { address, old } => {
                    if old == 0 {
                        self.absent.remove(&address);
                    } else {
                        self.absent.insert(address, old);
                    }
                }
                Undo::Nonce { account, old } => {
                    if let Some((_, account)) = self.accounts.get_index_mut(account) {
                        account.nonce = old;
                    }
                }
                Undo::Balance { account, old } => {
                    if let Some((_, account)) = self.accounts.get_index_mut(account) {
                        account.balance = old;
                    }
                }
                Undo::Code { account, old } => {
                    if let Some((_, account)) = self.accounts.get_index_mut(account) {
                        account.code = old;
                    }
                }
                Undo::MarkedCreated => {
                    self.created.pop();
                }
                Undo::Destroyed => {
                    self.destroyed.pop();
                }
                Undo::Transient { key, old } => match old {
                    Some(old) => {
                        self.transient.insert(key, old);
                    }
                    None => {
                        self.transient.remove(&key);
                    }
                },
            }
        }
    }

    /// The contracts the last transaction deployed, in the order it created them: the
    /// accounts it created, not those it fetched from a fork, that hold code as its commit
    /// left them. Taken from the journal, as [`World::delta`] is.
    pub fn deployed(&self) -> impl Iterator<Item = Address> + '_ {
        let added = self
            .journal
            .iter()
            .filter(|undo| matches!(undo, Undo::Created | Undo::Fetched));
        let base = self.accounts.len().saturating_sub(added.clone().count());
        added
            .zip(self.accounts.iter().skip(base))
            .filter_map(|(undo, (address, account))| {
                (matches!(undo, Undo::Created) && !account.code.bytes().is_empty())
                    .then_some(*address)
            })
    }

    /// What the last transaction changed, as its commit left it: for each slot, balance,
    /// nonce and code it changed, the value before it and after, and the accounts it
    /// created, whole. Taken from the journal, so it is only the last transaction's until
    /// the next begins, and empty after [`World::apply`] or [`World::unapply`].
    pub fn delta(&self) -> Delta {
        let created = self
            .journal
            .iter()
            .filter(|undo| matches!(undo, Undo::Created | Undo::Fetched))
            .count();
        let base = self.accounts.len().saturating_sub(created);
        // The first old value of each, in the order the transaction first changed them.
        let mut slots: IndexMap<(usize, U256), U256, FxBuildHasher> = IndexMap::default();
        let mut balances: IndexMap<usize, U256, FxBuildHasher> = IndexMap::default();
        let mut nonces: IndexMap<usize, u64, FxBuildHasher> = IndexMap::default();
        let mut codes: IndexMap<usize, Rc<Code>, FxBuildHasher> = IndexMap::default();
        let mut gone: IndexMap<usize, bool, FxBuildHasher> = IndexMap::default();
        for undo in &self.journal {
            match undo {
                Undo::Slot { account, key, old } if *account < base => {
                    slots.entry((*account, *key)).or_insert(*old);
                }
                Undo::WholeSlot { account, key, old } if *account < base => {
                    slots.entry((*account, *key)).or_insert(old.value);
                }
                Undo::Balance { account, old } if *account < base => {
                    balances.entry(*account).or_insert(*old);
                }
                Undo::Nonce { account, old } if *account < base => {
                    nonces.entry(*account).or_insert(*old);
                }
                Undo::Code { account, old } if *account < base => {
                    codes.entry(*account).or_insert_with(|| Rc::clone(old));
                }
                // Created accounts too: their entries don't carry it.
                Undo::Gone { account } | Undo::Revived { account } => {
                    gone.insert(*account, self.gone.contains(account));
                }
                // Created accounts are kept whole; warmth and transient storage end with
                // the transaction.
                Undo::Slot { .. }
                | Undo::WholeSlot { .. }
                | Undo::Balance { .. }
                | Undo::Nonce { .. }
                | Undo::Code { .. }
                | Undo::Created
                | Undo::Fetched
                | Undo::WarmSlot { .. }
                | Undo::Warm { .. }
                | Undo::WarmAbsent { .. }
                | Undo::Transient { .. }
                | Undo::MarkedCreated
                | Undo::Destroyed => {}
            }
        }
        let account = |id: usize| self.accounts.get_index(id).map(|(_, account)| account);
        Delta {
            base,
            created: self
                .accounts
                .iter()
                .skip(base)
                .map(|(address, account)| (*address, account.clone()))
                .collect(),
            slots: slots
                .into_iter()
                .filter_map(|((id, key), old)| {
                    let new = account(id)
                        .and_then(|account| account.storage.get(&key).copied())
                        .unwrap_or_default();
                    (!eq(old, new)).then_some((id, key, old, new))
                })
                .collect(),
            balances: balances
                .into_iter()
                .filter_map(|(id, old)| {
                    let new = account(id).map_or(U256::ZERO, |account| account.balance);
                    (!eq(old, new)).then_some((id, old, new))
                })
                .collect(),
            nonces: nonces
                .into_iter()
                .filter_map(|(id, old)| {
                    let new = account(id).map_or(0, |account| account.nonce);
                    (old != new).then_some((id, old, new))
                })
                .collect(),
            codes: codes
                .into_iter()
                .filter_map(|(id, old)| {
                    let new = Rc::clone(&account(id)?.code);
                    (!Rc::ptr_eq(&old, &new) && old.bytes() != new.bytes())
                        .then_some((id, old, new))
                })
                .collect(),
            gone: gone.into_iter().collect(),
        }
    }

    /// Makes the changes of `delta`, a delta taken in the world this one is now: the
    /// accounts it created come after the ones there are.
    pub fn apply(&mut self, delta: &Delta) {
        debug_assert_eq!(self.accounts.len(), delta.base, "applied to another world");
        self.journal.clear();
        for &(id, key, _, new) in &delta.slots {
            self.set_slot(id, key, new);
        }
        for &(id, _, new) in &delta.balances {
            if let Some((_, account)) = self.accounts.get_index_mut(id) {
                account.balance = new;
            }
        }
        for &(id, _, new) in &delta.nonces {
            if let Some((_, account)) = self.accounts.get_index_mut(id) {
                account.nonce = new;
            }
        }
        for (id, _, new) in &delta.codes {
            if let Some((_, account)) = self.accounts.get_index_mut(*id) {
                account.code = Rc::clone(new);
            }
        }
        for (address, account) in &delta.created {
            self.accounts.insert(*address, account.clone());
        }
        for &(id, gone) in &delta.gone {
            if gone {
                self.gone.insert(id);
            } else {
                self.gone.remove(&id);
            }
        }
    }

    /// Undoes the changes of `delta`, the last one applied or taken here.
    pub fn unapply(&mut self, delta: &Delta) {
        debug_assert_eq!(
            self.accounts.len(),
            delta.base + delta.created.len(),
            "unapplied in another world"
        );
        self.journal.clear();
        self.accounts.truncate(delta.base);
        for &(id, gone) in &delta.gone {
            if gone || id >= delta.base {
                self.gone.remove(&id);
            } else {
                self.gone.insert(id);
            }
        }
        for &(id, key, old, _) in &delta.slots {
            self.set_slot(id, key, old);
        }
        for &(id, old, _) in &delta.balances {
            if let Some((_, account)) = self.accounts.get_index_mut(id) {
                account.balance = old;
            }
        }
        for &(id, old, _) in &delta.nonces {
            if let Some((_, account)) = self.accounts.get_index_mut(id) {
                account.nonce = old;
            }
        }
        for (id, old, _) in &delta.codes {
            if let Some((_, account)) = self.accounts.get_index_mut(*id) {
                account.code = Rc::clone(old);
            }
        }
    }

    /// Sets a slot between transactions: a zero leaves storage, as [`World::commit`]
    /// removes it (a fork's account keeps it), and a value stands as its own original, as any untouched slot's does.
    fn set_slot(&mut self, account: usize, key: U256, value: U256) {
        let Some((_, owner)) = self.accounts.get_index_mut(account) else {
            return;
        };
        if is_zero(value) && !owner.storage.remote {
            owner.storage.slots.swap_remove(&key);
        } else {
            owner.storage.slots.insert(
                key,
                Slot {
                    value,
                    original: value,
                    stamp: 0,
                },
            );
        }
    }

    /// The index of the account at `address`, if there is one.
    pub(crate) fn find(&self, address: Address) -> Option<usize> {
        self.accounts.get_index_of(&address)
    }

    /// The index of the account at `address`, fetched from the fork if this world doesn't
    /// hold it and the fork has it.
    pub(crate) fn load(&mut self, address: Address) -> Option<usize> {
        if let Some(id) = self.accounts.get_index_of(&address) {
            return Some(id);
        }
        let (fork, hardfork) = self.fork.as_ref()?;
        let remote = match fork.account(address) {
            Ok(remote) => remote,
            Err(e) => {
                self.fork_error.get_or_insert(e);
                return None;
            }
        };
        if remote.is_empty() {
            return None;
        }
        let account = Account {
            code: Rc::new(Code::new(&remote.code, *hardfork)),
            storage: Storage::remote(),
            balance: remote.balance,
            nonce: remote.nonce,
        };
        self.journal.push(Undo::Fetched);
        let id = self.accounts.insert_full(address, account).0;
        // As warm as the address was before it was fetched.
        let stamp = self.absent.get(&address).copied().unwrap_or(0);
        self.stamps.resize(self.accounts.len(), 0);
        if let Some(slot) = self.stamps.get_mut(id) {
            *slot = stamp;
        }
        Some(id)
    }

    /// Reads from `fork` every account and slot this world doesn't hold, decoding code for
    /// `hardfork`.
    pub fn set_fork(&mut self, fork: Arc<Fork>, hardfork: Hardfork) {
        self.fork = Some((fork, hardfork));
    }

    pub fn fork(&self) -> Option<&Arc<Fork>> {
        self.fork.as_ref().map(|(fork, _)| fork)
    }

    /// The first fork fetch that failed since the last call, if one did.
    pub fn take_fork_error(&mut self) -> Option<FetchError> {
        self.fork_error.take()
    }

    /// The index of the account at `address`, created with `empty` code if there is none.
    pub(crate) fn id(&mut self, address: Address, empty: &Rc<Code>) -> usize {
        if let Some(id) = self.load(address) {
            if !self.gone.is_empty() && self.gone.remove(&id) {
                self.journal.push(Undo::Revived { account: id });
            }
            return id;
        }
        self.journal.push(Undo::Created);
        let id = self
            .accounts
            .insert_full(address, Account::with_code(Rc::clone(empty)))
            .0;
        // As warm as the address was before the account existed.
        let stamp = self.absent.get(&address).copied().unwrap_or(0);
        self.stamps.resize(self.accounts.len(), 0);
        if let Some(slot) = self.stamps.get_mut(id) {
            *slot = stamp;
        }
        id
    }

    fn storage_slot(&mut self, account: usize, key: U256) -> Option<&mut Slot> {
        self.accounts
            .get_index_mut(account)?
            .1
            .storage
            .slots
            .get_mut(&key)
    }

    /// Slot `key` of the account at index `account`, warm, and whether it was cold; a slot
    /// the account doesn't have enters its storage with the fork's value, or zero without one.
    fn slot(&mut self, account: usize, key: U256) -> (Option<&mut Slot>, bool) {
        let Some((address, owner)) = self.accounts.get_index_mut(account) else {
            return (None, true);
        };
        let (zeros, fork, fork_error) = (&mut self.zeros, &self.fork, &mut self.fork_error);
        let remote = owner.storage.remote;
        let slot = owner.storage.slots.entry(key).or_insert_with(|| {
            let value = match fork {
                Some((fork, _)) if remote => fork.slot(*address, key).unwrap_or_else(|e| {
                    fork_error.get_or_insert(e);
                    U256::ZERO
                }),
                Some(_) | None => {
                    zeros.push((account, key));
                    U256::ZERO
                }
            };
            Slot {
                value,
                original: value,
                stamp: 0,
            }
        });
        let old = slot.stamp;
        if old >= self.warm {
            return (Some(slot), false);
        }
        if old < self.since {
            if let Some(child) = &mut self.child
                && old >= child.since
            {
                child.originals.push((account, key, slot.original));
            }
            slot.original = slot.value;
        }
        slot.stamp = self.stamp;
        self.journal.push(Undo::WarmSlot { account, key, old });
        (Some(slot), true)
    }

    /// Slot `key` of the account at index `account`, and whether it was cold.
    pub(crate) fn sload(&mut self, account: usize, key: U256) -> (U256, bool) {
        let (slot, cold) = self.slot(account, key);
        (slot.map_or(U256::ZERO, |slot| slot.value), cold)
    }

    /// Sets slot `key` of the account at index `account`.
    pub(crate) fn sstore(&mut self, account: usize, key: U256, value: U256) -> SStore {
        let (slot, cold) = self.slot(account, key);
        let Some(slot) = slot else {
            return SStore {
                original: U256::ZERO,
                present: U256::ZERO,
                cold,
            };
        };
        let (original, present) = (slot.original, slot.value);
        slot.value = value;
        if is_zero(value) && !is_zero(present) {
            self.zeros.push((account, key));
        }
        if !eq(present, value) {
            self.journal.push(Undo::Slot {
                account,
                key,
                old: present,
            });
        }
        SStore {
            original,
            present,
            cold,
        }
    }

    /// Marks `address` warm (EIP-2929), returning whether it was cold.
    pub(crate) fn touch(&mut self, address: Address) -> bool {
        if let Some(id) = self.load(address) {
            return self.touch_at(id);
        }
        let old = self.absent.get(&address).copied().unwrap_or(0);
        if old >= self.warm {
            return false;
        }
        self.keep_cold(address, old);
        self.absent.insert(address, self.stamp);
        self.journal.push(Undo::WarmAbsent { address, old });
        true
    }

    /// Notes that a child warms `address`, stamped `old`, if its caller had it cold.
    fn keep_cold(&mut self, address: Address, old: u64) {
        if let Some(child) = &mut self.child
            && old >= child.since
            && old < child.warm
        {
            child.cold.push((address, old));
        }
    }

    /// The next epoch's stamp, or the last one's if the range is spent.
    fn next_epoch(&mut self) {
        self.stamp = (self.stamp + 1).min(self.last);
    }

    /// The transaction this world is in, by its last stamp.
    pub(crate) fn transaction(&self) -> u64 {
        self.last
    }

    /// Carries this world, taken in an earlier transaction, into the running one, as forge
    /// 1.10.1's `Lifecycle::revert` does: the earlier transaction's changes are accepted, so
    /// each slot's original is its value, and what was warm then is warm, and stays warm
    /// through [`World::mark_cold`].
    pub(crate) fn accept_earlier(&mut self, running: u64) {
        let warm = self.warm;
        let mut prewarm: IndexMap<Address, (bool, Vec<U256>), FxBuildHasher> = IndexMap::default();
        for (id, (address, account)) in self.accounts.iter().enumerate() {
            let is_warm = self.stamps.get(id).is_some_and(|&stamp| stamp >= warm);
            let slots = account.storage.slots.iter();
            let slots: Vec<U256> = slots
                .filter(|(_, slot)| slot.stamp >= warm)
                .map(|(&key, _)| key)
                .collect();
            if is_warm || !slots.is_empty() {
                prewarm.insert(*address, (is_warm, slots));
            }
        }
        for (&address, &stamp) in &self.absent {
            if stamp >= warm {
                prewarm.entry(address).or_insert((true, Vec::new())).0 = true;
            }
        }
        self.absent.clear();
        // Its creations are no longer this transaction's (EIP-6780).
        self.created.clear();
        self.stamp = running - (EPOCHS - 1);
        self.since = self.stamp;
        self.last = running;
        self.next_epoch();
        self.warm = self.stamp;
        for (_, account) in &mut self.accounts {
            for slot in account.storage.slots.values_mut() {
                slot.original = slot.value;
            }
        }
        self.prewarm = prewarm;
        self.rewarm();
    }

    /// Stamps what [`World::prewarm`] holds warm now. Not journaled: forge's prewarm set
    /// isn't.
    fn rewarm(&mut self) {
        let stamp = self.stamp;
        for (address, (is_warm, slots)) in &self.prewarm {
            let Some(id) = self.accounts.get_index_of(address) else {
                if *is_warm {
                    self.absent.insert(*address, stamp);
                }
                continue;
            };
            if *is_warm && let Some(warm) = self.stamps.get_mut(id) {
                *warm = stamp;
            }
            if let Some((_, account)) = self.accounts.get_index_mut(id) {
                for key in slots {
                    if let Some(slot) = account.storage.slots.get_mut(key) {
                        slot.stamp = stamp;
                    }
                }
            }
        }
    }

    /// Makes every account and slot cold, as forge's `isolate` does before a `STATICCALL`
    /// from the transaction's own frame, but those of the `kept` accounts. Original values
    /// stay: forge leaves them.
    pub(crate) fn mark_cold(
        &mut self,
        kept: impl IntoIterator<Item = Address>,
        recipient: Address,
    ) {
        let warm = self.warm;
        self.next_epoch();
        self.warm = self.stamp;
        // forge 1.10.1 cools the recipient like any account the transaction loaded.
        self.prewarm.shift_remove(&recipient);
        self.rewarm();
        // Not journaled: forge leaves these accounts alone, so a revert has nothing to undo.
        for address in kept {
            let Some(id) = self.accounts.get_index_of(&address) else {
                continue;
            };
            if let Some(stamp) = self.stamps.get_mut(id)
                && *stamp >= warm
            {
                *stamp = self.stamp;
            }
            if let Some((_, account)) = self.accounts.get_index_mut(id) {
                for slot in account.storage.slots.values_mut() {
                    if slot.stamp >= warm {
                        slot.stamp = self.stamp;
                    }
                }
            }
        }
    }

    /// Starts a call forge's `isolate` runs as a transaction of its own, as its
    /// `prepare_child_state` does: every account and slot cold, every slot's original value
    /// its value now, and no transient storage.
    pub(crate) fn enter_child(&mut self) {
        let child = Child {
            since: self.since,
            warm: self.warm,
            originals: Vec::new(),
            cold: Vec::new(),
            transient: std::mem::take(&mut self.transient),
        };
        self.child = Some(child);
        self.next_epoch();
        self.since = self.stamp;
        self.next_epoch();
        self.warm = self.stamp;
    }

    /// Ends the call [`World::enter_child`] started, as forge's `merge_child_state` merges
    /// its state back: the caller's transient storage, original values and account warmth,
    /// and the slots warm in either. Not journaled: forge doesn't, and only the
    /// transaction's own frame, whose failure ends the transaction, makes such a call.
    pub(crate) fn leave_child(&mut self) {
        let Some(child) = self.child.take() else {
            return;
        };
        // Newest first, so a slot noted twice gets the first original back.
        for (account, key, original) in child.originals.into_iter().rev() {
            if let Some(slot) = self.storage_slot(account, key) {
                slot.original = original;
            }
        }
        for (address, old) in child.cold.into_iter().rev() {
            match self.accounts.get_index_of(&address) {
                Some(id) => {
                    if let Some(stamp) = self.stamps.get_mut(id) {
                        *stamp = old;
                    }
                }
                None => {
                    self.absent.insert(address, old);
                }
            }
        }
        self.transient = child.transient;
        self.since = child.since;
        self.warm = child.warm;
    }

    /// Marks the account at index `account` warm, returning whether it was cold.
    pub(crate) fn touch_at(&mut self, account: usize) -> bool {
        let Some(&old) = self.stamps.get(account) else {
            return true;
        };
        if old >= self.warm {
            return false;
        }
        if let Some((&address, _)) = self.accounts.get_index(account) {
            self.keep_cold(address, old);
        }
        if let Some(stamp) = self.stamps.get_mut(account) {
            *stamp = self.stamp;
        }
        self.journal.push(Undo::Warm { account, old });
        true
    }

    /// Whether an account is at `address`: one that exists empty counts, which only tells
    /// before EIP-161, and one a transaction's end deleted doesn't (`World::gone`).
    pub fn exists(&self, address: Address) -> bool {
        self.find(address)
            .is_some_and(|id| !self.gone.contains(&id))
    }

    /// Whether the account at `address` is empty (EIP-161), as one that doesn't exist is.
    pub(crate) fn is_empty(&self, address: Address) -> bool {
        self.accounts.get(&address).is_none_or(Account::is_empty)
    }

    /// The nonce of the account at index `account`.
    pub(crate) fn nonce_at(&self, account: usize) -> u64 {
        self.accounts
            .get_index(account)
            .map_or(0, |(_, account)| account.nonce)
    }

    /// The balance of the account at index `account`.
    pub(crate) fn balance_at(&self, account: usize) -> U256 {
        self.accounts
            .get_index(account)
            .map_or(U256::ZERO, |(_, account)| account.balance)
    }

    /// Adds one to the nonce of the account at index `id`.
    pub(crate) fn bump_nonce_at(&mut self, id: usize) {
        if let Some((_, account)) = self.accounts.get_index_mut(id) {
            let old = account.nonce;
            account.nonce = old.wrapping_add(1);
            self.journal.push(Undo::Nonce { account: id, old });
        }
    }

    /// Notes that a create made the account at index `id` in this transaction.
    pub(crate) fn mark_created(&mut self, id: usize) {
        self.created.push(id);
        self.journal.push(Undo::MarkedCreated);
    }

    /// Whether a create made the account at index `id` in this transaction.
    pub(crate) fn was_created(&self, id: usize) -> bool {
        self.created.contains(&id)
    }

    /// Has the account at index `id` deleted when the transaction ends, returning whether
    /// it already was.
    pub(crate) fn destroy(&mut self, id: usize) -> bool {
        if self.destroyed.contains(&id) {
            return true;
        }
        self.destroyed.push(id);
        self.journal.push(Undo::Destroyed);
        false
    }

    /// Sets the nonce of the account at index `id`.
    pub(crate) fn set_nonce_at(&mut self, id: usize, nonce: u64) {
        if let Some((_, account)) = self.accounts.get_index_mut(id) {
            let old = std::mem::replace(&mut account.nonce, nonce);
            self.journal.push(Undo::Nonce { account: id, old });
        }
    }

    /// The slots of the account at index `id` this transaction has loaded, warm or since
    /// made cold: what forge's journal holds of its storage.
    pub(crate) fn loaded_slots(&self, id: usize) -> Vec<Loaded> {
        // Every stamp of this transaction's range, from its first on.
        let first = self.last - (EPOCHS - 1);
        self.accounts
            .get_index(id)
            .map_or_else(Vec::new, |(_, account)| {
                account
                    .storage
                    .slots
                    .iter()
                    .filter(|(_, slot)| slot.stamp >= first)
                    .map(|(&key, slot)| Loaded {
                        key,
                        value: slot.value,
                        stamp: slot.stamp,
                    })
                    .collect()
            })
    }

    /// Replaces slot `key` of the account at index `id` with one holding `value`, with
    /// `original` as its value when the transaction began, and loaded with `stamp`, or warm
    /// now if `None`.
    pub(crate) fn replace_slot(
        &mut self,
        id: usize,
        key: U256,
        value: U256,
        original: U256,
        stamp: Option<u64>,
    ) {
        let stamp = stamp.unwrap_or(self.stamp);
        let Some((_, owner)) = self.accounts.get_index_mut(id) else {
            return;
        };
        let new = Slot {
            value,
            original,
            stamp,
        };
        let old = owner.storage.slots.insert(key, new).unwrap_or(Slot {
            value: U256::ZERO,
            original: U256::ZERO,
            stamp: 0,
        });
        if is_zero(value) {
            self.zeros.push((id, key));
        }
        self.journal.push(Undo::WholeSlot {
            account: id,
            key,
            old,
        });
    }

    /// Writes `value` to slot `key` of the account at index `id`, as a store would, at least
    /// as warm as `stamp` makes it: its original stays the account's own.
    pub(crate) fn copy_slot(&mut self, id: usize, key: U256, value: U256, stamp: u64) {
        let Some((_, owner)) = self.accounts.get_index_mut(id) else {
            return;
        };
        let empty = Slot {
            value: U256::ZERO,
            original: U256::ZERO,
            stamp: 0,
        };
        let slot = owner.storage.slots.entry(key).or_insert(empty);
        let old = *slot;
        if old.stamp < self.since {
            if let Some(child) = &mut self.child
                && old.stamp >= child.since
            {
                child.originals.push((id, key, old.original));
            }
            slot.original = old.value;
        }
        slot.value = value;
        slot.stamp = old.stamp.max(stamp);
        if is_zero(value) {
            self.zeros.push((id, key));
        }
        self.journal.push(Undo::WholeSlot {
            account: id,
            key,
            old,
        });
    }

    /// Slot `key` of the account at index `id`, and whether it is cold, leaving it as it is.
    pub(crate) fn peek_slot(&self, id: usize, key: U256) -> (U256, bool) {
        let slot = self
            .accounts
            .get_index(id)
            .and_then(|(_, owner)| owner.storage.slots.get(&key));
        slot.map_or((U256::ZERO, true), |slot| {
            (slot.value, slot.stamp < self.warm)
        })
    }

    /// Writes `value` to slot `key` of the account at index `id`, loading it but leaving it
    /// cold if it was, as forge 1.10.1's `setArbitraryStorage` writes through evm2's
    /// `storage_slot`, which warms nothing: the `SLOAD` that reads it next pays for a cold
    /// slot, and a store prices against the original from before the transaction.
    pub(crate) fn store_cold(&mut self, id: usize, key: U256, value: U256) {
        let since = self.since;
        self.copy_slot(id, key, value, since);
    }

    /// Gives slot `key` of the account at index `id` `value` as its value from before the run,
    /// as symbolic storage does: cold, and not journaled, so no revert undoes it.
    pub(crate) fn seed_slot(&mut self, id: usize, key: U256, value: U256) {
        let Some((_, owner)) = self.accounts.get_index_mut(id) else {
            return;
        };
        let slot = Slot {
            value,
            original: value,
            stamp: 0,
        };
        owner.storage.slots.insert(key, slot);
        if is_zero(value) {
            self.zeros.push((id, key));
        }
    }

    /// Sets slot `key` of the account at index `id` to `value` without warming it, as forge
    /// writes the EIP-2935 history contract: its warmth and original value stay.
    pub(crate) fn poke_slot(&mut self, id: usize, key: U256, value: U256) {
        let Some((_, owner)) = self.accounts.get_index_mut(id) else {
            return;
        };
        let empty = Slot {
            value: U256::ZERO,
            original: U256::ZERO,
            stamp: 0,
        };
        let slot = owner.storage.slots.entry(key).or_insert(empty);
        let old = *slot;
        slot.value = value;
        if is_zero(value) {
            self.zeros.push((id, key));
        }
        self.journal.push(Undo::WholeSlot {
            account: id,
            key,
            old,
        });
    }

    pub(crate) fn balance(&self, address: Address) -> U256 {
        self.accounts
            .get(&address)
            .map_or(U256::ZERO, |account| account.balance)
    }

    /// Sets the balance at `address` to `f` of the old one, creating the account if needed.
    pub(crate) fn set_balance(
        &mut self,
        address: Address,
        empty: &Rc<Code>,
        f: impl FnOnce(U256) -> U256,
    ) {
        let id = self.id(address, empty);
        self.set_balance_at(id, f);
    }

    /// Sets the balance of the account at index `id` to `f` of the old one.
    pub(crate) fn set_balance_at(&mut self, id: usize, f: impl FnOnce(U256) -> U256) {
        if let Some((_, account)) = self.accounts.get_index_mut(id) {
            let old = account.balance;
            account.balance = f(old);
            self.journal.push(Undo::Balance { account: id, old });
        }
    }

    /// Sets the code of the account at index `id`.
    pub(crate) fn set_code_at(&mut self, id: usize, code: Rc<Code>) {
        if let Some((_, account)) = self.accounts.get_index_mut(id) {
            let old = std::mem::replace(&mut account.code, code);
            self.journal.push(Undo::Code { account: id, old });
        }
    }

    pub(crate) fn tload(&self, address: Address, key: U256) -> U256 {
        self.transient
            .get(&(address, key))
            .copied()
            .unwrap_or(U256::ZERO)
    }

    pub(crate) fn tstore(&mut self, address: Address, key: U256, value: U256) {
        let key = (address, key);
        let old = if value.is_zero() {
            self.transient.remove(&key)
        } else {
            self.transient.insert(key, value)
        };
        if old != Some(value) && !(old.is_none() && value.is_zero()) {
            self.journal.push(Undo::Transient { key, old });
        }
    }
}

/// How many entries of each kind a [`Delta`] holds.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Shape {
    /// Accounts it creates, and the slots they hold.
    pub created: usize,
    pub created_slots: usize,
    /// Slots of accounts that existed before, and how many accounts they are in.
    pub slots: usize,
    pub slot_accounts: usize,
    pub balances: usize,
    pub nonces: usize,
    pub codes: usize,
}

#[cfg(test)]
mod tests {

    use super::*;

    const A: Address = Address::with_last_byte(0xa);
    const B: Address = Address::with_last_byte(0xb);

    fn word(n: u8) -> U256 {
        U256::from(n)
    }

    /// A world holding `A`, at index 0, with slot 1 set to 5.
    fn world() -> (World, Rc<Code>) {
        let empty = Rc::new(Code::new(&[], Hardfork::Osaka));
        let mut world = World::default();
        let mut account = Account::with_code(Rc::clone(&empty));
        account.storage.insert(word(1), word(5));
        world.accounts.insert(A, account);
        world.begin();
        (world, empty)
    }

    /// The account's storage once the transaction ends.
    fn slots(world: &mut World, address: Address) -> Vec<(U256, U256)> {
        world.commit(&Rc::new(Code::new(&[], Hardfork::Osaka)), false);
        let mut slots: Vec<_> = world.accounts[&address]
            .storage
            .iter()
            .map(|(&k, &v)| (k, v))
            .collect();
        slots.sort();
        slots
    }

    #[test]
    fn a_revert_restores_overwritten_slots_and_removes_new_ones() {
        let (mut world, _) = world();
        let snapshot = world.snapshot();
        world.sstore(0, word(1), word(7));
        world.sstore(0, word(2), word(9));
        world.sstore(0, word(1), U256::ZERO);
        world.revert(snapshot);
        assert_eq!(slots(&mut world, A), [(word(1), word(5))]);
    }

    #[test]
    fn a_revert_keeps_what_came_before_its_snapshot() {
        let (mut world, _) = world();
        world.sstore(0, word(1), word(6));
        let inner = world.snapshot();
        world.sstore(0, word(1), word(7));
        world.revert(inner);
        assert_eq!(slots(&mut world, A), [(word(1), word(6))]);
    }

    #[test]
    fn a_revert_removes_accounts_created_after_the_snapshot() {
        let (mut world, empty) = world();
        let snapshot = world.snapshot();
        world.set_balance(B, &empty, |b| b + word(1));
        world.set_balance(Address::with_last_byte(0xc), &empty, |b| b + word(2));
        assert_eq!(world.accounts.len(), 3);
        world.revert(snapshot);
        assert_eq!(world.accounts.keys().copied().collect::<Vec<_>>(), [A]);
    }

    /// Of the accounts a transaction added, only those it created that hold code once it
    /// ends: not one that only received wei, one a revert removed, one whose code a
    /// selfdestruct took, or one fetched from a fork.
    #[test]
    fn deployed_lists_the_created_accounts_holding_code_in_creation_order() {
        let (mut world, empty) = world();
        let code = Rc::new(Code::new(&[0x00], Hardfork::Osaka));
        let remote = Address::with_last_byte(0xf);
        let block = ouroboros_fork::BlockEnv {
            chain_id: 1,
            number: 1,
            timestamp: U256::ZERO,
            coinbase: Address::ZERO,
            prevrandao: alloy_primitives::B256::ZERO,
            gas_limit: U256::ZERO,
            base_fee: U256::ZERO,
        };
        let fork = Fork::offline(
            block,
            [(
                remote,
                ouroboros_fork::Remote {
                    code: alloy_primitives::Bytes::from_static(&[0x00]),
                    balance: U256::ZERO,
                    nonce: 1,
                },
            )],
            [],
        );
        world.set_fork(Arc::new(fork), Hardfork::Osaka);
        let deploy = |world: &mut World, n: u8| {
            let id = world.id(Address::with_last_byte(n), &empty);
            world.set_code_at(id, Rc::clone(&code));
            id
        };
        deploy(&mut world, 0xd);
        world.set_balance(B, &empty, |b| b + word(1));
        assert!(world.load(remote).is_some());
        let snapshot = world.snapshot();
        deploy(&mut world, 0xe);
        world.revert(snapshot);
        let destroyed = deploy(&mut world, 0xc);
        world.set_code_at(destroyed, Rc::clone(&empty));
        deploy(&mut world, 0x1);
        world.commit(&empty, false);
        assert_eq!(
            world.deployed().collect::<Vec<_>>(),
            [Address::with_last_byte(0xd), Address::with_last_byte(0x1)]
        );
        // The next transaction has deployed nothing yet.
        world.begin();
        assert_eq!(world.deployed().count(), 0);
    }

    #[test]
    fn a_revert_restores_transient_storage() {
        let (mut world, _) = world();
        world.tstore(A, word(1), word(3));
        let snapshot = world.snapshot();
        world.tstore(A, word(1), word(4));
        world.tstore(A, word(2), word(5));
        world.revert(snapshot);
        assert_eq!(world.tload(A, word(1)), word(3));
        assert_eq!(world.tload(A, word(2)), U256::ZERO);
    }
}
