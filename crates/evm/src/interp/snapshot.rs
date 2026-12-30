//! forge's state snapshots, `vm.snapshotState` and the cheats that revert to and delete
//! them, and halmos's `svm.snapshotStorage`.
//!
//! A state snapshot is the world, the block and the hashes `setBlockhash` and `blobhashes` set,
//! as forge keeps them (the block hashes in its database). Reverting to one restores storage,
//! balances, code, nonces, transient storage, the block and those hashes, and keeps logs,
//! pranks and the calls in progress. Snapshots live outside the world, as forge keeps them in
//! its backend rather than its journal: one taken in a call that fails stays, and IDs never
//! go back.
//!
//! IDs follow halmos rather than forge, which reach the cheat at the same address: a snapshot
//! of a state equal to one the path still holds gets that one's ID, and any other the next,
//! counting from 0 across `setUp` and the test. halmos-helpers prunes a call that changed
//! nothing with `assume(snapshotState() != snapshotState())` around it, which forge's IDs,
//! always new, never prune. Equal is [`World::same_contents`], the same block and the same set
//! hashes. Each take holds its ID, and a delete lets one go; a revert restores the newest take
//! of the ID, which can differ from an older one in nonces and warm slots only.
//!
//! A revert from any frame but the transaction's own is stuck: forge swaps its whole journal
//! then, which the engine's per-frame checkpoints don't model.

use std::rc::Rc;

use alloy_primitives::{Address, U256};
use imbl::OrdMap;
use ouroboros_expr::{ExprId, ExprPool};

use super::cheat::{Ret, address_arg, concrete_arg};
use super::{Block, CHEATCODES, Created, Exit, Machine, Next, StuckReason, World, hash};
use crate::alias;
use crate::memory::Byte;
use crate::word::{self, Word, well_sorted};

/// A cheat on forge's state snapshots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateSnapshot {
    /// `snapshotState()`, or the older `snapshot()`.
    Take,
    /// `revertToState(id)`, and with `delete` `revertToStateAndDelete(id)`, or the older
    /// `revertTo` names.
    Revert { delete: bool },
    /// `deleteStateSnapshot(id)`, or `deleteSnapshot(id)`.
    Delete,
    /// `deleteStateSnapshots()`, or `deleteSnapshots()`.
    DeleteAll,
}

/// The state snapshots a path has taken.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Snapshots {
    next: u64,
    taken: OrdMap<u64, Taken>,
    /// When a revert found ds-test's `failed` slot set. forge fails the test then, though the
    /// revert restores the slot, which reads as it was at the snapshot.
    failure: Option<ExprId>,
}

/// A state snapshot, and how many takes of an equal state hold its ID.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Taken {
    state: Rc<Saved>,
    holds: u32,
}

/// The world, the block, the hashes `setBlockhash` set and those `blobhashes` set.
type Saved = (World, Block, OrdMap<u64, Word>, Option<Rc<[Word]>>);

impl Taken {
    fn with_state(&self, state: Saved) -> Self {
        Self {
            state: Rc::new(state),
            holds: self.holds,
        }
    }
}

impl Snapshots {
    pub(crate) fn failure(&self) -> Option<ExprId> {
        self.failure
    }

    /// Lets one take of `id` go, and the snapshot with the last; whether there was one.
    fn release(&mut self, id: u64) -> bool {
        let Some(taken) = self.taken.get_mut(&id) else {
            return false;
        };
        taken.holds -= 1;
        if taken.holds == 0 {
            self.taken.remove(&id);
        }
        true
    }

    /// These snapshots with each world in [`World::canonical`] form.
    pub(super) fn canonical(&self) -> Self {
        Self {
            taken: self
                .taken
                .iter()
                .map(|(&id, taken)| {
                    let (world, block, hashes, blobs) = taken.state.as_ref();
                    let state = (world.canonical(), *block, hashes.clone(), blobs.clone());
                    (id, taken.with_state(state))
                })
                .collect(),
            ..self.clone()
        }
    }

    /// These snapshots with each expression they hold replaced by `f`'s image of it.
    pub(super) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            next: self.next,
            taken: self
                .taken
                .iter()
                .map(|(&id, taken)| {
                    let (world, block, hashes, blobs) = taken.state.as_ref();
                    let hashes = hashes
                        .iter()
                        .map(|(&number, hash)| (number, hash.map_expr(f)))
                        .collect();
                    let blobs = blobs
                        .as_ref()
                        .map(|blobs| blobs.iter().map(|hash| hash.map_expr(f)).collect());
                    let state = (world.map_exprs(f), block.map_exprs(f), hashes, blobs);
                    (id, taken.with_state(state))
                })
                .collect(),
            failure: self.failure.map(&mut *f),
        }
    }
}

/// ds-test's `failed` slot in the cheatcode account.
fn failed_slot() -> U256 {
    let mut slot = [0u8; 32];
    slot[..6].copy_from_slice(b"failed");
    U256::from_be_bytes(slot)
}

impl Machine {
    pub(super) fn state_snapshot(
        &mut self,
        pool: &mut ExprPool,
        cheat: StateSnapshot,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let returned = match cheat {
            StateSnapshot::Take => {
                // The newest first: a pruning `assume` compares with the snapshot just before.
                let equal = self.snapshots.taken.iter().rev().find_map(|(&id, taken)| {
                    let (world, block, hashes, blobs) = taken.state.as_ref();
                    (world.same_contents(&self.world)
                        && *block == self.block
                        && *hashes == self.block_hashes
                        && *blobs == self.blob_hashes)
                        .then_some(id)
                });
                let saved = (
                    self.world.clone(),
                    self.block,
                    self.block_hashes.clone(),
                    self.blob_hashes.clone(),
                );
                let id = if let Some(id) = equal {
                    if let Some(taken) = self.snapshots.taken.get_mut(&id) {
                        taken.state = Rc::new(saved);
                        taken.holds += 1;
                    }
                    id
                } else {
                    let id = self.snapshots.next;
                    self.snapshots.next += 1;
                    let state = Rc::new(saved);
                    self.snapshots.taken.insert(id, Taken { state, holds: 1 });
                    id
                };
                self.created.push_back(Created::StateSnapshot(id));
                Some(U256::from(id))
            }
            StateSnapshot::Revert { delete } => {
                if !self.callers.is_empty() {
                    return Err(Exit::Stuck(StuckReason::SnapshotRevertInNestedFrame));
                }
                let id = concrete_arg(pool, args, 0)?;
                let found = u64::try_from(id)
                    .ok()
                    .and_then(|id| Some((id, Rc::clone(&self.snapshots.taken.get(&id)?.state))));
                Some(U256::from(u8::from(found.is_some_and(|(id, snapshot)| {
                    self.note_failure(pool);
                    (self.world, self.block, self.block_hashes, self.blob_hashes) =
                        (*snapshot).clone();
                    if delete {
                        self.snapshots.release(id);
                    }
                    true
                }))))
            }
            StateSnapshot::Delete => {
                let id = concrete_arg(pool, args, 0)?;
                let released = u64::try_from(id).is_ok_and(|id| self.snapshots.release(id));
                Some(U256::from(u8::from(released)))
            }
            StateSnapshot::DeleteAll => {
                self.snapshots.taken.clear();
                None
            }
        };
        let data = returned.map_or_else(Vec::new, |value| {
            value.to_be_bytes::<32>().map(Byte::Concrete).to_vec()
        });
        self.cheat_return(pool, ret, data, true)
    }

    /// Before a revert: adds to the snapshot failure whether ds-test's `failed` slot is set.
    fn note_failure(&mut self, pool: &mut ExprPool) {
        let Some(storage) = self.world.storage.get(&CHEATCODES) else {
            return;
        };
        #[expect(
            clippy::expect_used,
            reason = "only a read at a symbolic key compares with the initial slots"
        )]
        let flag = storage
            .load(
                pool,
                Word::Concrete(failed_slot()),
                &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
            )
            .expect("the flag's key is concrete");
        let (flag, zero) = (flag.expr(pool), pool.word(U256::ZERO));
        let unset = well_sorted(pool.eq(flag, zero));
        let set = well_sorted(pool.not(unset));
        if pool.bool_value(set) == Some(false) {
            return;
        }
        self.snapshots.failure = Some(match self.snapshots.failure {
            Some(failure) => well_sorted(pool.or(failure, set)),
            None => set,
        });
    }

    /// `snapshotStorage(account)`: Keccak-256 of the account's slots, each key then value,
    /// by ascending key. As in halmos, a slot written with zero differs from one never
    /// written, and two snapshots are equal exactly when the path wrote the same values at
    /// the same keys. The replay can't recompute this, so it takes the values from the model.
    pub(super) fn storage_snapshot(
        &mut self,
        pool: &mut ExprPool,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let account: Address = address_arg(pool, args, 0)?;
        if let Some(fork) = &self.fork {
            self.world.load_remote(fork, account)?;
        }
        let slots = match self.world.storage.get(&account) {
            Some(storage) => storage
                .snapshot_slots()
                .ok_or(Exit::Stuck(StuckReason::SymbolicStorageSnapshot))?,
            None => Vec::new(),
        };
        let mut bytes = Vec::with_capacity(slots.len() * 64);
        for (key, value) in slots {
            bytes.extend(key.to_be_bytes::<32>().map(Byte::Concrete));
            bytes.extend(word::to_bytes(pool, value));
        }
        let value = hash(pool, &bytes);
        self.created
            .push_back(Created::StorageSnapshot(value.expr(pool)));
        let data = word::to_bytes(pool, value);
        self.cheat_return(pool, ret, data, true)
    }
}
