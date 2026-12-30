//! The engine's symbolic storage and forge's `setArbitraryStorage`, as a replay of an engine
//! path runs them: what they do to a slot before an `SLOAD`, `SSTORE`, `vm.load` or
//! `vm.store` reaches it, with the path's values for what the engine left symbolic.

use std::collections::{BTreeMap, BTreeSet};

use alloy_primitives::{Address, U256};
use ouroboros_expr::ArrayValue;

use crate::Divergence;
use crate::world::World;

/// The values the path's `setArbitraryStorage` marks generated, by account, slot and the
/// mark's number.
pub type Generated = BTreeMap<(Address, U256, u32), U256>;

/// The accounts `enableSymbolicStorage` or Kontrol's `symbolicStorage` made symbolic: state
/// a state snapshot keeps, as the slots it sets are the world's.
#[derive(Clone, Default, PartialEq)]
pub(crate) struct Symbolic {
    /// Each account's storage on the path, and the slots that keep their own values.
    accounts: BTreeMap<Address, (ArrayValue, BTreeSet<U256>)>,
    /// The slots already given their path value, as the account's storage before the run.
    initialized: BTreeSet<(Address, U256)>,
    /// The depth of the frame each enable belongs to: the one that ran it, then, once that
    /// returned, its caller. The engine can't undo an enable in a call that fails
    /// (`StuckReason::EnableReverted`), so no path goes through one.
    enabled_at: Vec<usize>,
}

/// An account `setArbitraryStorage` marked, as forge's cheatcode state keeps it: no revert
/// undoes it.
#[derive(Clone, PartialEq)]
struct Arbitrary {
    /// The mark's number, which names the values it generates.
    epoch: u32,
    /// Whether a read of a slot that holds a value replaces it too.
    overwrite: bool,
    /// The values generated so far, which later reads of the slot get again.
    cache: BTreeMap<U256, U256>,
    /// The slots `vm.store` set, which keep their values.
    explicit: BTreeSet<U256>,
}

/// What reaches a slot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Access {
    Sload,
    Sstore,
    /// `vm.load`.
    Load,
    /// `vm.store`.
    Store,
}

#[derive(Clone, Default, PartialEq)]
pub(crate) struct StorageCheats {
    pub(crate) symbolic: Symbolic,
    arbitrary: BTreeMap<Address, Arbitrary>,
    /// The accounts `copyStorage` copied a marked account's storage to: the source, and the
    /// slots `vm.store` set at the source before the copy or at the copy since, which keep
    /// their values.
    copies: BTreeMap<Address, (Address, BTreeSet<U256>)>,
    /// How many marks there have been, which numbers each one.
    marks: u32,
}

impl StorageCheats {
    /// Whether any slot access needs [`Self::before`].
    pub(crate) fn active(&self) -> bool {
        !self.symbolic.accounts.is_empty() || !self.arbitrary.is_empty() || !self.copies.is_empty()
    }

    /// Before `access` reaches slot `key` of `address`, at index `id` in `world`.
    pub(crate) fn before(
        &mut self,
        world: &mut World,
        generated: &Generated,
        (address, id): (Address, usize),
        key: U256,
        access: Access,
    ) -> Result<(), Divergence> {
        self.initialize(world, (address, id), key);
        match access {
            Access::Sload => self.load_arbitrary(world, generated, (address, id), key, true),
            Access::Load => self.load_arbitrary(world, generated, (address, id), key, false),
            Access::Store => {
                if let Some(marked) = self.arbitrary.get_mut(&address) {
                    marked.explicit.insert(key);
                } else if let Some((_, explicit)) = self.copies.get_mut(&address) {
                    explicit.insert(key);
                }
                Ok(())
            }
            Access::Sstore => Ok(()),
        }
    }

    /// A slot of a symbolic account that keeps no value of its own gets its path value, as
    /// the account's storage before the run.
    fn initialize(&mut self, world: &mut World, (address, id): (Address, usize), key: U256) {
        let Some((array, kept)) = self.symbolic.accounts.get(&address) else {
            return;
        };
        if kept.contains(&key) || !self.symbolic.initialized.insert((address, key)) {
            return;
        }
        world.seed_slot(id, key, array.get(key));
    }

    /// What forge's `setArbitraryStorage` does before a read, with the path's generated
    /// value for its random one: a cold zero slot, or, for an `SLOAD` under `overwrite`, any
    /// slot not generated yet, gets one. Only an `SLOAD` overwrites a slot that holds a value.
    /// Before an `SLOAD`, forge 1.10.1 reads and writes the slot without warming it, so the
    /// `SLOAD` pays for a cold slot; `vm.load` warms it.
    fn load_arbitrary(
        &mut self,
        world: &mut World,
        generated: &Generated,
        (address, id): (Address, usize),
        key: U256,
        sload: bool,
    ) -> Result<(), Divergence> {
        let Some(marked) = self.arbitrary.get_mut(&address) else {
            return self.load_copied(world, generated, (address, id), key, sload);
        };
        if marked.explicit.contains(&key) {
            return Ok(());
        }
        let (value, cold) = if sload {
            world.peek_slot(id, key)
        } else {
            world.sload(id, key)
        };
        if (cold && value.is_zero())
            || (sload && marked.overwrite && !marked.cache.contains_key(&key))
        {
            let value = cached_or_generated(marked, generated, address, key)?;
            if sload {
                world.store_cold(id, key, value);
            } else {
                world.sstore(id, key, value);
            }
        }
        Ok(())
    }

    /// [`Self::load_arbitrary`] at a copy of a marked account's storage: a cold zero slot
    /// takes the source's value, which the source gets too if it had none, as forge's
    /// `ArbitraryStorage::copy` does. Before an `SLOAD`, forge 1.10.1 writes both without
    /// warming either; `vm.load` warms the copy's slot.
    fn load_copied(
        &mut self,
        world: &mut World,
        generated: &Generated,
        (address, id): (Address, usize),
        key: U256,
        sload: bool,
    ) -> Result<(), Divergence> {
        let Some(&(source, ref explicit)) = self.copies.get(&address) else {
            return Ok(());
        };
        if explicit.contains(&key) {
            return Ok(());
        }
        let (value, cold) = if sload {
            world.peek_slot(id, key)
        } else {
            world.sload(id, key)
        };
        if !(cold && value.is_zero()) {
            return Ok(());
        }
        let Some(marked) = self.arbitrary.get_mut(&source) else {
            return Ok(());
        };
        let new = !marked.cache.contains_key(&key);
        let value = cached_or_generated(marked, generated, source, key)?;
        if new && let Some(source) = world.find(source) {
            world.store_cold(source, key, value);
        }
        if sload {
            world.store_cold(id, key, value);
        } else {
            world.sstore(id, key, value);
        }
        Ok(())
    }

    /// `setArbitraryStorage(address, overwrite)`.
    pub(crate) fn mark(&mut self, address: Address, overwrite: bool) {
        let epoch = self.marks;
        self.marks += 1;
        let marked = Arbitrary {
            epoch,
            overwrite,
            cache: BTreeMap::new(),
            explicit: BTreeSet::new(),
        };
        self.arbitrary.insert(address, marked);
    }

    /// The accounts `setArbitraryStorage` marked.
    pub(crate) fn marked(&self) -> impl Iterator<Item = Address> + '_ {
        self.arbitrary.keys().copied()
    }

    pub(crate) fn is_marked(&self, address: Address) -> bool {
        self.arbitrary.contains_key(&address)
    }

    /// After `copyStorage(from, to)`: a copy of a marked account's storage takes its values.
    pub(crate) fn copied(&mut self, from: Address, to: Address) {
        if let Some(marked) = self.arbitrary.get(&from) {
            self.copies.insert(to, (from, marked.explicit.clone()));
        }
    }

    pub(crate) fn is_symbolic(&self, address: Address) -> bool {
        self.symbolic.accounts.contains_key(&address)
    }

    /// `enableSymbolicStorage(address)` from a frame at `depth`: its slots but `kept` read
    /// `array`, the path's storage for it.
    pub(crate) fn enable(
        &mut self,
        address: Address,
        (array, kept): (ArrayValue, BTreeSet<U256>),
        depth: usize,
    ) {
        self.symbolic.accounts.insert(address, (array, kept));
        self.symbolic.enabled_at.push(depth);
    }

    /// Kontrol's `symbolicStorage(address)` from a frame at `depth`, the account at index
    /// `id` in `world`: every slot reads `array`, those this transaction has loaded too,
    /// which get its values as writes.
    pub(crate) fn kontrol(
        &mut self,
        world: &mut World,
        (address, id): (Address, usize),
        array: ArrayValue,
        depth: usize,
    ) {
        let loaded: Vec<U256> = world.loaded_slots(id).iter().map(|slot| slot.key).collect();
        for &key in &loaded {
            world.sstore(id, key, array.get(key));
        }
        let initialized = &mut self.symbolic.initialized;
        initialized.retain(|&(account, _)| account != address);
        initialized.extend(loaded.into_iter().map(|key| (address, key)));
        self.symbolic
            .accounts
            .insert(address, (array, BTreeSet::new()));
        self.symbolic.enabled_at.push(depth);
    }

    /// After a frame returned to its caller at `depth`: an enable in it, or deeper, is now
    /// the caller's if it succeeded, and if it failed the run leaves the engine's paths.
    pub(crate) fn frame_ended(&mut self, depth: usize, success: bool) -> Result<(), Divergence> {
        let enabled_at = &mut self.symbolic.enabled_at;
        if success {
            for at in enabled_at.iter_mut() {
                *at = (*at).min(depth);
            }
            Ok(())
        } else if enabled_at.iter().any(|&at| at > depth) {
            Err(Divergence::EnableReverted)
        } else {
            Ok(())
        }
    }
}

/// The value `marked` generated for `address`'s slot `key` before, or the path's, which it
/// keeps.
fn cached_or_generated(
    marked: &mut Arbitrary,
    generated: &Generated,
    address: Address,
    key: U256,
) -> Result<U256, Divergence> {
    if let Some(&value) = marked.cache.get(&key) {
        return Ok(value);
    }
    let epoch = marked.epoch;
    let &value =
        generated
            .get(&(address, key, epoch))
            .ok_or(Divergence::ArbitraryNotGenerated {
                address,
                slot: key,
                epoch,
            })?;
    marked.cache.insert(key, value);
    Ok(value)
}
