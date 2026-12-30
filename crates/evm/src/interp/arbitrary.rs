//! forge's `vm.setArbitraryStorage`, as forge 1.8.5 and 1.8.6 run it. A read of a marked
//! account's slot, by its own `SLOAD` or by `vm.load`, gives a generated value instead of
//! the stored one when the slot isn't one `vm.store` set since the mark, and either it is
//! cold in the transaction and holds zero, or the read is an `SLOAD`, the mark asked to
//! overwrite and the slot has no value generated yet. The value is stored at the slot, so later
//! reads agree.
//!
//! The marks and the values generated live outside the world, as forge keeps them in its
//! cheatcode inspector: a failed call doesn't undo them. Which slots are warm is part of
//! the world, as evm2 journals it.
//!
//! After `copyStorage` from a marked account, a read of the copy's slot that is cold and
//! holds zero, and that `vm.store` didn't set, gives the source's value for that slot
//! under its current mark, generating it there if the source has none yet, which also
//! stores it at the source's slot, as forge's `ArbitraryStorage::copy` does.
//!
//! A slot may be symbolic. Each mark's values are one fresh array, read at the slot, so a
//! slot gets the same value however it is named; whether a symbolic slot is explicit,
//! cold or has a value generated is a disjunction of the slots recorded equal to it, compared
//! as storage keys ([`alias::slot_eq`]), as storage loads compare them.

use alloy_primitives::{Address, U256};
use imbl::{OrdMap, OrdSet};
use ouroboros_expr::{ExprId, ExprPool, Sort, Width};

use super::{Created, Exit, Machine, StuckReason};
use crate::alias;
use crate::storage::Storage;
use crate::word::{Word, well_sorted};

/// An account `setArbitraryStorage` marked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct Arbitrary {
    /// Which mark on the path this is, counting from zero.
    epoch: u32,
    overwrite: bool,
    /// The values this mark generates, by slot: made at the first value generated.
    values: Option<ExprId>,
    /// The slots that have a value generated since the mark, each with the Bool under
    /// which it was.
    generated: Slots,
    /// The slots `vm.store` set since the mark, which keep their values.
    explicit: Slots,
    /// The accounts `copyStorage` copied this account's storage to, each with the slots
    /// `vm.store` set there since, which keep their values. A new mark keeps them.
    copies: OrdMap<Address, Slots>,
}

/// Slots, each recorded under a Bool.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Slots {
    concrete: OrdMap<U256, ExprId>,
    symbolic: OrdSet<(ExprId, ExprId)>,
}

impl Slots {
    fn insert(&mut self, pool: &mut ExprPool, key: Word, when: ExprId) {
        match key {
            Word::Concrete(key) => {
                let when = match self.concrete.get(&key) {
                    Some(&before) => well_sorted(pool.or(before, when)),
                    None => when,
                };
                self.concrete.insert(key, when);
            }
            Word::Symbolic(key) => {
                self.symbolic.insert((key, when));
            }
        }
    }

    /// The Bool that `key` is one of these slots.
    fn holds(&self, pool: &mut ExprPool, key: Word, bounds: &mut dyn alias::Bounds) -> ExprId {
        let mut holds = match key {
            Word::Concrete(key) => match self.concrete.get(&key) {
                Some(&when) => when,
                None => pool.bool_const(false),
            },
            Word::Symbolic(_) => pool.bool_const(false),
        };
        let key_expr = key.expr(pool);
        let concrete = match key {
            Word::Concrete(_) => Vec::new(),
            Word::Symbolic(_) => self
                .concrete
                .iter()
                .map(|(&slot, &when)| (pool.word(slot), when))
                .collect(),
        };
        for (slot, when) in concrete.into_iter().chain(self.symbolic.iter().copied()) {
            let same = well_sorted(alias::slot_eq(pool, key_expr, slot, bounds));
            let here = well_sorted(pool.and(when, same));
            holds = well_sorted(pool.or(holds, here));
        }
        holds
    }

    fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            concrete: self
                .concrete
                .iter()
                .map(|(&slot, &when)| (slot, f(when)))
                .collect(),
            symbolic: self
                .symbolic
                .iter()
                .map(|&(slot, when)| (f(slot), f(when)))
                .collect(),
        }
    }
}

/// The storage slots the transaction has accessed (EIP-2929), of every account: those warm
/// now, and every one it has loaded, which forge's journal keeps when a call `isolate` runs
/// makes them cold. A read before a mark still makes the slot warm. Empty between
/// transactions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Warm {
    now: AccessSet,
    loaded: AccessSet,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct AccessSet {
    concrete: OrdSet<(Address, U256)>,
    symbolic: OrdSet<(Address, ExprId)>,
}

impl Warm {
    /// The slots warm in either, and loaded in either.
    pub(super) fn union(&self, other: &Self) -> Self {
        Self {
            now: self.now.union(&other.now),
            loaded: self.loaded.union(&other.loaded),
        }
    }

    /// Makes every slot cold, as a call `isolate` runs starts; they stay loaded.
    pub(super) fn cool(&mut self) {
        self.now = AccessSet::default();
    }

    /// These slots with each symbolic key replaced by `f`'s image of it.
    pub(super) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            now: self.now.map_exprs(f),
            loaded: self.loaded.map_exprs(f),
        }
    }

    /// The slots of `account` the transaction has loaded, warm or not, which forge's
    /// journal holds.
    pub(super) fn slots(&self, account: Address) -> Vec<Word> {
        self.loaded.slots(account)
    }

    pub(super) fn touch(&mut self, account: Address, key: Word) {
        self.now.touch(account, key);
        self.loaded.touch(account, key);
    }

    /// The Bool that `account`'s slot at `key` is still cold.
    fn cold(
        &self,
        pool: &mut ExprPool,
        account: Address,
        key: Word,
        bounds: &mut dyn alias::Bounds,
    ) -> ExprId {
        self.now.cold(pool, account, key, bounds)
    }
}

impl AccessSet {
    fn union(&self, other: &Self) -> Self {
        Self {
            concrete: self.concrete.clone().union(other.concrete.clone()),
            symbolic: self.symbolic.clone().union(other.symbolic.clone()),
        }
    }
}

impl Arbitrary {
    /// This mark with each expression replaced by `f`'s image of it.
    pub(super) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            epoch: self.epoch,
            overwrite: self.overwrite,
            values: self.values.map(&mut *f),
            generated: self.generated.map_exprs(f),
            explicit: self.explicit.map_exprs(f),
            copies: self
                .copies
                .iter()
                .map(|(&copy, explicit)| (copy, explicit.map_exprs(f)))
                .collect(),
        }
    }
}

impl AccessSet {
    fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            concrete: self.concrete.clone(),
            symbolic: self
                .symbolic
                .iter()
                .map(|&(account, key)| (account, f(key)))
                .collect(),
        }
    }

    fn slots(&self, account: Address) -> Vec<Word> {
        let concrete = self
            .concrete
            .iter()
            .filter(|&&(at, _)| at == account)
            .map(|&(_, slot)| Word::Concrete(slot));
        let symbolic = self
            .symbolic
            .iter()
            .filter(|&&(at, _)| at == account)
            .map(|&(_, slot)| Word::Symbolic(slot));
        concrete.chain(symbolic).collect()
    }

    fn touch(&mut self, account: Address, key: Word) {
        match key {
            Word::Concrete(key) => {
                self.concrete.insert((account, key));
            }
            Word::Symbolic(key) => {
                self.symbolic.insert((account, key));
            }
        }
    }

    fn cold(
        &self,
        pool: &mut ExprPool,
        account: Address,
        key: Word,
        bounds: &mut dyn alias::Bounds,
    ) -> ExprId {
        let mut accessed: Vec<ExprId> = Vec::new();
        match key {
            Word::Concrete(key) => {
                if self.concrete.contains(&(account, key)) {
                    return pool.bool_const(false);
                }
            }
            Word::Symbolic(_) => accessed.extend(
                self.concrete
                    .iter()
                    .filter(|(at, _)| *at == account)
                    .map(|&(_, slot)| pool.word(slot)),
            ),
        }
        accessed.extend(
            self.symbolic
                .iter()
                .filter(|(at, _)| *at == account)
                .map(|&(_, slot)| slot),
        );
        let key = key.expr(pool);
        let mut cold = pool.bool_const(true);
        for accessed in accessed {
            let same = well_sorted(alias::slot_eq(pool, key, accessed, bounds));
            let other = well_sorted(pool.not(same));
            cold = well_sorted(pool.and(cold, other));
        }
        cold
    }
}

impl Machine {
    /// `setArbitraryStorage(account, overwrite)`: a mark that forgets the values generated
    /// and the slots stored since any earlier one.
    pub(super) fn mark_arbitrary(&mut self, account: Address, overwrite: bool) {
        let epoch = self.marks;
        self.marks += 1;
        let copies = self
            .arbitrary
            .get(&account)
            .map_or_default(|marked| marked.copies.clone());
        self.arbitrary.insert(
            account,
            Arbitrary {
                epoch,
                overwrite,
                values: None,
                generated: Slots::default(),
                explicit: Slots::default(),
                copies,
            },
        );
    }

    /// After `copyStorage` from `from` to `to`: if `from` is marked, `to` reads its
    /// generated values from now on, with the slots `vm.store` set at `from` as its own.
    pub(super) fn mark_copy(&mut self, from: Address, to: Address) {
        let Some(explicit) = self
            .arbitrary
            .get(&from)
            .map(|marked| marked.explicit.clone())
        else {
            return;
        };
        if let Some(before) = self.copy_source(to)
            && let Some(marked) = self.arbitrary.get_mut(&before)
        {
            marked.copies.remove(&to);
        }
        if let Some(marked) = self.arbitrary.get_mut(&from) {
            marked.copies.insert(to, explicit);
        }
    }

    /// The marked account whose storage `copyStorage` last copied to `account`.
    pub(super) fn copy_source(&self, account: Address) -> Option<Address> {
        self.arbitrary
            .iter()
            .find(|(_, marked)| marked.copies.contains_key(&account))
            .map(|(&source, _)| source)
    }

    /// A `vm.store` at `key`: a slot of a marked account, or of a copy of one, keeps the
    /// value stored.
    pub(super) fn store_explicit(&mut self, pool: &mut ExprPool, account: Address, key: Word) {
        self.world.warm.touch(account, key);
        let always = pool.bool_const(true);
        if let Some(marked) = self.arbitrary.get_mut(&account) {
            marked.explicit.insert(pool, key, always);
        } else if let Some(source) = self.copy_source(account)
            && let Some(explicit) = self
                .arbitrary
                .get_mut(&source)
                .and_then(|marked| marked.copies.get_mut(&account))
        {
            explicit.insert(pool, key, always);
        }
    }

    /// What a read of `account`'s slot at `key`, which holds `value`, by `SLOAD` or, unless
    /// `sload`, `vm.load`, gives, and leaves stored there; it warms the slot.
    pub(super) fn load_arbitrary(
        &mut self,
        pool: &mut ExprPool,
        account: Address,
        key: Word,
        value: Word,
        sload: bool,
    ) -> Result<Word, Exit> {
        let Some(marked) = self.arbitrary.get(&account) else {
            if let Some(source) = self.copy_source(account) {
                return self.load_copied(pool, account, key, value, source);
            }
            self.world.warm.touch(account, key);
            return Ok(value);
        };
        let explicit = marked.explicit.holds(
            pool,
            key,
            &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
        );
        if pool.bool_value(explicit) == Some(true) {
            self.world.warm.touch(account, key);
            return Ok(value);
        }
        let cold = self.world.warm.cold(
            pool,
            account,
            key,
            &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
        );
        self.world.warm.touch(account, key);
        let (stored, zero) = (value.expr(pool), pool.word(U256::ZERO));
        let is_zero = well_sorted(pool.eq(stored, zero));
        let cold_zero = well_sorted(pool.and(cold, is_zero));
        let overwrite = if sload && marked.overwrite {
            let generated = marked.generated.holds(
                pool,
                key,
                &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
            );
            well_sorted(pool.not(generated))
        } else {
            pool.bool_const(false)
        };
        let fires = well_sorted(pool.or(cold_zero, overwrite));
        let kept = well_sorted(pool.not(explicit));
        let trigger = well_sorted(pool.and(kept, fires));
        if pool.bool_value(trigger) == Some(false) {
            return Ok(value);
        }
        let Some(generated) = self.generate(pool, account, key, trigger) else {
            return Ok(value);
        };
        let read = well_sorted(pool.ite(trigger, generated, stored));
        let read = Word::from_expr(pool, read);
        self.world
            .storage
            .entry(account)
            .or_insert_with(Storage::zero)
            .store(key, read);
        Ok(read)
    }

    /// The value `marked`'s mark generates at `key`, recorded as generated under `when`;
    /// `None` if `marked` isn't marked.
    fn generate(
        &mut self,
        pool: &mut ExprPool,
        marked: Address,
        key: Word,
        when: ExprId,
    ) -> Option<ExprId> {
        let mark = self.arbitrary.get(&marked)?;
        let epoch = mark.epoch;
        let values = mark.values.unwrap_or_else(|| {
            pool.fresh_var(
                &format!("arbitrary_{marked}_{epoch}"),
                Sort::Array {
                    index: Width::WORD,
                    value: Width::WORD,
                },
            )
        });
        let new = match key {
            Word::Concrete(key) => !mark.generated.concrete.contains_key(&key),
            Word::Symbolic(_) => true,
        };
        if new {
            self.created.push_back(Created::ArbitraryStorage {
                address: marked,
                slot: key,
                epoch,
                values,
            });
        }
        if let Some(mark) = self.arbitrary.get_mut(&marked) {
            mark.values = Some(values);
            mark.generated.insert(pool, key, when);
        }
        let key_expr = key.expr(pool);
        Some(well_sorted(pool.select(values, key_expr)))
    }

    /// [`Machine::load_arbitrary`] at `account`, a copy of marked `source`'s storage.
    /// Stuck where whether the source has a value yet is undecided, as that decides
    /// whether its slot turns warm.
    fn load_copied(
        &mut self,
        pool: &mut ExprPool,
        account: Address,
        key: Word,
        value: Word,
        source: Address,
    ) -> Result<Word, Exit> {
        let Some(mark) = self.arbitrary.get(&source) else {
            self.world.warm.touch(account, key);
            return Ok(value);
        };
        let explicit = match mark.copies.get(&account) {
            Some(explicit) => explicit.holds(
                pool,
                key,
                &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
            ),
            None => pool.bool_const(false),
        };
        let had = mark.generated.holds(
            pool,
            key,
            &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
        );
        let cold = self.world.warm.cold(
            pool,
            account,
            key,
            &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
        );
        self.world.warm.touch(account, key);
        if pool.bool_value(explicit) == Some(true) {
            return Ok(value);
        }
        let (stored, zero) = (value.expr(pool), pool.word(U256::ZERO));
        let is_zero = well_sorted(pool.eq(stored, zero));
        let cold_zero = well_sorted(pool.and(cold, is_zero));
        let kept = well_sorted(pool.not(explicit));
        let trigger = well_sorted(pool.and(kept, cold_zero));
        if pool.bool_value(trigger) == Some(false) {
            return Ok(value);
        }
        let lacked = well_sorted(pool.not(had));
        let first = well_sorted(pool.and(trigger, lacked));
        let Some(first) = pool.bool_value(first) else {
            return Err(Exit::Stuck(StuckReason::CopyArbitraryStorage));
        };
        let Some(generated) = self.generate(pool, source, key, trigger) else {
            return Ok(value);
        };
        if first {
            let generated = Word::from_expr(pool, generated);
            self.world
                .storage
                .entry(source)
                .or_insert_with(Storage::zero)
                .store(key, generated);
            self.world.warm.touch(source, key);
        }
        let read = well_sorted(pool.ite(trigger, generated, stored));
        let read = Word::from_expr(pool, read);
        self.world
            .storage
            .entry(account)
            .or_insert_with(Storage::zero)
            .store(key, read);
        Ok(read)
    }
}
