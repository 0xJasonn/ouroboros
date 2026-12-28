//! One account's storage on one path: writes at concrete keys in a map, and once a key
//! is symbolic, every later write in a chain. A symbolic key may alias any slot, so a
//! read checks the chain, newest first, before the map and the initial storage.

use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use alloy_primitives::{Address, U256};
use imbl::{OrdMap, Vector};
use ouroboros_expr::{ExprId, ExprPool, FunId, Sort, Width};

use crate::alias;
use crate::word::{Word, well_sorted};

/// What storage holds before the run: fixed values (zero elsewhere), a fork account's
/// values known so far (the chain's elsewhere), or an unknown array, so that a result holds
/// for every starting state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitialStorage {
    Concrete(BTreeMap<U256, U256>),
    Fork(BTreeMap<U256, U256>),
    Symbolic,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Initial {
    Concrete(Rc<BTreeMap<U256, U256>>),
    /// An array from words to words.
    Symbolic(ExprId),
}

/// The most slots with a value of their own that a read at a symbolic key over concrete
/// initial storage compares with; past it the path is stuck with [`SlotLimit`]. Reading
/// a base array instead left every slot's hash to the solver, which timed out on 20 such
/// reads over 16 slots, while comparisons proved 20 reads over 1,024 slots in 44 s of
/// solver time. Above that the solver's time grows faster than the slots (quadratic from
/// 256 to 1,024), so the cap sits where an easy property still passes (4,096 slots:
/// 10 s) and a harder one may come back unknown.
pub const MAX_BASE_ENTRIES: usize = 4096;

/// A read at a symbolic key that may equal more than [`MAX_BASE_ENTRIES`] slots with a
/// value of their own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotLimit;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Storage {
    initial: Initial,
    /// Writes at concrete keys from before the chain started.
    slots: OrdMap<U256, Word>,
    /// Every write since the first one at a symbolic key, oldest first.
    chain: Vector<(Word, Word)>,
    /// For each concrete key in the chain, its newest write there.
    newest: OrdMap<U256, usize>,
    /// The positions in the chain of writes at symbolic keys, ascending.
    symbolic_keys: Vector<usize>,
    /// A fork's account: the initial map holds only the slots fetched so far, so a concrete
    /// key must be [`Storage::seed`]ed before it is read, and a symbolic key reads
    /// [`fork_slots`] where it equals none of them.
    remote: Option<Address>,
}

impl Storage {
    /// Storage starting as `initial`; a symbolic start is a fresh array named `name#n`. A
    /// fork's slots are known values only here: [`Storage::of_account`] makes the rest read
    /// from the fork.
    pub(crate) fn new(pool: &mut ExprPool, initial: &InitialStorage, name: &str) -> Self {
        let initial = match initial {
            InitialStorage::Concrete(slots) | InitialStorage::Fork(slots) => {
                Initial::Concrete(Rc::new(slots.clone()))
            }
            InitialStorage::Symbolic => Initial::Symbolic(pool.fresh_var(
                name,
                Sort::Array {
                    index: Width::WORD,
                    value: Width::WORD,
                },
            )),
        };
        Self {
            initial,
            slots: OrdMap::new(),
            chain: Vector::new(),
            newest: OrdMap::new(),
            symbolic_keys: Vector::new(),
            remote: None,
        }
    }

    /// `account`'s storage starting as `initial`: on a fork, a slot `initial` doesn't hold is
    /// fetched, not zero.
    pub(crate) fn of_account(
        pool: &mut ExprPool,
        account: Address,
        initial: &InitialStorage,
    ) -> Self {
        let storage = Self::new(pool, initial, "storage");
        match initial {
            InitialStorage::Fork(_) => Self {
                remote: Some(account),
                ..storage
            },
            InitialStorage::Concrete(_) | InitialStorage::Symbolic => storage,
        }
    }

    /// This storage with each expression it holds replaced by `f`'s image of it. With an
    /// `f` that records its argument and returns it, it lists them.
    pub(crate) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        let initial = match &self.initial {
            Initial::Concrete(slots) => Initial::Concrete(Rc::clone(slots)),
            Initial::Symbolic(array) => Initial::Symbolic(f(*array)),
        };
        Self {
            initial,
            slots: self
                .slots
                .iter()
                .map(|(&key, &value)| (key, value.map_expr(f)))
                .collect(),
            chain: self
                .chain
                .iter()
                .map(|&(key, value)| (key.map_expr(f), value.map_expr(f)))
                .collect(),
            newest: self.newest.clone(),
            symbolic_keys: self.symbolic_keys.clone(),
            remote: self.remote,
        }
    }

    /// This storage with each expression it holds replaced by `f`'s image of it, its
    /// writes made again in order: a key whose image is a constant then goes in the map,
    /// or is the newest write there, as if it had been written concrete. With
    /// `drop_write_backs`, a write of what the slot then reads is left out, as `SSTORE`
    /// leaves it out.
    pub(crate) fn replayed(
        &self,
        pool: &mut ExprPool,
        f: &mut impl FnMut(ExprId) -> ExprId,
        drop_write_backs: bool,
    ) -> Self {
        let mut replayed = Self {
            initial: match &self.initial {
                Initial::Concrete(slots) => Initial::Concrete(Rc::clone(slots)),
                Initial::Symbolic(array) => Initial::Symbolic(f(*array)),
            },
            slots: OrdMap::new(),
            chain: Vector::new(),
            newest: OrdMap::new(),
            symbolic_keys: Vector::new(),
            remote: self.remote,
        };
        for (key, value) in self.writes() {
            let (key, value) = (key.map_folded(pool, f), value.map_folded(pool, f));
            if drop_write_backs
                && replayed.load(pool, key, &mut alias::PathFacts::new(&[])) == Ok(value)
            {
                continue;
            }
            replayed.store(key, value);
        }
        replayed
    }

    /// This storage without the concrete writes that left a slot as it started, which
    /// reads the same: a slot written back to its value before any symbolic key compares
    /// equal to one never written. With symbolic keys written, the chain stays as it is.
    pub(crate) fn canonical(&self) -> Self {
        let Initial::Concrete(initial) = &self.initial else {
            return self.clone();
        };
        if !self.chain.is_empty() {
            return self.clone();
        }
        let slots = self
            .slots
            .iter()
            .filter(|&(key, &value)| {
                value != Word::Concrete(initial.get(key).copied().unwrap_or_default())
            })
            .map(|(&key, &value)| (key, value))
            .collect();
        Self {
            slots,
            ..self.clone()
        }
    }

    /// Feeds `hasher` what this storage holds past its start, by content: a symbolic start,
    /// the slots written at concrete keys and the chain, each word by `word`. Concrete
    /// starts aren't fed: the states one run compares share them.
    pub(crate) fn hash_content(&self, hasher: &mut impl Hasher, word: &impl Fn(Word) -> u64) {
        match &self.initial {
            Initial::Concrete(_) => 0u8.hash(hasher),
            Initial::Symbolic(array) => (1u8, word(Word::Symbolic(*array))).hash(hasher),
        }
        for (key, &value) in &self.slots {
            (key, word(value)).hash(hasher);
        }
        for &(key, value) in &self.chain {
            (word(key), word(value)).hash(hasher);
        }
    }

    /// Whether `self` and `other` start the same: then they read the same everywhere if
    /// they do at every key either wrote, since every other key reads the start.
    pub(crate) fn same_start(&self, other: &Self) -> bool {
        self.initial == other.initial
    }

    /// Whether every slot reads zero as nothing was ever written: what an account without
    /// storage reads.
    pub(crate) fn is_untouched_zero(&self) -> bool {
        self.remote.is_none()
            && matches!(&self.initial, Initial::Concrete(initial) if initial.is_empty())
            && self.slots.is_empty()
            && self.chain.is_empty()
    }

    /// Storage that starts as zero everywhere, as transient storage does.
    pub(crate) fn zero() -> Self {
        Self {
            initial: Initial::Concrete(Rc::default()),
            slots: OrdMap::new(),
            chain: Vector::new(),
            newest: OrdMap::new(),
            symbolic_keys: Vector::new(),
            remote: None,
        }
    }

    /// The storage of `account`, fetched from a fork, none of its slots fetched yet.
    pub(crate) fn remote(account: Address) -> Self {
        Self {
            remote: Some(account),
            ..Self::zero()
        }
    }

    /// Whether `key` must be fetched before it is read: a fork's account whose initial
    /// slots don't have it yet.
    pub(crate) fn unseeded(&self, key: U256) -> bool {
        self.remote.is_some()
            && matches!(&self.initial, Initial::Concrete(initial) if !initial.contains_key(&key))
    }

    /// The fork's account whose unfetched slots a symbolic key could read, if this is one.
    fn unfetched(&self) -> Option<Address> {
        self.remote
            .filter(|_| matches!(self.initial, Initial::Concrete(_)))
    }

    /// Whether a symbolic key reads slots not fetched from the fork.
    pub(crate) fn reads_unfetched(&self) -> bool {
        self.unfetched().is_some()
    }

    /// Records `value` as slot `key`'s value on the chain, before any write.
    pub(crate) fn seed(&mut self, key: U256, value: U256) {
        if let Initial::Concrete(initial) = &mut self.initial {
            Rc::make_mut(initial).insert(key, value);
        }
    }

    /// Storage that reads a fresh array named `name#n` everywhere, as Kontrol's
    /// `symbolicStorage` leaves an account's, whatever it held before; with the array.
    pub(crate) fn symbolic(pool: &mut ExprPool, name: &str) -> (Self, ExprId) {
        let array = pool.fresh_var(
            name,
            Sort::Array {
                index: Width::WORD,
                value: Width::WORD,
            },
        );
        let storage = Self {
            initial: Initial::Symbolic(array),
            ..Self::zero()
        };
        (storage, array)
    }

    /// Makes every slot the path hasn't written read a fresh array named `name#n`, as
    /// halmos's `enableSymbolicStorage` does; writes keep their values. Returns the array
    /// and the keys written, which keep theirs, or `None` for storage that is symbolic
    /// already, which stays as it is.
    pub(crate) fn make_symbolic(
        &mut self,
        pool: &mut ExprPool,
        name: &str,
    ) -> Option<(ExprId, Vec<Word>)> {
        let Initial::Concrete(_) = self.initial else {
            return None;
        };
        let array = pool.fresh_var(
            name,
            Sort::Array {
                index: Width::WORD,
                value: Width::WORD,
            },
        );
        self.initial = Initial::Symbolic(array);
        let kept = self
            .slots
            .keys()
            .map(|&key| Word::Concrete(key))
            .chain(self.chain.iter().map(|&(key, _)| key))
            .collect();
        Some((array, kept))
    }

    /// The value at `key`. Each earlier write it may alias is compared by
    /// [`alias::slot_eq`], with `bounds` from the path: a decided comparison picks or skips
    /// the write, the rest become `ite`s for the solver.
    ///
    /// # Errors
    ///
    /// [`SlotLimit`] when the key is symbolic and may equal too many of the initial slots.
    pub fn load(
        &self,
        pool: &mut ExprPool,
        key: Word,
        bounds: &mut dyn alias::Bounds,
    ) -> Result<Word, SlotLimit> {
        // A concrete key reads its newest write, or the base, unless a newer write at a
        // symbolic key aliases it; a symbolic key may alias any write.
        let (candidates, newest): (Vec<usize>, _) = match key {
            Word::Concrete(key) => {
                let newest = self.newest.get(&key).copied();
                let after = newest.map_or(0, |newest| newest + 1);
                let newer = self
                    .symbolic_keys
                    .iter()
                    .rev()
                    .copied()
                    .take_while(|&position| position >= after)
                    .collect();
                (newer, newest)
            }
            Word::Symbolic(_) => ((0..self.chain.len()).rev().collect(), None),
        };
        let mut newer = Vec::new();
        let mut value = newest
            .and_then(|newest| self.chain.get(newest))
            .map(|&(_, v)| v);
        for position in candidates {
            let Some(&(written, stored)) = self.chain.get(position) else {
                continue;
            };
            let (written, sym_key) = (written.expr(pool), key.expr(pool));
            let same = well_sorted(alias::slot_eq(pool, written, sym_key, bounds));
            let decided = pool.bool_value(same).or_else(|| bounds.decided(pool, same));
            match decided {
                Some(true) => {
                    value = Some(stored);
                    break;
                }
                Some(false) => {}
                None => newer.push((same, stored)),
            }
        }
        let mut value = match value {
            Some(value) => value,
            None => self.load_base(pool, key, bounds)?,
        };
        for &(same, stored) in newer.iter().rev() {
            let (stored, older) = (stored.expr(pool), value.expr(pool));
            let picked = well_sorted(pool.ite(same, stored, older));
            value = Word::from_expr(pool, picked);
        }
        Ok(value)
    }

    pub(crate) fn store(&mut self, key: Word, value: Word) {
        match key {
            Word::Concrete(key) if self.chain.is_empty() => {
                self.slots.insert(key, value);
            }
            Word::Concrete(key) => {
                self.newest.insert(key, self.chain.len());
                self.chain.push_back((Word::Concrete(key), value));
            }
            Word::Symbolic(_) => {
                self.symbolic_keys.push_back(self.chain.len());
                self.chain.push_back((key, value));
            }
        }
    }

    /// Whether the storage started as a symbolic array, so slots never written are symbolic.
    pub(crate) fn starts_symbolic(&self) -> bool {
        matches!(self.initial, Initial::Symbolic(_))
    }

    /// Every slot with a value of its own, by ascending key: the initial concrete slots
    /// with the path's writes over them. `None` once a write at a symbolic key started the
    /// chain, since then the keys aren't known.
    pub(crate) fn snapshot_slots(&self) -> Option<Vec<(U256, Word)>> {
        // A fork's slots not fetched yet aren't known either.
        if !self.chain.is_empty() || self.unfetched().is_some() {
            return None;
        }
        let mut slots: BTreeMap<U256, Word> = match &self.initial {
            Initial::Concrete(initial) => initial
                .iter()
                .map(|(&key, &value)| (key, Word::Concrete(value)))
                .collect(),
            Initial::Symbolic(_) => BTreeMap::new(),
        };
        slots.extend(self.slots.iter().map(|(&key, &value)| (key, value)));
        Some(slots.into_iter().collect())
    }

    /// The keys written on this path, in the order they were first written: the map's in
    /// ascending order, then the chain's. A key may appear twice.
    pub fn written_keys(&self) -> Vec<Word> {
        let mut keys: Vec<Word> = self.slots.keys().map(|&key| Word::Concrete(key)).collect();
        keys.extend(self.chain.iter().map(|&(key, _)| key));
        keys
    }

    /// The path's writes as key and value: the map's by ascending key, then the chain's in
    /// the order they were made.
    pub fn writes(&self) -> Vec<(Word, Word)> {
        let mut writes: Vec<(Word, Word)> = self
            .slots
            .iter()
            .map(|(&key, &value)| (Word::Concrete(key), value))
            .collect();
        writes.extend(self.chain.iter().copied());
        writes
    }

    /// The value at `key` in the map over the initial storage, ignoring the chain.
    fn load_base(
        &self,
        pool: &mut ExprPool,
        key: Word,
        bounds: &mut dyn alias::Bounds,
    ) -> Result<Word, SlotLimit> {
        if let Word::Concrete(key) = key {
            if let Some(&value) = self.slots.get(&key) {
                return Ok(value);
            }
            return Ok(match &self.initial {
                Initial::Concrete(slots) => {
                    Word::Concrete(slots.get(&key).copied().unwrap_or(U256::ZERO))
                }
                Initial::Symbolic(array) => {
                    let index = pool.word(key);
                    let value = well_sorted(pool.select(*array, index));
                    Word::from_expr(pool, value)
                }
            });
        }
        let index = key.expr(pool);
        let mut array = match &self.initial {
            Initial::Concrete(initial) => return self.base_ite(pool, initial, index, bounds),
            Initial::Symbolic(array) => *array,
        };
        for (&key, &value) in &self.slots {
            let (key, value) = (pool.word(key), value.expr(pool));
            array = well_sorted(pool.store(array, key, value));
        }
        let value = well_sorted(pool.select(array, index));
        Ok(Word::from_expr(pool, value))
    }

    /// The value at the symbolic `key` over the concrete `initial` storage, as `ite`s
    /// over the slots with a value of their own that it may equal, compared by
    /// [`alias::slot_eq`]. That keeps hashes out of the comparisons where the keys decode.
    /// Two distinct concrete slots never both equal the key, so their order doesn't
    /// matter. [`SlotLimit`] past [`MAX_BASE_ENTRIES`] candidates.
    fn base_ite(
        &self,
        pool: &mut ExprPool,
        initial: &BTreeMap<U256, U256>,
        key: ExprId,
        bounds: &mut dyn alias::Bounds,
    ) -> Result<Word, SlotLimit> {
        // The path's writes override the initial values first; only then is a zero, what
        // a slot without a value holds anyway, left out. A fork's account holds the
        // unfetched rest, so there a fetched zero is a value of its own.
        let unfetched = self.unfetched();
        let mut merged: BTreeMap<U256, Word> = initial
            .iter()
            .map(|(&slot, &value)| (slot, Word::Concrete(value)))
            .collect();
        merged.extend(self.slots.iter().map(|(&slot, &value)| (slot, value)));
        let mut candidates = Vec::new();
        for (slot, value) in merged {
            if unfetched.is_none() && value == Word::Concrete(U256::ZERO) {
                continue;
            }
            let slot = pool.word(slot);
            let same = well_sorted(alias::slot_eq(pool, slot, key, bounds));
            match pool.bool_value(same).or_else(|| bounds.decided(pool, same)) {
                Some(true) => return Ok(value),
                Some(false) => {}
                None => candidates.push((same, value)),
            }
            if candidates.len() > MAX_BASE_ENTRIES {
                return Err(SlotLimit);
            }
        }
        let mut value = match unfetched {
            None => pool.word(U256::ZERO),
            Some(account) => {
                let unfetched = fork_slots(pool, account);
                well_sorted(pool.apply(unfetched, &[key]))
            }
        };
        for (same, stored) in candidates.into_iter().rev() {
            let stored = stored.expr(pool);
            value = well_sorted(pool.ite(same, stored, value));
        }
        Ok(Word::from_expr(pool, value))
    }
}

const FORK_SLOTS: &str = "fork_slots_";

/// The slots of the fork's `account` that no path has fetched, as an unknown function from
/// key to value: the real storage is one of its interpretations, so a query unsat with it
/// has no real model, and a model's wrong values are pinned to fetched ones
/// ([`fork_slots_account`]). One per account, the same on every path.
pub fn fork_slots(pool: &mut ExprPool, account: Address) -> FunId {
    let word = Sort::BitVec(Width::WORD);
    #[expect(
        clippy::expect_used,
        reason = "a name is only ever declared with this one signature"
    )]
    pool.declare_fun(&format!("{FORK_SLOTS}{account:x}"), vec![word], word)
        .expect("one signature per name")
}

/// The account whose unfetched slots `fun` is, if it is a [`fork_slots`] function.
pub fn fork_slots_account(pool: &ExprPool, fun: FunId) -> Option<Address> {
    pool.fun(fun).name.strip_prefix(FORK_SLOTS)?.parse().ok()
}

#[cfg(test)]
mod tests {
    use ouroboros_expr::{Evaluator, Model, Value};

    use super::*;

    fn word(value: u64) -> Word {
        Word::Concrete(U256::from(value))
    }

    fn concrete(slots: &[(u64, u64)]) -> InitialStorage {
        InitialStorage::Concrete(
            slots
                .iter()
                .map(|&(key, value)| (U256::from(key), U256::from(value)))
                .collect(),
        )
    }

    /// `value` under the model that sets the variable `var` to `at`.
    fn eval_with(pool: &ExprPool, value: Word, var: ExprId, at: u64) -> U256 {
        let Word::Symbolic(id) = value else {
            return value.concrete().unwrap();
        };
        let mut model = Model::new();
        let var = pool.free_vars(var).into_iter().next().unwrap();
        model
            .assign(pool, var, Value::word(U256::from(at)))
            .unwrap();
        match Evaluator::new(pool, &model).eval(id) {
            Value::Bv { value, width: _ } => value,
            other @ (Value::Bool(_) | Value::Array(_)) => panic!("a word evaluated to {other:?}"),
        }
    }

    fn symbol(pool: &mut ExprPool, name: &str) -> ExprId {
        pool.fresh_var(name, Sort::BitVec(Width::WORD))
    }

    #[test]
    fn concrete_keys_stay_concrete() {
        let mut pool = ExprPool::new();
        let mut storage = Storage::new(&mut pool, &concrete(&[(1, 10)]), "storage");
        storage.store(word(2), word(20));
        assert_eq!(
            storage
                .load(&mut pool, word(1), &mut alias::NoFacts)
                .unwrap(),
            word(10)
        );
        assert_eq!(
            storage
                .load(&mut pool, word(2), &mut alias::NoFacts)
                .unwrap(),
            word(20)
        );
        assert_eq!(
            storage
                .load(&mut pool, word(3), &mut alias::NoFacts)
                .unwrap(),
            word(0)
        );
        storage.store(word(1), word(11));
        assert_eq!(
            storage
                .load(&mut pool, word(1), &mut alias::NoFacts)
                .unwrap(),
            word(11)
        );
        assert!(pool.is_empty(), "nothing symbolic was built");
    }

    #[test]
    fn a_symbolic_start_reads_one_value_per_slot() {
        let mut pool = ExprPool::new();
        let storage = Storage::new(&mut pool, &InitialStorage::Symbolic, "storage");
        let first = storage
            .load(&mut pool, word(5), &mut alias::NoFacts)
            .unwrap();
        assert_eq!(
            storage
                .load(&mut pool, word(5), &mut alias::NoFacts)
                .unwrap(),
            first
        );
        assert_ne!(
            storage
                .load(&mut pool, word(6), &mut alias::NoFacts)
                .unwrap(),
            first
        );
        assert!(first.concrete().is_none());
    }

    #[test]
    fn a_symbolic_key_aliases_the_slots_it_may_equal() {
        let mut pool = ExprPool::new();
        let mut storage = Storage::new(&mut pool, &concrete(&[(3, 30)]), "storage");
        let x = symbol(&mut pool, "x");
        storage.store(Word::Symbolic(x), word(5));
        let three = storage
            .load(&mut pool, word(3), &mut alias::NoFacts)
            .unwrap();
        assert_eq!(eval_with(&pool, three, x, 3), U256::from(5u8));
        assert_eq!(eval_with(&pool, three, x, 4), U256::from(30u8));
        // A concrete store after it decides that slot, but not the others.
        storage.store(word(3), word(31));
        assert_eq!(
            storage
                .load(&mut pool, word(3), &mut alias::NoFacts)
                .unwrap(),
            word(31)
        );
        let four = storage
            .load(&mut pool, word(4), &mut alias::NoFacts)
            .unwrap();
        assert_eq!(eval_with(&pool, four, x, 4), U256::from(5u8));
        assert_eq!(eval_with(&pool, four, x, 3), U256::ZERO);
    }

    #[test]
    fn the_newest_write_wins_whatever_its_key() {
        let mut pool = ExprPool::new();
        let mut storage = Storage::new(&mut pool, &concrete(&[]), "storage");
        let x = symbol(&mut pool, "x");
        storage.store(word(3), word(1));
        storage.store(Word::Symbolic(x), word(9));
        storage.store(word(7), word(2));
        let three = storage
            .load(&mut pool, word(3), &mut alias::NoFacts)
            .unwrap();
        assert_eq!(eval_with(&pool, three, x, 3), U256::from(9u8));
        assert_eq!(eval_with(&pool, three, x, 7), U256::from(1u8));
        // A symbolic key reads every write: here, the one at 7 is newer than x's.
        let y = symbol(&mut pool, "y");
        let at_y = storage
            .load(&mut pool, Word::Symbolic(y), &mut alias::NoFacts)
            .unwrap();
        let at = |pool: &ExprPool, x_at: u64, y_at: u64| {
            let mut model = Model::new();
            for (var, value) in [(x, x_at), (y, y_at)] {
                let var = pool.free_vars(var).into_iter().next().unwrap();
                model
                    .assign(pool, var, Value::word(U256::from(value)))
                    .unwrap();
            }
            let Word::Symbolic(id) = at_y else {
                panic!("a load at a symbolic key is symbolic");
            };
            Evaluator::new(pool, &model).eval(id)
        };
        for (x_at, y_at, expected) in [(7, 7, 2u8), (5, 5, 9), (5, 3, 1), (5, 4, 0)] {
            assert_eq!(
                at(&pool, x_at, y_at),
                Value::word(U256::from(expected)),
                "x = {x_at}, y = {y_at}"
            );
        }
    }

    #[test]
    fn a_concrete_key_passes_only_newer_symbolic_writes() {
        let mut pool = ExprPool::new();
        let mut storage = Storage::new(&mut pool, &concrete(&[]), "storage");
        let x = symbol(&mut pool, "x");
        storage.store(Word::Symbolic(x), word(9));
        for key in 0..100 {
            storage.store(word(key), word(key + 1000));
        }
        // Slot 50's newest write is after x's, so the load needs no condition.
        assert_eq!(
            storage
                .load(&mut pool, word(50), &mut alias::NoFacts)
                .unwrap(),
            word(1050)
        );
        assert_eq!(storage.written_keys().len(), 101);
    }

    /// `keccak256(a . b)` of two words, as memory hands it the bytes.
    fn mapping_slot(pool: &mut ExprPool, a: ExprId, b: ExprId) -> ExprId {
        let mut bytes = Vec::new();
        for word in [a, b] {
            for byte in (0..32u16).rev() {
                bytes.push(pool.extract(byte * 8 + 7, byte * 8, word).unwrap());
            }
        }
        pool.keccak(&bytes).unwrap()
    }

    fn concrete_slot(pool: &mut ExprPool, key: u64, slot: u64) -> U256 {
        let (key, slot) = (pool.word(U256::from(key)), pool.word(U256::from(slot)));
        let hash = mapping_slot(pool, key, slot);
        pool.const_value(hash).unwrap()
    }

    fn applies_keccak(pool: &ExprPool, id: ExprId) -> bool {
        pool.reachable(id).into_iter().any(|term| {
            matches!(pool.node(term), ouroboros_expr::Node::Apply { fun, .. }
                if pool.fun(*fun).interpretation == Some(ouroboros_expr::Interpretation::Keccak))
        })
    }

    #[test]
    fn a_symbolic_key_reads_concrete_slots_by_their_keys() {
        let mut pool = ExprPool::new();
        let (a, b) = (
            concrete_slot(&mut pool, 7, 0),
            concrete_slot(&mut pool, 9, 1),
        );
        let initial = InitialStorage::Concrete([(a, U256::from(5u8)), (b, U256::from(6u8))].into());
        let storage = Storage::new(&mut pool, &initial, "storage");
        let x = symbol(&mut pool, "x");
        let zero = pool.word(U256::ZERO);
        let key = mapping_slot(&mut pool, x, zero);
        let value = storage
            .load(&mut pool, Word::Symbolic(key), &mut alias::NoFacts)
            .unwrap();
        let Word::Symbolic(id) = value else {
            panic!("a read at a symbolic key is symbolic");
        };
        assert!(!applies_keccak(&pool, id), "compared by key, not by hash");
        // Slot b is another mapping's, so only x = 7 reads a value.
        for (at, expected) in [(7, 5u8), (9, 0), (8, 0)] {
            assert_eq!(
                eval_with(&pool, value, x, at),
                U256::from(expected),
                "x = {at}"
            );
        }
    }

    #[test]
    fn a_write_of_zero_overrides_the_initial_value() {
        let mut pool = ExprPool::new();
        let a = concrete_slot(&mut pool, 7, 0);
        let initial = InitialStorage::Concrete([(a, U256::from(5u8))].into());
        let mut storage = Storage::new(&mut pool, &initial, "storage");
        storage.store(Word::Concrete(a), word(0));
        let x = symbol(&mut pool, "x");
        let zero = pool.word(U256::ZERO);
        let key = mapping_slot(&mut pool, x, zero);
        let value = storage
            .load(&mut pool, Word::Symbolic(key), &mut alias::NoFacts)
            .unwrap();
        assert_eq!(eval_with(&pool, value, x, 7), U256::ZERO);
    }

    #[test]
    fn too_many_candidate_slots_end_the_path() {
        let mut pool = ExprPool::new();
        let slots = |pool: &mut ExprPool, count: u64| {
            let slots: BTreeMap<U256, U256> = (0..count)
                .map(|key| (concrete_slot(pool, key, 0), U256::from(key + 1)))
                .collect();
            Storage::new(pool, &InitialStorage::Concrete(slots), "storage")
        };
        let x = symbol(&mut pool, "x");
        let zero = pool.word(U256::ZERO);
        let key = Word::Symbolic(mapping_slot(&mut pool, x, zero));
        let at_cap = slots(&mut pool, MAX_BASE_ENTRIES as u64);
        let value = at_cap.load(&mut pool, key, &mut alias::NoFacts).unwrap();
        assert_eq!(eval_with(&pool, value, x, 3), U256::from(4u8));
        let past_cap = slots(&mut pool, MAX_BASE_ENTRIES as u64 + 1);
        assert_eq!(
            past_cap.load(&mut pool, key, &mut alias::NoFacts),
            Err(SlotLimit)
        );
    }

    #[test]
    fn transient_storage_starts_at_zero() {
        let mut pool = ExprPool::new();
        let mut transient = Storage::zero();
        assert_eq!(
            transient
                .load(&mut pool, word(1), &mut alias::NoFacts)
                .unwrap(),
            word(0)
        );
        transient.store(word(1), word(4));
        assert_eq!(
            transient
                .load(&mut pool, word(1), &mut alias::NoFacts)
                .unwrap(),
            word(4)
        );
    }

    /// A symbolic key over a fork's account reads a fetched slot where it equals one, a
    /// fetched zero included, and the account's unknown function everywhere else.
    #[test]
    fn a_symbolic_key_over_a_fork_account_reads_the_unfetched_slots_as_unknown() {
        let mut pool = ExprPool::new();
        let account = Address::with_last_byte(0xbb);
        let mut storage = Storage::remote(account);
        storage.seed(U256::ZERO, U256::from(7u8));
        storage.seed(U256::from(2u8), U256::ZERO);
        let x = symbol(&mut pool, "x");
        let value = storage
            .load(&mut pool, Word::Symbolic(x), &mut alias::NoFacts)
            .unwrap();
        let unfetched = fork_slots(&mut pool, account);
        let var = pool.free_vars(x).into_iter().next().unwrap();
        let read = |pool: &ExprPool, at: u64| {
            let mut model = Model::new();
            model
                .assign(pool, var, Value::word(U256::from(at)))
                .unwrap();
            for key in [2u8, 5] {
                model
                    .define(
                        pool,
                        unfetched,
                        vec![Value::word(U256::from(key))],
                        Value::word(U256::from(42u8)),
                    )
                    .unwrap();
            }
            match (value, Evaluator::new(pool, &model)) {
                (Word::Concrete(value), _) => value,
                (Word::Symbolic(id), mut evaluator) => match evaluator.eval(id) {
                    Value::Bv { value, width: _ } => value,
                    other @ (Value::Bool(_) | Value::Array(_)) => {
                        panic!("a word evaluated to {other:?}")
                    }
                },
            }
        };
        assert_eq!(read(&pool, 0), U256::from(7u8));
        assert_eq!(read(&pool, 2), U256::ZERO);
        assert_eq!(read(&pool, 5), U256::from(42u8));
        assert_eq!(fork_slots_account(&pool, unfetched), Some(account));
    }

    #[test]
    fn only_a_fork_slots_function_names_an_account() {
        let mut pool = ExprPool::new();
        let word = Sort::BitVec(Width::WORD);
        let other = pool.declare_fun("fork_slots", vec![word], word).unwrap();
        assert_eq!(fork_slots_account(&pool, other), None);
        let account = Address::repeat_byte(0xab);
        let unfetched = fork_slots(&mut pool, account);
        assert_eq!(fork_slots(&mut pool, account), unfetched);
        assert_eq!(fork_slots_account(&pool, unfetched), Some(account));
    }
}
