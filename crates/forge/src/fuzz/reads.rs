//! Read-set triggers: in Chimera assertion mode a property is only a target call, so a state
//! that breaks it fails only if a later call of the same chain is that property. Each
//! property's sampled runs record the slots it reads (`Trace::reading`, as U's ranking did in
//! 0ae313b); a call that changes one of those slots then runs the property on the state it
//! made ([`Reads::triggered`]).
//!
//! A property that reads more than [`MAX_READS`] slots triggers nothing: the chain tail
//! ([`super::TAIL_PERCENT`]) checks it instead, as it does a property no sampled run has read
//! yet. A zero-argument target whose own call changes state is an action, not a property: it
//! is neither triggered nor a tail.
//!
//! A slot is its account and key, a mapping entry's by the hash that places it, as
//! [`Keys`](super::keys::Keys) places writes: an entry's fields, up to [`MAX_FIELD`](ouroboros_concrete::MAX_FIELD) past it,
//! are one slot.

use alloy_primitives::{Address, U256};
use fixedbitset::FixedBitSet;
use ouroboros_concrete::{Pairs, Write};
use rustc_hash::FxHashMap;

/// The most slots a property may read and still be triggered by writes.
pub(super) const MAX_READS: usize = 64;

/// The runs recorded: one in this many of each property's, the first among them.
pub(super) const READ_EVERY: u64 = 8;

/// A storage slot: its account and its key, or for a mapping entry the hash that places it.
type Slot = (Address, U256);

/// What each property reads.
pub(super) struct Reads {
    /// By property, the slots its sampled runs read.
    slots: Vec<Vec<Slot>>,
    /// The properties that read more than [`MAX_READS`] slots or whose own call changed
    /// state: they trigger nothing and are no longer sampled.
    broad: FixedBitSet,
    /// Those whose own call changed state.
    acts: FixedBitSet,
    /// By slot, the properties that read it.
    readers: FxHashMap<Slot, FixedBitSet>,
    /// By property, how many times it has run, for [`Reads::sampled`].
    runs: Vec<u64>,
}

impl Reads {
    pub(super) fn new(properties: usize) -> Self {
        Self {
            slots: vec![Vec::new(); properties],
            broad: FixedBitSet::with_capacity(properties),
            acts: FixedBitSet::with_capacity(properties),
            readers: FxHashMap::default(),
            runs: vec![0; properties],
        }
    }

    /// Whether this run of property `property` records what it reads, counting it: never
    /// once it is broad.
    pub(super) fn sampled(&mut self, property: usize) -> bool {
        if self.broad.contains(property) {
            return false;
        }
        let Some(runs) = self.runs.get_mut(property) else {
            return false;
        };
        let sampled = runs.is_multiple_of(READ_EVERY);
        *runs += 1;
        sampled
    }

    /// Adds the slots in `reads` to what property `property` reads, mapping entries placed
    /// by `pairs`: past [`MAX_READS`], it is broad.
    pub(super) fn read(&mut self, property: usize, reads: &[(Address, U256)], pairs: &Pairs) {
        if self.broad.contains(property) {
            return;
        }
        let Some(own) = self.slots.get_mut(property) else {
            return;
        };
        for &(address, key) in reads {
            let slot = placed(address, key, pairs);
            if own.contains(&slot) {
                continue;
            }
            if own.len() == MAX_READS {
                self.drop_property(property);
                return;
            }
            own.push(slot);
            let readers = self.readers.entry(slot).or_default();
            readers.grow(property + 1);
            readers.insert(property);
        }
    }

    /// Property `property`'s own call changed state: it is an action, not a property.
    pub(super) fn acted(&mut self, property: usize) {
        self.acts.grow(property + 1);
        self.acts.insert(property);
        self.drop_property(property);
    }

    /// Takes property `property` out of the read sets for good.
    fn drop_property(&mut self, property: usize) {
        if let Some(own) = self.slots.get_mut(property) {
            for slot in own.drain(..) {
                if let Some(readers) = self.readers.get_mut(&slot) {
                    readers.set(property, false);
                }
            }
        }
        self.broad.grow(property + 1);
        self.broad.insert(property);
    }

    /// Whether `property` reads a few slots the campaign has seen: a write to one of them
    /// triggers it, and the chain tail leaves it alone.
    pub(super) fn narrow(&self, property: usize) -> bool {
        !self.broad.contains(property)
            && self
                .slots
                .get(property)
                .is_some_and(|slots| !slots.is_empty())
    }

    /// Whether the chain tail may end with `property`: it is neither narrow, which writes
    /// trigger, nor an action.
    pub(super) fn tail(&self, property: usize) -> bool {
        !self.narrow(property) && !self.acts.contains(property)
    }

    /// The properties one of whose slots `writes` changed, mapping entries placed by
    /// `pairs`.
    pub(super) fn triggered(&self, writes: &[Write], pairs: &Pairs) -> FixedBitSet {
        let mut triggered = FixedBitSet::new();
        if self.readers.is_empty() {
            return triggered;
        }
        for write in writes.iter().filter(|write| write.old != write.new) {
            if let Some(readers) = self.readers.get(&placed(write.address, write.key, pairs)) {
                triggered.union_with(readers);
            }
        }
        triggered
    }

    /// `name: 3 slots` for each property that read any, `broad` for one that reads too much,
    /// `acts` for an action, by `name`.
    pub(super) fn summary(&self, name: impl Fn(usize) -> String) -> String {
        let sizes: Vec<String> = (0..self.slots.len())
            .filter_map(|property| {
                let size = if self.acts.contains(property) {
                    String::from("acts")
                } else if self.broad.contains(property) {
                    String::from("broad")
                } else {
                    let read = self.slots.get(property).map_or(0, Vec::len);
                    if read == 0 {
                        return None;
                    }
                    format!("{read} slots")
                };
                Some(format!("{}: {size}", name(property)))
            })
            .collect();
        format!("property reads: {}", sizes.join(", "))
    }
}

/// The slot `key` of `address`, or the entry a hash of `pairs` places it in.
fn placed(address: Address, key: U256, pairs: &Pairs) -> Slot {
    pairs
        .of(address, key)
        .map_or((address, key), |pair| (address, pair.hash))
}

#[cfg(test)]
mod tests {
    use super::*;

    use ouroboros_concrete::{MAX_FIELD, Pair};

    fn at(n: u8) -> Address {
        Address::with_last_byte(n)
    }

    fn word(n: u64) -> U256 {
        U256::from(n)
    }

    fn write(address: Address, key: U256) -> Write {
        Write {
            address,
            key,
            old: U256::ZERO,
            new: word(1),
        }
    }

    fn reads(slots: impl IntoIterator<Item = u64>) -> Vec<(Address, U256)> {
        slots.into_iter().map(|n| (at(1), word(n))).collect()
    }

    /// A write to a slot a property read triggers it, and only it; a write that leaves the
    /// slot as it was, or to a slot no property read, triggers nothing.
    #[test]
    fn a_write_to_a_read_slot_triggers_its_property() {
        let mut properties = Reads::new(3);
        properties.read(0, &reads([1, 1, 2]), &Pairs::default());
        properties.read(1, &reads([2, 3]), &Pairs::default());
        assert!(properties.narrow(0) && properties.narrow(1) && !properties.narrow(2));
        let one = properties.triggered(&[write(at(1), word(1))], &Pairs::default());
        assert_eq!(one.ones().collect::<Vec<_>>(), [0]);
        let two = properties.triggered(&[write(at(1), word(2))], &Pairs::default());
        assert_eq!(two.ones().collect::<Vec<_>>(), [0, 1]);
        let unchanged = Write {
            old: word(1),
            ..write(at(1), word(1))
        };
        assert!(
            properties
                .triggered(&[unchanged], &Pairs::default())
                .is_clear()
        );
        assert!(
            properties
                .triggered(&[write(at(1), word(9))], &Pairs::default())
                .is_clear()
        );
        assert!(
            properties
                .triggered(&[write(at(2), word(1))], &Pairs::default())
                .is_clear()
        );
    }

    /// A property reading more than MAX_READS slots, or one whose own call acted, triggers
    /// nothing and is sampled no more; exactly MAX_READS is still narrow. The tail takes a
    /// broad property or one not read yet, never a narrow one or an action.
    #[test]
    fn a_broad_or_acting_property_triggers_nothing() {
        let mut broad = Reads::new(1);
        broad.read(0, &reads(0..=MAX_READS as u64), &Pairs::default());
        assert!(!broad.narrow(0) && !broad.sampled(0));
        assert!(
            broad
                .triggered(&[write(at(1), word(0))], &Pairs::default())
                .is_clear()
        );
        let mut narrow = Reads::new(1);
        narrow.read(0, &reads(1..=MAX_READS as u64), &Pairs::default());
        assert!(narrow.narrow(0));
        let mut acting = Reads::new(1);
        acting.read(0, &reads([1]), &Pairs::default());
        assert!(acting.sampled(0));
        assert!(!acting.tail(0));
        acting.acted(0);
        assert!(!acting.narrow(0) && !acting.sampled(0) && !acting.tail(0));
        assert!(broad.tail(0) && Reads::new(1).tail(0));
        assert!(
            acting
                .triggered(&[write(at(1), word(1))], &Pairs::default())
                .is_clear()
        );
        acting.read(0, &reads([1]), &Pairs::default());
        assert!(!acting.narrow(0));
    }

    /// A mapping entry is one slot, whatever field is read or written, and only in its own
    /// account; a property samples one run in READ_EVERY, the first among them.
    #[test]
    fn a_mapping_entrys_fields_are_one_slot_and_runs_are_sampled() {
        let hash = word(1 << 40);
        let pairs = Pairs::from_iter([Pair {
            address: at(1),
            hash,
            key: word(9),
            base: word(3),
        }]);
        let mut properties = Reads::new(2);
        properties.read(0, &[(at(1), hash), (at(1), hash + word(1))], &pairs);
        assert_eq!(properties.slots[0], [(at(1), hash)]);
        let field = [write(at(1), hash + word(2))];
        assert!(properties.triggered(&field, &pairs).contains(0));
        let past = [write(at(1), hash + U256::from(MAX_FIELD))];
        assert!(properties.triggered(&past, &pairs).is_clear());
        let elsewhere = [write(at(2), hash + word(2))];
        assert!(properties.triggered(&elsewhere, &pairs).is_clear());
        let sampled: Vec<u64> = (0..=2 * READ_EVERY)
            .filter(|_| properties.sampled(0))
            .collect();
        assert_eq!(sampled, [0, READ_EVERY, 2 * READ_EVERY]);
        assert!(properties.sampled(1) && !properties.sampled(1));
    }
}
