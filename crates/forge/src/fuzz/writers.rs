//! The calls that wrote each slot, for a call another needs made first (`unblock`).

use std::collections::VecDeque;
use std::collections::hash_map::Entry;
use std::hash::Hash;

use alloy_primitives::{Address, U256};
use ouroboros_concrete::Trace;
use rustc_hash::FxHashMap;

use super::Step;
use super::keys::{self, Mapping};

/// The most writers kept for one slot or mapping, the newest.
const MAX_WRITERS: usize = 4;

/// The most slots, and apart from them the most mappings, [`Writers`] keeps writers for: a
/// contract that writes a fresh slot on most calls, as a nonce bitmap does, would otherwise
/// hold a call for every call the campaign made.
const MAX_WRITTEN: usize = 4096;

/// The calls that changed each slot, with the value each wrote, and for each mapping the calls
/// that set an entry under a key one of their arguments held, with that leaf: each distinct
/// call once, the newest [`MAX_WRITERS`], for the newest [`MAX_WRITTEN`] slots and mappings.
/// Their states the campaign may have dropped since, so only the calls are kept.
#[derive(Default)]
pub(super) struct Writers {
    slots: Written<(Address, U256), U256>,
    mappings: Written<Mapping, usize>,
}

/// The writers of each key, with what each wrote, for the [`MAX_WRITTEN`] keys first written
/// most recently; `order` holds the keys oldest first, to drop the oldest.
struct Written<K, T> {
    writers: FxHashMap<K, Vec<(Step, T)>>,
    order: VecDeque<K>,
}

impl<K, T> Default for Written<K, T> {
    fn default() -> Self {
        Self {
            writers: FxHashMap::default(),
            order: VecDeque::new(),
        }
    }
}

impl<K: Copy + Eq + Hash, T: Copy> Written<K, T> {
    /// The writers of `key`, oldest first.
    fn get(&self, key: K) -> impl DoubleEndedIterator<Item = (&Step, T)> {
        self.writers
            .get(&key)
            .into_iter()
            .flatten()
            .map(|(step, wrote)| (step, *wrote))
    }

    /// Adds `step`, which wrote `wrote` under `key`, unless a call with its calldata, sender
    /// and value is there, dropping the oldest writer past [`MAX_WRITERS`] and the oldest key
    /// past [`MAX_WRITTEN`].
    fn remember(&mut self, key: K, step: &Step, wrote: T) {
        let list = match self.writers.entry(key) {
            Entry::Occupied(list) => list.into_mut(),
            Entry::Vacant(vacant) => {
                let list = vacant.insert(Vec::new());
                self.order.push_back(key);
                list
            }
        };
        if list.iter().any(|(old, _)| {
            old.call.calldata == step.call.calldata
                && old.call.sender == step.call.sender
                && old.call.value == step.call.value
        }) {
            return;
        }
        if list.len() == MAX_WRITERS {
            list.remove(0);
        }
        list.push((step.clone(), wrote));
        if self.order.len() > MAX_WRITTEN
            && let Some(oldest) = self.order.pop_front()
        {
            self.writers.remove(&oldest);
        }
    }
}

impl Writers {
    /// The calls that wrote slot `key` of `address`, oldest first, with what each wrote.
    pub(super) fn at(
        &self,
        address: Address,
        key: U256,
    ) -> impl DoubleEndedIterator<Item = (&Step, U256)> {
        self.slots.get((address, key))
    }

    /// The calls that set an entry of `mapping` under one of their arguments, oldest first,
    /// with that argument's leaf.
    pub(super) fn under(
        &self,
        mapping: Mapping,
    ) -> impl DoubleEndedIterator<Item = (&Step, usize)> {
        self.mappings.get(mapping)
    }

    /// Learns what `step`, a call that succeeded, wrote, from its `trace`.
    pub(super) fn learn(&mut self, step: &Step, trace: &Trace) {
        let lookups = keys::lookups(&step.args, &trace.pairs);
        for write in trace.writes.iter().filter(|write| write.new != write.old) {
            self.slots
                .remember((write.address, write.key), step, write.new);
            if let Some(pair) = trace.pairs.of(write.address, write.key)
                && let Some(&(leaf, mapping)) = lookups
                    .iter()
                    .find(|&&(_, mapping)| mapping == (pair.address, pair.base))
            {
                self.mappings.remember(mapping, step, leaf);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use ouroboros_concrete::{Pair, Pairs, Write, input};
    use ouroboros_evm::abi::{ArgValue, Scalar};
    use ouroboros_expr::Width;

    use crate::replay::Call;

    fn word(n: u64) -> U256 {
        U256::from(n)
    }

    fn at(n: u8) -> Address {
        Address::with_last_byte(n)
    }

    /// A call from address 1 with `n` as its argument.
    fn step(n: u64) -> Step {
        let args = vec![ArgValue::Scalar(Scalar::Uint(Width::WORD), word(n))];
        Step {
            call: Call {
                sender: at(1),
                value: U256::ZERO,
                delay: (U256::ZERO, U256::ZERO),
                to: Some(at(9)),
                calldata: input::calldata([1, 2, 3, 4], &args),
                reverts: false,
            },
            callee: 0,
            args,
        }
    }

    /// A trace of one write to slot `key` of address 9.
    fn write(key: U256, old: u64, new: u64) -> Trace {
        Trace {
            writes: vec![Write {
                address: at(9),
                key,
                old: word(old),
                new: word(new),
            }],
            ..Trace::default()
        }
    }

    /// Writers keep each distinct call once, the newest [`MAX_WRITERS`], and never a call
    /// whose write left its slot as it was.
    #[test]
    fn writers_keep_the_newest_distinct_calls_that_changed_a_slot() {
        let kept = |writers: &Writers| -> Vec<U256> {
            writers
                .at(at(9), word(3))
                .flat_map(|(step, _)| step.leaves())
                .collect()
        };
        let mut writers = Writers::default();
        writers.learn(&step(1), &write(word(3), 0, 0));
        assert_eq!(kept(&writers), Vec::<U256>::new());
        for n in [2, 3, 3] {
            writers.learn(&step(n), &write(word(3), 0, 1));
        }
        assert_eq!(kept(&writers), [word(2), word(3)]);
        for n in [4, 5, 6] {
            writers.learn(&step(n), &write(word(3), 0, 1));
        }
        assert_eq!(kept(&writers), [3, 4, 5, 6].map(word));
        // Sent another value, a call is another.
        let mut sent = step(6);
        sent.call.value = word(1);
        writers.learn(&sent, &write(word(3), 0, 1));
        assert_eq!(kept(&writers), [4, 5, 6, 6].map(word));
        assert!(writers.mappings.writers.is_empty());
    }

    /// A call that set a mapping's entry under its argument is one that can set another's.
    #[test]
    fn a_call_that_set_an_entry_under_its_argument_writes_the_mapping() {
        let mut writers = Writers::default();
        let trace = Trace {
            pairs: Pairs::from_iter([Pair {
                address: at(9),
                hash: word(1000),
                key: word(7),
                base: word(2),
            }]),
            ..write(word(1000), 0, 50)
        };
        writers.learn(&step(7), &trace);
        let under: Vec<_> = writers
            .under((at(9), word(2)))
            .map(|(step, leaf)| (step.leaves(), leaf))
            .collect();
        assert_eq!(under, [(vec![word(7)], 0)]);
        assert_eq!(
            writers
                .at(at(9), word(1000))
                .map(|(_, wrote)| wrote)
                .collect::<Vec<_>>(),
            [word(50)]
        );
        // Another argument is no key of it.
        let mut writers = Writers::default();
        writers.learn(&step(8), &trace);
        assert_eq!(writers.under((at(9), word(2))).count(), 0);
    }

    /// Past [`MAX_WRITTEN`] slots the slot first written longest ago is let go, so a contract
    /// that writes a fresh slot on every call holds no more writers than that.
    #[test]
    fn writers_keep_the_newest_slots_written() {
        let set = |key: usize| write(U256::from(key), 0, 1);
        let mut writers = Writers::default();
        for key in 0..MAX_WRITTEN {
            writers.learn(&step(1), &set(key));
        }
        // Written again, the first slot stays the oldest: its place comes from its first write.
        writers.learn(&step(2), &set(0));
        assert_eq!(writers.slots.writers.len(), MAX_WRITTEN);
        writers.learn(&step(1), &set(MAX_WRITTEN));
        assert_eq!(writers.slots.writers.len(), MAX_WRITTEN);
        assert_eq!(writers.slots.order.len(), MAX_WRITTEN);
        let written = |key: usize| writers.at(at(9), U256::from(key)).count();
        assert_eq!((written(0), written(1), written(MAX_WRITTEN)), (0, 1, 1));
    }
}
