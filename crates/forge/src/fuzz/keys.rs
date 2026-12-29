//! Mapping-key hints: the keys each mapping
//! holds an entry under, learned from the writes that set them (setUp's included), and the
//! mappings a call looked each argument's value up in, so a later call can take one of those
//! keys for that argument, if the state it extends still holds the entry. Morpho's `createMarket` needs its rate model and ratio to be keys an
//! owner enabled (`isIrmEnabled`, `isLltvEnabled`), which a value drawn at random almost never
//! is.
//!
//! An entry's slot is a 64-byte hash of its key and the mapping's slot, plus a small field
//! offset, as [`Entries`](super::entries::Entries) reads writes; a mapping of mappings is keyed
//! by its inner hash, so `position[id][user]` learns users per market. A mapping is its
//! contract's storage and its slot: slot numbers repeat across contracts, and on a Morpho
//! harness keyed by slot alone, `isIrmEnabled` (slot 4) gathered a dozen addresses and small
//! numbers from the tokens' and harness's own slot-4 mappings.
//!
//! A lookup names its mapping rather than copying the mapping's keys: copied, one argument's
//! fifteen known rate models filled a function's sixteen hints on every call and pushed out the
//! ratio's, and keys an owner enables after the lookup would never reach it.
//!
//! A key is offered only where its entry is set: the campaign's own writes enable keys in one
//! branch of the state tree, and with nothing enabled in setUp, a key drawn in a state that
//! never enabled it fails the very check it was drawn for. For the same reason a full list
//! drops its oldest key: the first sixteen, often junk enabled early, would shut out the rest.

use std::collections::{BTreeMap, VecDeque, btree_map};

use alloy_primitives::{Address, U256};
use ouroboros_concrete::{Pair, Trace, World};
use ouroboros_evm::abi::ArgValue;

/// The most keys kept for one mapping, the newest.
pub(crate) const MAX_KEYS: usize = 16;

/// The most mappings learned after `setUp()` whose keys are kept, the newest. A mapping of
/// mappings has one for each outer key, and each contract deployed has its own, so a campaign
/// could meet a new one on every call.
const MAX_MAPPINGS: usize = 4096;

/// A mapping: the storage it lives in and its slot, or its outer entry's hash.
pub(crate) type Mapping = (Address, U256);

/// A key a mapping holds an entry under.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Learned {
    key: U256,
    /// The slot whose write taught it: the entry is set where this slot is nonzero.
    slot: U256,
}

/// Each mapping's known keys, in the order they were learned.
#[derive(Default)]
pub(crate) struct Keys {
    by_mapping: BTreeMap<Mapping, Vec<Learned>>,
    /// The mappings that can be let go, the first met first: all but `setUp()`'s, which hold
    /// what an owner enabled and may never be written again.
    order: VecDeque<Mapping>,
}

impl Keys {
    /// What the run `trace` recorded of `setUp()` teaches, kept for the whole campaign.
    pub(crate) fn of_set_up(trace: &Trace) -> Self {
        let mut keys = Self::default();
        keys.learn(trace);
        keys.order.clear();
        keys
    }

    /// Learns the key of each mapping entry a write in `trace` left nonzero, through the
    /// trace's hashes in the written storage, the newest [`MAX_KEYS`] for a mapping and the
    /// newest [`MAX_MAPPINGS`] mappings.
    pub(crate) fn learn(&mut self, trace: &Trace) {
        for write in trace.writes.iter().filter(|write| !write.new.is_zero()) {
            let Some(pair) = trace.pairs.of(write.address, write.key) else {
                continue;
            };
            let mapping = (pair.address, pair.base);
            let keys = match self.by_mapping.entry(mapping) {
                btree_map::Entry::Occupied(keys) => keys.into_mut(),
                btree_map::Entry::Vacant(vacant) => {
                    self.order.push_back(mapping);
                    vacant.insert(Vec::new())
                }
            };
            if !keys.iter().any(|learned| learned.key == pair.key) {
                if keys.len() == MAX_KEYS {
                    keys.remove(0);
                }
                keys.push(Learned {
                    key: pair.key,
                    slot: write.key,
                });
            }
            if self.order.len() > MAX_MAPPINGS
                && let Some(oldest) = self.order.pop_front()
            {
                self.by_mapping.remove(&oldest);
            }
        }
    }

    /// Every key learned for `mapping`, the newest first, with the slot whose write taught it.
    pub(crate) fn known(&self, mapping: Mapping) -> impl Iterator<Item = (U256, U256)> {
        self.by_mapping
            .get(&mapping)
            .into_iter()
            .flatten()
            .rev()
            .map(|learned| (learned.key, learned.slot))
    }

    /// The known keys of `mapping` whose entries `world` holds.
    pub(crate) fn live<'a>(
        &'a self,
        mapping: Mapping,
        world: &'a World,
    ) -> impl Iterator<Item = U256> + 'a {
        let storage = world
            .accounts
            .get(&mapping.0)
            .map(|account| &account.storage);
        self.by_mapping
            .get(&mapping)
            .into_iter()
            .flatten()
            .filter(move |learned| {
                storage.is_some_and(|storage| storage.get(&learned.slot).is_some())
            })
            .map(|learned| learned.key)
    }
}

/// A callee's calls that could take keys, as two arms: those that took them and those that
/// didn't, each as (calls, successes).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Arms {
    keyed: (u32, u32),
    plain: (u32, u32),
}

impl Arms {
    /// The least and most a callee's calls take keys, per mille.
    const LEAST: u64 = 100;
    const MOST: u64 = 600;

    /// How often, per mille, the next call takes keys: the least, times how much more often
    /// keyed calls succeed than the others, each rate Laplace-smoothed as (s + 1) / (t + 2).
    /// Equal rates keep the least; where only keyed calls succeed, as Morpho's `createMarket`
    /// with an enabled rate model and ratio, it climbs to the most.
    pub(crate) fn per_mille(&self) -> usize {
        let ((keyed_calls, keyed_ok), (plain_calls, plain_ok)) = (self.keyed, self.plain);
        // LEAST × ((keyed_ok + 1) / (keyed_calls + 2)) / ((plain_ok + 1) / (plain_calls + 2)).
        let numerator = Self::LEAST * (u64::from(keyed_ok) + 1) * (u64::from(plain_calls) + 2);
        let denominator = (u64::from(keyed_calls) + 2) * (u64::from(plain_ok) + 1);
        let rate = (numerator / denominator.max(1)).clamp(Self::LEAST, Self::MOST);
        usize::try_from(rate).unwrap_or(usize::MAX)
    }

    /// Counts a call, keyed or not, and whether it succeeded.
    pub(crate) fn record(&mut self, keyed: bool, succeeded: bool) {
        let arm = if keyed {
            &mut self.keyed
        } else {
            &mut self.plain
        };
        arm.0 = arm.0.saturating_add(1);
        arm.1 = arm.1.saturating_add(u32::from(succeeded));
    }
}

/// The lookups a call with `args` that made the hashes `pairs` did: for each hash whose key is
/// one leaf's value (leaves numbered as `ArgValue::map` visits them), that leaf and the hash's
/// mapping, each once, whether or not the mapping holds keys yet. A key two leaves share names
/// neither: fuzzers often pass one small number for both, as `createMarket(4, 4)`, which would
/// tie each leaf to the other's mapping for as long as the lookup is remembered.
pub(crate) fn lookups(args: &[ArgValue<U256>], pairs: &[Pair]) -> Vec<(usize, Mapping)> {
    let mut leaves = Vec::new();
    for arg in args {
        arg.map(&mut |leaf| leaves.push(leaf));
    }
    let mut out = Vec::new();
    for pair in pairs {
        let mut matching = leaves
            .iter()
            .enumerate()
            .filter(|&(_, &leaf)| leaf == pair.key);
        let (Some((at, _)), None) = (matching.next(), matching.next()) else {
            continue;
        };
        let lookup = (at, (pair.address, pair.base));
        if !out.contains(&lookup) {
            out.push(lookup);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;

    use ouroboros_concrete::{Account, Code, MAX_FIELD, Pairs, Write};
    use ouroboros_evm::Hardfork;
    use ouroboros_evm::abi::Scalar;

    fn word(n: u64) -> U256 {
        U256::from(n)
    }

    fn at(n: u8) -> Address {
        Address::with_last_byte(n)
    }

    fn pair(address: Address, hash: U256, key: u64, base: U256) -> Pair {
        Pair {
            address,
            hash,
            key: word(key),
            base,
        }
    }

    fn write(address: Address, key: U256, new: u64) -> Write {
        Write {
            address,
            key,
            old: U256::ZERO,
            new: word(new),
        }
    }

    /// The keys `keys` knows for `mapping`, oldest first, live or not.
    fn known(keys: &Keys, mapping: Mapping) -> Vec<U256> {
        keys.by_mapping
            .get(&mapping)
            .into_iter()
            .flatten()
            .map(|learned| learned.key)
            .collect()
    }

    /// A world where `address` holds `slots`, each set to 1.
    fn holding(address: Address, slots: &[U256]) -> World {
        let mut account = Account::with_code(Rc::new(Code::new(&[], Hardfork::Osaka)));
        for &slot in slots {
            account.storage.insert(slot, word(1));
        }
        let mut world = World::default();
        world.accounts.insert(address, account);
        world
    }

    /// Written entries teach their mapping's key: at the hash or a field past it, nested
    /// mappings by their inner hash, each once, never a write that clears an entry or one at
    /// a slot no hash reaches, and the newest [`MAX_KEYS`] for a mapping.
    #[test]
    fn writes_that_set_an_entry_teach_its_mappings_key() {
        let (outer, field, inner, past) = (word(1000), word(2000), word(5000), word(10_000));
        let trace = Trace {
            pairs: Pairs::from_iter([
                pair(at(1), outer, 7, word(3)),
                pair(at(1), field, 6, word(3)),
                pair(at(1), inner, 9, outer),
                pair(at(1), past, 11, word(3)),
            ]),
            writes: vec![
                write(at(1), outer, 1),
                write(at(1), outer + word(2), 1),
                write(at(1), field + word(2), 1),
                write(at(1), inner, 1),
                write(at(1), word(4000), 0),
                write(at(1), past + U256::from(MAX_FIELD), 1),
                write(at(1), word(20_000), 1),
            ],
            ..Trace::default()
        };
        let mut keys = Keys::default();
        keys.learn(&trace);
        keys.learn(&trace);
        assert_eq!(keys.by_mapping.len(), 2);
        assert_eq!(known(&keys, (at(1), word(3))), [word(7), word(6)]);
        assert_eq!(known(&keys, (at(1), outer)), [word(9)]);
        // Each with the slot its write set.
        assert_eq!(
            keys.by_mapping[&(at(1), word(3))]
                .iter()
                .map(|learned| learned.slot)
                .collect::<Vec<_>>(),
            [outer, field + word(2)]
        );
        let cleared = Trace {
            pairs: Pairs::from_iter([pair(at(1), outer, 8, word(3))]),
            writes: vec![write(at(1), outer, 0)],
            ..Trace::default()
        };
        let mut none = Keys::default();
        none.learn(&cleared);
        assert_eq!(none.by_mapping.len(), 0);
        let many = Trace {
            pairs: (0..40)
                .map(|n| pair(at(1), word(1000 * (n + 1)), n, word(3)))
                .collect(),
            writes: (0..40)
                .map(|n| write(at(1), word(1000 * (n + 1)), 1))
                .collect(),
            ..Trace::default()
        };
        let mut capped = Keys::default();
        capped.learn(&many);
        let newest: Vec<U256> = (24..40).map(word).collect();
        assert_eq!(known(&capped, (at(1), word(3))), newest);
    }

    /// Past [`MAX_MAPPINGS`] the mapping met first is let go, but never one of `setUp()`'s.
    #[test]
    fn keys_are_kept_for_set_ups_mappings_and_the_newest() {
        let entry = |mapping: usize| Trace {
            pairs: Pairs::from_iter([pair(at(1), word(1000), 7, U256::from(mapping))]),
            writes: vec![write(at(1), word(1000), 1)],
            ..Trace::default()
        };
        let mut keys = Keys::of_set_up(&entry(0));
        for mapping in 1..=MAX_MAPPINGS {
            keys.learn(&entry(mapping));
        }
        assert_eq!(keys.by_mapping.len(), MAX_MAPPINGS + 1);
        keys.learn(&entry(MAX_MAPPINGS + 1));
        keys.learn(&entry(0));
        assert_eq!(keys.by_mapping.len(), MAX_MAPPINGS + 1);
        assert_eq!(keys.order.len(), MAX_MAPPINGS);
        let held = |mapping: usize| keys.known((at(1), U256::from(mapping))).count();
        assert_eq!(
            [held(0), held(1), held(2), held(MAX_MAPPINGS + 1)],
            [1, 0, 1, 1]
        );
    }

    /// A mapping is its contract's: the same slot in two contracts keeps two key lists, and a
    /// write isn't placed by a hash another contract made.
    #[test]
    fn mappings_at_one_slot_of_two_contracts_keep_their_own_keys() {
        let (first, second, foreign) = (word(1000), word(2000), word(3000));
        let trace = Trace {
            pairs: Pairs::from_iter([
                pair(at(1), first, 7, word(4)),
                pair(at(2), second, 8, word(4)),
                pair(at(2), foreign, 9, word(5)),
            ]),
            writes: vec![
                write(at(1), first, 1),
                write(at(2), second, 1),
                write(at(1), foreign, 1),
            ],
            ..Trace::default()
        };
        let mut keys = Keys::default();
        keys.learn(&trace);
        assert_eq!(known(&keys, (at(1), word(4))), [word(7)]);
        assert_eq!(known(&keys, (at(2), word(4))), [word(8)]);
        assert_eq!(known(&keys, (at(1), word(5))), [] as [U256; 0]);
    }

    /// Each leaf whose value a call hashed as a key is a lookup in that hash's mapping, in its
    /// contract, once however often it was hashed, and whether or not the mapping holds keys.
    #[test]
    fn a_leaf_hashed_as_a_key_is_a_lookup_in_that_mapping() {
        let leaf = |n: u64| ArgValue::Scalar(Scalar::Address, word(n));
        let args = [leaf(5), ArgValue::Tuple(vec![leaf(6), leaf(7)])];
        let pairs = [
            pair(at(1), word(1), 5, word(3)),
            pair(at(1), word(2), 5, word(3)),
            pair(at(1), word(4), 7, word(3)),
            pair(at(1), word(9), 6, word(4)),
            pair(at(2), word(10), 6, word(3)),
            pair(at(1), word(11), 8, word(3)),
        ];
        assert_eq!(
            lookups(&args, &pairs),
            [
                (0, (at(1), word(3))),
                (2, (at(1), word(3))),
                (1, (at(1), word(4))),
                (1, (at(2), word(3)))
            ]
        );
        assert_eq!(lookups(&args, &[]), []);
        // A key two leaves share is neither's lookup; a third leaf's still is.
        let shared = [leaf(4), leaf(4), leaf(9)];
        let pairs = [
            pair(at(1), word(1), 4, word(3)),
            pair(at(1), word(2), 9, word(5)),
        ];
        assert_eq!(lookups(&shared, &pairs), [(2, (at(1), word(5)))]);
    }

    /// A key is live where the state holds its entry's slot, in the mapping's own account,
    /// and a key whose entry was cleared is not.
    #[test]
    fn a_key_is_offered_only_where_the_state_holds_its_entry() {
        let (first, second) = (word(1000), word(2000));
        let trace = Trace {
            pairs: Pairs::from_iter([
                pair(at(1), first, 7, word(3)),
                pair(at(1), second, 8, word(3)),
            ]),
            writes: vec![write(at(1), first, 1), write(at(1), second, 1)],
            ..Trace::default()
        };
        let mut keys = Keys::default();
        keys.learn(&trace);
        let live = |world: &World| -> Vec<U256> { keys.live((at(1), word(3)), world).collect() };
        assert_eq!(live(&holding(at(1), &[first, second])), [word(7), word(8)]);
        assert_eq!(live(&holding(at(1), &[second])), [word(8)]);
        assert_eq!(live(&holding(at(2), &[first, second])), [] as [U256; 0]);
        assert_eq!(live(&World::default()), [] as [U256; 0]);
    }

    /// Keys are drawn at the least rate until keyed calls succeed more often than the others,
    /// and at most at the most rate.
    #[test]
    fn keyed_calls_that_succeed_more_draw_keys_more_often() {
        let rate = |keyed: (u32, u32), plain: (u32, u32)| Arms { keyed, plain }.per_mille();
        assert_eq!(Arms::default().per_mille(), 100);
        assert_eq!(rate((100, 50), (100, 50)), 100);
        assert_eq!(rate((100, 0), (100, 90)), 100);
        assert_eq!(rate((100, 10), (1000, 10)), 600);
        // Twice the success rate draws twice as often: (21 / 102) / (21 / 202).
        assert_eq!(rate((100, 20), (200, 20)), 198);
        let mut arms = Arms::default();
        arms.record(true, true);
        arms.record(true, false);
        arms.record(false, false);
        assert_eq!(
            arms,
            Arms {
                keyed: (2, 1),
                plain: (1, 0)
            }
        );
    }

    /// Every key a mapping's writes taught is known, the newest first, set in this state or not.
    #[test]
    fn known_keys_come_newest_first_with_the_slot_that_taught_each() {
        let mut keys = Keys::default();
        keys.learn(&Trace {
            pairs: Pairs::from_iter([
                pair(at(1), word(1000), 7, word(3)),
                pair(at(1), word(2000), 8, word(3)),
            ]),
            writes: vec![write(at(1), word(1000), 1), write(at(1), word(2000), 1)],
            ..Trace::default()
        });
        let known: Vec<_> = keys.known((at(1), word(3))).collect();
        assert_eq!(known, [(word(8), word(2000)), (word(7), word(1000))]);
        assert_eq!(keys.known((at(2), word(3))).count(), 0);
    }
}
