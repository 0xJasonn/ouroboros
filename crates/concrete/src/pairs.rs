//! The mapping lookups a call made, and which of them a slot is an entry of.

use std::cell::OnceCell;
use std::ops::Deref;

use alloy_primitives::{Address, U256};

use crate::cover::MAX_FIELD;

/// A 64-byte `KECCAK256`, as a mapping lookup makes one: whose storage it ran with, the hash,
/// and its two words, the key and the slot (or outer hash) of the mapping.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pair {
    pub address: Address,
    pub hash: U256,
    pub key: U256,
    pub base: U256,
}

/// The [`Pair`]s of a call, in order. A call that loops over mappings makes thousands of
/// lookups and writes, so the first search sorts them, once, rather than each write reading
/// them all.
#[derive(Clone, Debug, Default)]
pub struct Pairs {
    pairs: Vec<Pair>,
    /// Each account's hashes once, ascending; built by the first search.
    sorted: OnceCell<Vec<Pair>>,
}

impl Pairs {
    pub(crate) fn push(&mut self, pair: Pair) {
        self.sorted.take();
        self.pairs.push(pair);
    }

    pub(crate) fn clear(&mut self) {
        self.sorted.take();
        self.pairs.clear();
    }

    /// The lookup in `address`'s storage that `key` is an entry of: its hash is `key` or less
    /// than [`MAX_FIELD`] before it.
    pub fn of(&self, address: Address, key: U256) -> Option<&Pair> {
        self.before(key).find(|pair| pair.address == address)
    }

    /// The lookup in any storage that `key` is an entry of: the same words hash alike in each.
    pub fn of_any(&self, key: U256) -> Option<&Pair> {
        self.before(key).next()
    }

    /// The lookups `key` lies at or less than [`MAX_FIELD`] past, the closest first. Those of
    /// two hashes would be a near-collision, so they differ only in their accounts.
    fn before(&self, key: U256) -> impl Iterator<Item = &Pair> {
        let sorted = self.sorted.get_or_init(|| {
            let mut sorted = self.pairs.clone();
            sorted.sort_unstable_by_key(|pair| (pair.hash, pair.address));
            sorted.dedup_by_key(|pair| (pair.hash, pair.address));
            sorted
        });
        let end = sorted.partition_point(|pair| pair.hash <= key);
        sorted
            .iter()
            .take(end)
            .rev()
            .take_while(move |pair| key - pair.hash < U256::from(MAX_FIELD))
    }
}

impl FromIterator<Pair> for Pairs {
    fn from_iter<I: IntoIterator<Item = Pair>>(pairs: I) -> Self {
        Self {
            pairs: pairs.into_iter().collect(),
            sorted: OnceCell::new(),
        }
    }
}

impl Deref for Pairs {
    type Target = [Pair];

    fn deref(&self) -> &[Pair] {
        &self.pairs
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(n: u8) -> Address {
        Address::with_last_byte(n)
    }

    fn pair(address: Address, hash: u64, key: u64) -> Pair {
        Pair {
            address,
            hash: U256::from(hash),
            key: U256::from(key),
            base: U256::from(3),
        }
    }

    #[test]
    fn a_slot_is_an_entry_of_the_lookup_it_lies_just_past() {
        let far = 1000 + MAX_FIELD;
        let pairs = Pairs::from_iter([
            pair(at(1), 5000, 7),
            pair(at(1), 1000, 8),
            pair(at(1), 5000, 7),
        ]);
        let of = |key: u64| pairs.of(at(1), U256::from(key)).map(|pair| pair.key);
        assert_eq!(of(999), None);
        assert_eq!(of(1000), Some(U256::from(8)));
        assert_eq!(of(far - 1), Some(U256::from(8)));
        assert_eq!(of(far), None);
        assert_eq!(of(5001), Some(U256::from(7)));
        assert_eq!(Pairs::default().of(at(1), U256::ZERO), None);
    }

    #[test]
    fn an_accounts_lookup_is_found_beside_anothers_of_the_same_hash() {
        let pairs = Pairs::from_iter([pair(at(2), 1000, 7), pair(at(1), 1000, 7)]);
        let key = U256::from(1001);
        for address in [at(1), at(2)] {
            assert_eq!(
                pairs.of(address, key).map(|pair| pair.address),
                Some(address)
            );
        }
        assert_eq!(pairs.of(at(3), key), None);
        assert_eq!(pairs.of_any(key).map(|pair| pair.key), Some(U256::from(7)));
    }

    #[test]
    fn a_lookup_made_after_a_search_is_found_and_none_once_cleared() {
        let mut pairs = Pairs::default();
        let key = U256::from(1000);
        assert_eq!(pairs.of_any(key), None);
        pairs.push(pair(at(1), 1000, 7));
        assert!(pairs.of_any(key).is_some());
        pairs.clear();
        assert_eq!(pairs.of_any(key), None);
        assert!(pairs.is_empty());
    }
}
