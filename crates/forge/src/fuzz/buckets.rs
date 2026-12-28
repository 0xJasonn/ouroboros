//! Value buckets: each
//! write a call made is matched to the variables it changed through the storage layout of
//! the contract at that account, and each variable's new value is put in a bucket: its
//! type's smallest value, its largest, or in between (user, 2026-11-13: per slot type, so
//! that `uint128` and `uint256` have their own maxima).
//!
//! A write at a fixed slot is matched against the layout's values directly. A write into a
//! mapping is traced back through the call's 64-byte hashes: an entry's slot is a recorded
//! hash plus a small offset, and the hash's second word is the mapping's slot, itself a hash
//! for a mapping of mappings. Entries keyed by a known address (an actor or a deployed
//! contract) are told apart; every other key shares one class.

use alloy_primitives::{Address, B256, U256};
use ouroboros_concrete::{MAX_FIELD, Pair, Trace, ValueKey, World};
use rustc_hash::FxHashMap;

use super::signature::Change;
use crate::artifacts::Index;
use crate::layout::{Kind, Layout, Mapping, Value};

/// The key class of a fixed slot, under no mapping.
const UNKEYED: u32 = u32::MAX;
/// The key class shared by mapping keys that aren't known addresses.
const OTHER_KEY: u32 = u32::MAX - 1;

const MIN: u8 = 0;
const BETWEEN: u8 = 1;
const MAX: u8 = 2;

pub(crate) struct Buckets<'a> {
    index: &'a Index,
    /// Each code met, by hash, as the layout of the artifact it is, if any.
    layouts: FxHashMap<B256, Option<&'a Layout>>,
    /// The addresses whose mapping entries get a class each, by their place here.
    known: Vec<Address>,
}

impl<'a> Buckets<'a> {
    pub(crate) fn new(index: &'a Index, known: Vec<Address>) -> Self {
        Self {
            index,
            layouts: FxHashMap::default(),
            known,
        }
    }

    /// What the writes `trace` recorded, which left `world` as it is, changed: in `keys`, the
    /// value key of each value; in `changes`, the mapping entries they set or cleared, as a
    /// state signature reads them, each value under a mapping by whether it is nonzero.
    /// Fixed slots are left out of `changes`, as value buckets already cover each on its own:
    /// combinations of independent counters, such as `InvOrder`'s two, only churn the pool.
    /// The slots of those entries go to `folded`: a mapping's entries count for coverage by
    /// how many there are, through the signature, not each by its slot, which would make
    /// every new key new coverage. One pass places each write once.
    pub(crate) fn read(
        &mut self,
        world: &World,
        trace: &Trace,
        keys: &mut Vec<ValueKey>,
        (changes, folded): (&mut Vec<Change>, &mut Vec<(Address, U256)>),
    ) {
        keys.clear();
        changes.clear();
        folded.clear();
        self.placed_writes(world, trace, |address, slot, value, class, old, new| {
            keys.push((address, value.id, class, bucket(value, new)));
            if class != UNKEYED {
                if !folded.contains(&(address, slot)) {
                    folded.push((address, slot));
                }
                // A mapping's entries count together whatever their keys' classes: one class
                // per known address would make each enabled address a variable of its own,
                // and the combinations of a dozen of them flood the signatures.
                changes.push(Change {
                    variable: (address, value.id),
                    was: !old.is_zero(),
                    is: !new.is_zero(),
                });
            }
        });
    }

    /// Calls `f` with each value a write in `trace` changed, its account and slot, its key
    /// class, and its old and new bits.
    fn placed_writes(
        &mut self,
        world: &World,
        trace: &Trace,
        mut f: impl FnMut(Address, U256, &Value, u32, U256, U256),
    ) {
        for write in &trace.writes {
            let Some(account) = world.accounts.get(&write.address) else {
                continue;
            };
            let code = &account.code;
            let index = self.index;
            let Some(layout) = *self
                .layouts
                .entry(code.hash())
                .or_insert_with(|| index.deployed_as(code.bytes()).next().map(|a| &a.layout))
            else {
                continue;
            };
            let Some((values, offset, class)) = self.placed(layout, write.key, &trace.pairs) else {
                continue;
            };
            for value in values.iter().filter(|value| value.slot == offset) {
                let (old, new) = (bits(value, write.old), bits(value, write.new));
                if old != new {
                    f(write.address, write.key, value, class, old, new);
                }
            }
        }
    }

    /// The values of the layout `key` falls in, the slot within them, and its key class:
    /// `layout`'s own for a slot it holds, a mapping's for one of its entries.
    fn placed<'l>(
        &self,
        layout: &'l Layout,
        key: U256,
        pairs: &[Pair],
    ) -> Option<(&'l [Value], U256, u32)> {
        // The hashes from the entry outward: each one's key and the offset past it.
        let mut path = Vec::new();
        let mut at = key;
        // Two hashes within `MAX_FIELD` of each other would be a collision, so the first
        // that `at` lies just past is the one.
        while let Some(pair) = pairs
            .iter()
            .find(|pair| pair.hash <= at && at - pair.hash < U256::from(MAX_FIELD))
        {
            path.push((pair.key, at - pair.hash));
            at = pair.base;
            if path.len() > 16 {
                return None;
            }
        }
        if path.is_empty() {
            return Some((&layout.values, key, UNKEYED));
        }
        let mut mapping: &Mapping = layout.mappings.iter().find(|m| m.slot == at)?;
        let mut class = OTHER_KEY;
        while let Some((word, offset)) = path.pop() {
            if mapping.by_address
                && let Some(known) = self
                    .known
                    .iter()
                    .position(|&address| U256::from_be_slice(address.as_slice()) == word)
            {
                class = u32::try_from(known).unwrap_or(OTHER_KEY);
            }
            if path.is_empty() {
                return Some((&mapping.values.values, offset, class));
            }
            mapping = mapping
                .values
                .mappings
                .iter()
                .find(|inner| inner.slot == offset)?;
        }
        None
    }
}

/// `value`'s bits of the slot word `word`.
fn bits(value: &Value, word: U256) -> U256 {
    let width = usize::from(value.bytes) * 8;
    let shifted = word >> (usize::from(value.offset) * 8);
    if width >= 256 {
        shifted
    } else {
        shifted & ((U256::from(1) << width) - U256::from(1))
    }
}

/// Which bucket `value`'s bits `bits` are in.
fn bucket(value: &Value, bits: U256) -> u8 {
    let width = usize::from(value.bytes) * 8;
    let all = if width >= 256 {
        U256::MAX
    } else {
        (U256::from(1) << width) - U256::from(1)
    };
    let (min, max) = match value.kind {
        Kind::Unsigned => (U256::ZERO, all),
        Kind::Bool => (U256::ZERO, U256::from(1)),
        // Two's complement in `width` bits: the sign bit alone, and all but it.
        Kind::Signed => {
            let sign = U256::from(1) << (width - 1);
            (sign, sign - U256::from(1))
        }
    };
    if bits == min {
        MIN
    } else if bits == max {
        MAX
    } else {
        BETWEEN
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;
    use std::sync::Arc;

    use alloy_json_abi::JsonAbi;
    use alloy_primitives::{address, keccak256};
    use ouroboros_concrete::{Account, Code, Pairs, Write};
    use ouroboros_evm::Hardfork;

    use crate::artifacts::{Artifact, Natspec};

    const ACTOR: Address = address!("0x0000000000000000000000000000000000010000");
    const STRANGER: Address = address!("0x00000000000000000000000000000000000b0b00");

    fn value(slot: u64, offset: u8, bytes: u8, kind: Kind, id: u32) -> Value {
        Value {
            slot: U256::from(slot),
            offset,
            bytes,
            kind,
            id,
        }
    }

    fn word(address: Address) -> U256 {
        U256::from_be_slice(address.as_slice())
    }

    /// The slot of `key`'s entry in the mapping at `base`, and the pair its hash records.
    fn entry(key: U256, base: U256) -> (U256, Pair) {
        let mut data = key.to_be_bytes::<32>().to_vec();
        data.extend(base.to_be_bytes::<32>());
        let hash = U256::from_be_bytes(keccak256(&data).0);
        let address = Address::ZERO;
        (
            hash,
            Pair {
                address,
                hash,
                key,
                base,
            },
        )
    }

    #[test]
    fn only_the_variables_a_write_changed_get_keys_and_only_at_known_code() {
        let (code, other) = (vec![0x60, 0x01, 0x00], vec![0x60, 0x02, 0x00]);
        let index = Index::new(vec![Artifact {
            source: String::from("src/S.sol"),
            name: String::from("S"),
            abi: JsonAbi::new(),
            bytecode: Some(Vec::new()),
            deployed: Some(code.clone()),
            immutables: Vec::new(),
            natspec: Natspec::default(),
            source_id: None,
            source_map: None,
            functions: Vec::new(),
            literals: Vec::new(),
            numbers: Vec::new(),
            project: Arc::default(),
            unlinked: None,
            layout: Layout {
                values: vec![
                    value(1, 0, 16, Kind::Unsigned, 0),
                    value(1, 16, 1, Kind::Bool, 1),
                ],
                mappings: Vec::new(),
            },
        }]);
        let mut world = World::default();
        for (address, bytes) in [(ACTOR, &code), (STRANGER, &other)] {
            let account = Account::with_code(Rc::new(Code::new(bytes, Hardfork::Osaka)));
            world.accounts.insert(address, account);
        }
        let low = U256::from(5);
        let raised = low | (U256::from(1) << 128);
        let write = |address, old, new| Write {
            address,
            key: U256::from(1),
            old,
            new,
        };
        let trace = Trace {
            writes: vec![
                // The flag set, the uint128 beside it left as it was.
                write(ACTOR, low, raised),
                // Nothing changed.
                write(ACTOR, raised, raised),
                // Code no artifact is.
                write(STRANGER, U256::ZERO, raised),
            ],
            ..Trace::default()
        };
        let mut buckets = Buckets::new(&index, Vec::new());
        let mut keys = Vec::new();
        buckets.read(
            &world,
            &trace,
            &mut keys,
            (&mut Vec::new(), &mut Vec::new()),
        );
        assert_eq!(keys, [(ACTOR, 1, UNKEYED, MAX)]);
    }

    /// A signature's changes are mapping entries alone, each by whether its value was and is
    /// nonzero, with every key class under one variable; fixed slots give none, and only the
    /// entries' slots are folded.
    #[test]
    fn a_signature_sees_mapping_entries_set_and_cleared_whatever_their_keys() {
        let code = vec![0x60, 0x01, 0x00];
        let index = Index::new(vec![Artifact {
            source: String::from("src/S.sol"),
            name: String::from("S"),
            abi: JsonAbi::new(),
            bytecode: Some(Vec::new()),
            deployed: Some(code.clone()),
            immutables: Vec::new(),
            natspec: Natspec::default(),
            source_id: None,
            source_map: None,
            functions: Vec::new(),
            literals: Vec::new(),
            numbers: Vec::new(),
            project: Arc::default(),
            unlinked: None,
            layout: Layout {
                values: vec![value(0, 0, 32, Kind::Unsigned, 0)],
                mappings: vec![Mapping {
                    slot: U256::from(3),
                    by_address: true,
                    values: Layout {
                        values: vec![value(0, 0, 32, Kind::Unsigned, 1)],
                        mappings: Vec::new(),
                    },
                }],
            },
        }]);
        let at = Address::repeat_byte(9);
        let mut world = World::default();
        world.accounts.insert(
            at,
            Account::with_code(Rc::new(Code::new(&code, Hardfork::Osaka))),
        );
        let (actor, actor_pair) = entry(word(ACTOR), U256::from(3));
        let (stranger, stranger_pair) = entry(word(STRANGER), U256::from(3));
        let write = |key, old: u64, new: u64| Write {
            address: at,
            key,
            old: U256::from(old),
            new: U256::from(new),
        };
        let trace = Trace {
            pairs: Pairs::from_iter([actor_pair, stranger_pair]),
            writes: vec![
                write(U256::ZERO, 0, 5),
                write(actor, 0, 1),
                write(stranger, 4, 0),
                write(stranger, 0, 2),
            ],
            ..Trace::default()
        };
        let mut buckets = Buckets::new(&index, vec![ACTOR]);
        let mut changes = vec![Change {
            variable: (at, 7),
            was: true,
            is: true,
        }];
        let mut folded = vec![(at, U256::from(99))];
        buckets.read(&world, &trace, &mut Vec::new(), (&mut changes, &mut folded));
        // The entries' slots, each once, for coverage to count by the signature; the fixed
        // slot stays its own.
        assert_eq!(folded, [(at, actor), (at, stranger)]);
        let entry = |was, is| Change {
            variable: (at, 1),
            was,
            is,
        };
        assert_eq!(
            changes,
            [entry(false, true), entry(true, false), entry(false, true)]
        );
    }

    #[test]
    fn packed_values_take_their_own_bits_and_buckets_by_their_type() {
        let low = value(1, 0, 16, Kind::Unsigned, 0);
        let signed = value(1, 16, 8, Kind::Signed, 1);
        let flag = value(1, 24, 1, Kind::Bool, 2);
        // flag = true, signed = -1, low = u128::MAX.
        let word = (U256::from(1) << 192) | (U256::from(u64::MAX) << 128) | U256::from(u128::MAX);
        assert_eq!(bits(&low, word), U256::from(u128::MAX));
        assert_eq!(bucket(&low, bits(&low, word)), MAX);
        assert_eq!(bucket(&low, U256::from(7)), BETWEEN);
        assert_eq!(bucket(&low, U256::ZERO), MIN);
        // -1 is in between for a signed type; its smallest is the sign bit alone.
        assert_eq!(bucket(&signed, bits(&signed, word)), BETWEEN);
        assert_eq!(bucket(&signed, U256::from(1u64 << 63)), MIN);
        assert_eq!(bucket(&signed, U256::from(i64::MAX)), MAX);
        assert_eq!(bucket(&flag, bits(&flag, word)), MAX);
        assert_eq!(bucket(&flag, U256::ZERO), MIN);
        let full = value(0, 0, 32, Kind::Unsigned, 3);
        assert_eq!(bucket(&full, bits(&full, U256::MAX)), MAX);
    }

    #[test]
    fn a_write_is_placed_at_a_fixed_slot_or_through_its_mapping_hashes() {
        // Slot 0: a value. Slot 3: address => struct of two slots. Slot 4: uint256 =>
        // address => uint96.
        let layout = Layout {
            values: vec![value(0, 0, 32, Kind::Unsigned, 0)],
            mappings: vec![
                Mapping {
                    slot: U256::from(3),
                    by_address: true,
                    values: Layout {
                        values: vec![
                            value(0, 0, 32, Kind::Unsigned, 1),
                            value(1, 0, 16, Kind::Unsigned, 2),
                        ],
                        mappings: Vec::new(),
                    },
                },
                Mapping {
                    slot: U256::from(4),
                    by_address: false,
                    values: Layout {
                        values: Vec::new(),
                        mappings: vec![Mapping {
                            slot: U256::ZERO,
                            by_address: true,
                            values: Layout {
                                values: vec![value(0, 0, 12, Kind::Unsigned, 3)],
                                mappings: Vec::new(),
                            },
                        }],
                    },
                },
            ],
        };
        let index = Index::new(Vec::new());
        let buckets = Buckets::new(&index, vec![STRANGER, ACTOR]);
        let ids = |placed: Option<(&[Value], U256, u32)>| {
            placed.map(|(values, offset, class)| {
                let ids: Vec<u32> = values
                    .iter()
                    .filter(|value| value.slot == offset)
                    .map(|value| value.id)
                    .collect();
                (ids, class)
            })
        };
        assert_eq!(
            ids(buckets.placed(&layout, U256::ZERO, &[])),
            Some((vec![0], UNKEYED))
        );
        // The actor's entry, its second field, among unrelated hashes.
        let (actor, actor_pair) = entry(word(ACTOR), U256::from(3));
        let (_, noise) = entry(U256::from(99), U256::from(8));
        let pairs = [noise, actor_pair];
        assert_eq!(
            ids(buckets.placed(&layout, actor + U256::from(1), &pairs)),
            Some((vec![2], 1))
        );
        // Another address's entry shares one class.
        let other_key = address!("0x00000000000000000000000000000000000000ff");
        let (other, other_pair) = entry(word(other_key), U256::from(3));
        assert_eq!(
            ids(buckets.placed(&layout, other, &[other_pair])),
            Some((vec![1], OTHER_KEY))
        );
        // A mapping of mappings: the outer key's hash is the inner mapping's slot.
        let (outer, outer_pair) = entry(U256::from(7), U256::from(4));
        let (inner, inner_pair) = entry(word(STRANGER), outer);
        assert_eq!(
            ids(buckets.placed(&layout, inner, &[outer_pair, inner_pair])),
            Some((vec![3], 0))
        );
        // A hash of a mapping the layout doesn't have places nothing.
        let (stray, stray_pair) = entry(U256::from(1), U256::from(9));
        assert_eq!(ids(buckets.placed(&layout, stray, &[stray_pair])), None);
    }
}
