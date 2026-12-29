//! The mapping entries a call set or cleared, for the state signature: each write a call made
//! is matched to the mapping values it changed through the storage layout of the contract at
//! that account.
//!
//! A write into a mapping is traced back through the call's 64-byte hashes: an entry's slot is a
//! recorded hash plus a small offset, and the hash's second word is the mapping's slot, itself a
//! hash for a mapping of mappings.

use alloy_primitives::{Address, B256, U256};
use ouroboros_concrete::{Pairs, Trace, World};
use rustc_hash::FxHashMap;

use super::signature::Change;
use crate::artifacts::Index;
use crate::layout::{Layout, Mapping, Value};

/// The most codes [`Entries`] remembers the layout of: a contract with an immutable that
/// differs each time is another code on each deployment.
const MAX_LAYOUTS: usize = 4096;

pub(crate) struct Entries<'a> {
    index: &'a Index,
    /// Each code met, by hash, as the layout of the artifact it is, if any.
    layouts: FxHashMap<B256, Option<&'a Layout>>,
}

impl<'a> Entries<'a> {
    pub(crate) fn new(index: &'a Index) -> Self {
        Self {
            index,
            layouts: FxHashMap::default(),
        }
    }

    /// What the writes `trace` recorded, which left `world` as it is, did to mapping entries: in
    /// `changes`, each value under a mapping they changed, by whether it was and is nonzero, an
    /// entry's key left out. Fixed slots are left out: combinations of independent counters,
    /// such as `InvOrder`'s two, only churn the pool. The slots of those entries go to `folded`:
    /// a mapping's entries count for coverage by how many there are, through the signature, not
    /// each by its slot, which would make every new key new coverage.
    pub(crate) fn read(
        &mut self,
        world: &World,
        trace: &Trace,
        changes: &mut Vec<Change>,
        folded: &mut Vec<(Address, U256)>,
    ) {
        changes.clear();
        folded.clear();
        for write in &trace.writes {
            let Some(account) = world.accounts.get(&write.address) else {
                continue;
            };
            let code = &account.code;
            let index = self.index;
            if self.layouts.len() == MAX_LAYOUTS {
                self.layouts.clear();
            }
            let Some(layout) = *self
                .layouts
                .entry(code.hash())
                .or_insert_with(|| index.deployed_as(code.bytes()).next().map(|a| &a.layout))
            else {
                continue;
            };
            let Some((values, offset)) = placed(layout, write.key, &trace.pairs) else {
                continue;
            };
            for value in values.iter().filter(|value| value.slot == offset) {
                let (old, new) = (bits(value, write.old), bits(value, write.new));
                if old == new {
                    continue;
                }
                if !folded.contains(&(write.address, write.key)) {
                    folded.push((write.address, write.key));
                }
                changes.push(Change {
                    variable: (write.address, value.id),
                    was: !old.is_zero(),
                    is: !new.is_zero(),
                });
            }
        }
    }
}

/// The values of the mapping of `layout` that `key` is in an entry of, and the slot within
/// them; `None` for a slot in no mapping the layout has.
fn placed<'l>(layout: &'l Layout, key: U256, pairs: &Pairs) -> Option<(&'l [Value], U256)> {
    // The offsets past each hash, from the entry outward.
    let mut path = Vec::new();
    let mut at = key;
    while let Some(pair) = pairs.of_any(at) {
        path.push(at - pair.hash);
        at = pair.base;
        if path.len() > 16 {
            return None;
        }
    }
    let mut offset = path.pop()?;
    let mut mapping: &Mapping = layout.mappings.iter().find(|m| m.slot == at)?;
    while let Some(next) = path.pop() {
        mapping = mapping
            .values
            .mappings
            .iter()
            .find(|inner| inner.slot == offset)?;
        offset = next;
    }
    Some((&mapping.values.values, offset))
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

#[cfg(test)]
mod tests {
    use super::*;

    use std::rc::Rc;
    use std::sync::Arc;

    use alloy_json_abi::JsonAbi;
    use alloy_primitives::{address, keccak256};
    use ouroboros_concrete::{Account, Code, Pair, Write};
    use ouroboros_evm::Hardfork;

    use crate::artifacts::{Artifact, Natspec};

    const ACTOR: Address = address!("0x0000000000000000000000000000000000010000");
    const STRANGER: Address = address!("0x00000000000000000000000000000000000b0b00");

    fn value(slot: u64, offset: u8, bytes: u8, id: u32) -> Value {
        Value {
            slot: U256::from(slot),
            offset,
            bytes,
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

    /// A signature's changes are mapping entries alone, each by whether its value was and is
    /// nonzero, every key under one variable; fixed slots give none, and only the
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
                values: vec![value(0, 0, 32, 0)],
                mappings: vec![Mapping {
                    slot: U256::from(3),
                    values: Layout {
                        values: vec![value(0, 0, 32, 1)],
                        mappings: Vec::new(),
                    },
                }],
            },
        }]);
        let at = Address::repeat_byte(9);
        let mut world = World::default();
        for (address, code) in [
            (at, code),
            (Address::repeat_byte(8), vec![0x60, 0x02, 0x00]),
        ] {
            let account = Account::with_code(Rc::new(Code::new(&code, Hardfork::Osaka)));
            world.accounts.insert(address, account);
        }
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
                // Nothing changed, then an account no artifact describes.
                write(actor, 1, 1),
                Write {
                    address: Address::repeat_byte(8),
                    ..write(actor, 0, 1)
                },
                write(actor, 0, 1),
                write(stranger, 4, 0),
                write(stranger, 0, 2),
            ],
            ..Trace::default()
        };
        let mut entries = Entries::new(&index);
        let mut changes = vec![Change {
            variable: (at, 7),
            was: true,
            is: true,
        }];
        let mut folded = vec![(at, U256::from(99))];
        entries.read(&world, &trace, &mut changes, &mut folded);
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

    /// Codes past [`MAX_LAYOUTS`] are looked up again, none kept beyond it.
    #[test]
    fn layouts_are_remembered_for_so_many_codes() {
        let index = Index::new(Vec::new());
        let mut entries = Entries::new(&index);
        for n in 0..=MAX_LAYOUTS {
            let code = Code::new(&n.to_be_bytes(), Hardfork::Osaka);
            let mut world = World::default();
            world
                .accounts
                .insert(ACTOR, Account::with_code(Rc::new(code)));
            let trace = Trace {
                writes: vec![Write {
                    address: ACTOR,
                    key: U256::ZERO,
                    old: U256::ZERO,
                    new: U256::from(1),
                }],
                ..Trace::default()
            };
            entries.read(&world, &trace, &mut Vec::new(), &mut Vec::new());
            assert!((1..=MAX_LAYOUTS).contains(&entries.layouts.len()));
        }
        assert_eq!(entries.layouts.len(), 1);
    }

    #[test]
    fn packed_values_take_their_own_bits() {
        let word = (U256::from(1) << 192) | (U256::from(7) << 128) | U256::from(u128::MAX);
        assert_eq!(bits(&value(1, 0, 16, 0), word), U256::from(u128::MAX));
        assert_eq!(bits(&value(1, 16, 8, 1), word), U256::from(7));
        assert_eq!(bits(&value(1, 24, 1, 2), word), U256::from(1));
        assert_eq!(bits(&value(0, 0, 32, 3), word), word);
    }

    #[test]
    fn a_write_is_placed_through_its_mapping_hashes() {
        // Slot 0: a value. Slot 3: address => struct of two slots. Slot 4: uint256 =>
        // address => uint96.
        let layout = Layout {
            values: vec![value(0, 0, 32, 0)],
            mappings: vec![
                Mapping {
                    slot: U256::from(3),
                    values: Layout {
                        values: vec![value(0, 0, 32, 1), value(1, 0, 16, 2)],
                        mappings: Vec::new(),
                    },
                },
                Mapping {
                    slot: U256::from(4),
                    values: Layout {
                        values: Vec::new(),
                        mappings: vec![Mapping {
                            slot: U256::ZERO,
                            values: Layout {
                                values: vec![value(0, 0, 12, 3)],
                                mappings: Vec::new(),
                            },
                        }],
                    },
                },
            ],
        };
        let ids = |placed: Option<(&[Value], U256)>| {
            placed.map(|(values, offset)| {
                values
                    .iter()
                    .filter(|value| value.slot == offset)
                    .map(|value| value.id)
                    .collect::<Vec<u32>>()
            })
        };
        // A fixed slot is in none.
        assert_eq!(ids(placed(&layout, U256::ZERO, &Pairs::default())), None);
        // The actor's entry, its second field, among unrelated hashes.
        let (actor, actor_pair) = entry(word(ACTOR), U256::from(3));
        let (_, noise) = entry(U256::from(99), U256::from(8));
        let pairs = Pairs::from_iter([noise, actor_pair]);
        assert_eq!(
            ids(placed(&layout, actor + U256::from(1), &pairs)),
            Some(vec![2])
        );
        // Another key's entry holds the same values.
        let other_key = address!("0x00000000000000000000000000000000000000ff");
        let (other, other_pair) = entry(word(other_key), U256::from(3));
        assert_eq!(
            ids(placed(&layout, other, &Pairs::from_iter([other_pair]))),
            Some(vec![1])
        );
        // A mapping of mappings: the outer key's hash is the inner mapping's slot.
        let (outer, outer_pair) = entry(U256::from(7), U256::from(4));
        let (inner, inner_pair) = entry(word(STRANGER), outer);
        assert_eq!(
            ids(placed(
                &layout,
                inner,
                &Pairs::from_iter([outer_pair, inner_pair])
            )),
            Some(vec![3])
        );
        // A hash of a mapping the layout doesn't have places nothing.
        let (stray, stray_pair) = entry(U256::from(1), U256::from(9));
        assert_eq!(
            ids(placed(&layout, stray, &Pairs::from_iter([stray_pair]))),
            None
        );
    }
}
