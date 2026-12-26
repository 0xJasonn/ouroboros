//! The inputs of storage slots solc folds into constants, such as `m[3]` written as
//! `keccak256(3 . 0)`, so that [`ExprPool::keccak_base`] decodes them as it does slots the
//! run hashed itself. As hevm's `EVM.Keccak.Preimages` (PR #1104): a table of the slots of
//! small keys at small slots, and searches below the slots it finds for slots nested in
//! them. Each input found is the real one, so recording it adds only a fact.

use std::collections::BTreeSet;
use std::sync::OnceLock;

use alloy_primitives::{U256, keccak256};

use crate::{ExprPool, HASH_FLOOR};

/// Keys and slots below this are tried everywhere: enum values, small ids and indices,
/// and the slots of a contract's own variables.
const SMALL: u64 = 256;
/// Levels below a found slot searched for slots nested in it, as `m[a][b][c]`.
const DEPTH: usize = 3;
/// Field offsets and indices tried on a found slot as the parent of a nested one.
const DERIVED_OFFSETS: u64 = 16;
/// Literals tried as keys at small slots, as an address keying a mapping.
const LARGE_KEYS: usize = 1024;
/// Literals tried as `bytes4` keys at small slots besides, as a selector keying a mapping.
pub(crate) const SELECTOR_KEYS: usize = 512;

#[derive(Clone, Copy, Debug)]
enum Preimage {
    Mapping { key: U256, parent: U256 },
    Array { parent: U256 },
}

impl Preimage {
    fn bytes(self) -> Vec<u8> {
        match self {
            Self::Mapping { key, parent } => {
                let mut bytes = key.to_be_bytes::<32>().to_vec();
                bytes.extend(parent.to_be_bytes::<32>());
                bytes
            }
            Self::Array { parent } => parent.to_be_bytes::<32>().to_vec(),
        }
    }

    fn parent(self) -> U256 {
        match self {
            Self::Mapping { key: _, parent } | Self::Array { parent } => parent,
        }
    }

    fn hash(self) -> U256 {
        U256::from_be_bytes(keccak256(self.bytes()).0)
    }
}

/// Slots by hash, sorted, for the largest at or below a constant.
struct Table(Vec<(U256, Preimage)>);

impl Table {
    fn new(preimages: impl IntoIterator<Item = Preimage>) -> Self {
        Self::hashed(
            preimages
                .into_iter()
                .map(|preimage| (preimage.hash(), preimage))
                .collect(),
        )
    }

    fn hashed(mut entries: Vec<(U256, Preimage)>) -> Self {
        entries.sort_unstable_by_key(|&(hash, _)| hash);
        Self(entries)
    }

    /// The slot `value` is a field or element of: the largest hash at or below it, if
    /// less than `2^64` below, as [`ExprPool::keccak_base`] decodes.
    fn base(&self, value: U256) -> Option<(U256, Preimage)> {
        let below = self.0.partition_point(|&(hash, _)| hash <= value);
        let &(hash, preimage) = self.0.get(below.checked_sub(1)?)?;
        (value - hash < U256::from(1u8) << 64usize).then_some((hash, preimage))
    }
}

fn mappings(keys: &[U256], parents: &[U256]) -> impl Iterator<Item = Preimage> {
    keys.iter().flat_map(move |&key| {
        parents
            .iter()
            .map(move |&parent| Preimage::Mapping { key, parent })
    })
}

fn small() -> Vec<U256> {
    (0..SMALL).map(U256::from).collect()
}

/// Shared by every run: mappings with small keys at small slots or held in an array at a
/// small slot, and arrays at small slots or held in such a mapping. An array at a small
/// slot itself the pool knows already.
fn shared() -> &'static Table {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| {
        let small = small();
        let mut entries: Vec<(U256, Preimage)> = mappings(&small, &small)
            .map(|preimage| (preimage.hash(), preimage))
            .collect();
        #[expect(
            clippy::needless_collect,
            reason = "entries is extended below, so held can't keep borrowing it"
        )]
        let held: Vec<Preimage> = entries
            .iter()
            .map(|&(parent, _)| Preimage::Array { parent })
            .collect();
        let arrays: Vec<U256> = small
            .iter()
            .map(|&parent| Preimage::Array { parent }.hash())
            .collect();
        entries.extend(
            held.into_iter()
                .chain(mappings(&small, &arrays))
                .map(|preimage| (preimage.hash(), preimage)),
        );
        Table::hashed(entries)
    })
}

/// `value` as the `bytes4` key a selector is, which a mapping hashes at the top of its word;
/// `None` for a number no selector is likely to be.
pub fn selector_key(value: U256) -> Option<U256> {
    (value.bit_len() > 24 && value.bit_len() <= 32).then(|| value << 224usize)
}

/// The inputs of the constants among `literals` that are storage slots of a small key at a
/// small slot, fields of one, or nested below one, with any of the literals as a key too,
/// for [`ExprPool::keccak_bytes`]. Constants below [`HASH_FLOOR`] are never hashes, and
/// those a new pool decodes already are left alone.
pub fn slot_inputs(literals: impl IntoIterator<Item = U256>) -> Vec<Vec<u8>> {
    let mut pool = ExprPool::new();
    let mut inputs = Vec::new();
    let literals: BTreeSet<U256> = literals.into_iter().collect();
    let mut targets: BTreeSet<U256> = literals
        .iter()
        .copied()
        .filter(|&value| value >= HASH_FLOOR && pool.keccak_base(value).is_none())
        .collect();
    if targets.is_empty() {
        return inputs;
    }
    let large: Vec<U256> = literals
        .iter()
        .copied()
        .filter(|&value| value >= U256::from(SMALL))
        .take(LARGE_KEYS)
        .chain(
            literals
                .iter()
                .copied()
                .filter_map(selector_key)
                .take(SELECTOR_KEYS),
        )
        .collect();
    let mut tables = vec![Table::new(mappings(&large, &small()))];
    let mut keys = small();
    keys.extend(large);
    let mut bases = BTreeSet::new();
    let mut expanded = BTreeSet::new();
    for depth in 0..=DEPTH {
        let mut unresolved = BTreeSet::new();
        for target in std::mem::take(&mut targets) {
            let found = std::iter::once(shared())
                .chain(&tables)
                .filter_map(|table| table.base(target))
                .max_by_key(|&(hash, _)| hash);
            let Some((hash, preimage)) = found else {
                unresolved.insert(target);
                continue;
            };
            let bytes = preimage.bytes();
            pool.keccak_bytes(&bytes);
            inputs.push(bytes);
            bases.insert(hash);
            let parent = preimage.parent();
            if parent >= HASH_FLOOR && pool.keccak_base(parent).is_none() {
                targets.insert(parent);
            }
        }
        let fresh: Vec<U256> = bases.difference(&expanded).copied().collect();
        if depth == DEPTH || fresh.is_empty() {
            // Out of levels: only the parents of what was found are still looked up.
            continue;
        }
        expanded.extend(fresh.iter().copied());
        let parents: Vec<U256> = fresh
            .iter()
            .flat_map(|&base| (0..DERIVED_OFFSETS).map(move |offset| base + U256::from(offset)))
            .collect();
        tables
            .push(Table::new(mappings(&keys, &parents).chain(
                parents.iter().map(|&parent| Preimage::Array { parent }),
            )));
        targets.extend(unresolved);
    }
    inputs
}
