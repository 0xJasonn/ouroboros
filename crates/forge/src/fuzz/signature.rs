//! State signatures: novelty for a combination of state no kept state had, where every
//! slot and value bucket in it is old. Morpho's second market needs a state holding one
//! market and a second enabled ratio; each of its slots was set before, in other branches
//! of the state tree, so path, slot and value coverage see nothing new there.
//!
//! A state's signature is a hash of each mapping value's abstraction, from the storage
//! layouts [`Buckets`](super::buckets::Buckets) places writes in: how many entries hold it
//! nonzero, in log2 buckets. Fixed slots are left out: value buckets cover each on its own,
//! and with them in, `InvOrder`'s two independent counters cost a quarter of its finds over
//! 100 seeds (57 to 42). It is an XOR of one term per variable, so a call's writes update the parent's
//! signature in place. Signatures are relative to the root: setUp's own state is term 0.
//!
//! A signature counts as new by its residue modulo [`CAPACITY`], as Crucible truncates its
//! state fingerprint to the pool's capacity: at most that many states are kept for their
//! signature alone, so combinations can't crowd the pool.

use std::collections::BTreeMap;
use std::rc::Rc;

use alloy_primitives::{Address, U256};
use fixedbitset::FixedBitSet;

/// How many signature residues can count as new: an eighth of the default pool.
pub(crate) const CAPACITY: usize = 128;

/// A value under a mapping: its account and its number in the layout.
type Variable = (Address, u32);

/// A state's abstraction: its signature and, for values under mappings, how many entries
/// hold each one nonzero, relative to the root.
#[derive(Clone, Debug, Default)]
pub(crate) struct Abstract {
    signature: u64,
    entries: Rc<BTreeMap<Variable, i64>>,
}

impl Abstract {
    /// The child of `self` that a call's changes make.
    pub(crate) fn after(&self, changes: &[Change]) -> Self {
        let mut child = self.clone();
        for &Change { variable, was, is } in changes {
            let delta = i64::from(is) - i64::from(was);
            if delta == 0 {
                continue;
            }
            let entries = Rc::make_mut(&mut child.entries);
            let count = entries.entry(variable).or_default();
            let old = *count;
            *count += delta;
            child.signature ^= term(variable, log2(old)) ^ term(variable, log2(*count));
        }
        child
    }
}

/// A mapping entry's value a call wrote: whether it was and is nonzero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Change {
    pub(crate) variable: Variable,
    pub(crate) was: bool,
    pub(crate) is: bool,
}

/// The signature residues kept states reached, and those the current chain reached, which
/// count once the chain is kept.
pub(crate) struct Seen {
    kept: FixedBitSet,
    staged: Vec<usize>,
    /// How many calls reached each residue.
    hits: Vec<u32>,
}

impl Default for Seen {
    fn default() -> Self {
        Self {
            kept: FixedBitSet::with_capacity(CAPACITY),
            staged: Vec::new(),
            hits: vec![0; CAPACITY],
        }
    }
}

impl Seen {
    /// The residue of `state`'s signature if it is new, staged; each call counts as a hit.
    pub(crate) fn adds(&mut self, state: &Abstract) -> Option<usize> {
        let residue = usize::try_from(state.signature % CAPACITY as u64).unwrap_or(0);
        if let Some(hits) = self.hits.get_mut(residue) {
            *hits = hits.saturating_add(1);
        }
        if state.signature == 0 || self.kept.contains(residue) || self.staged.contains(&residue) {
            return None;
        }
        self.staged.push(residue);
        Some(residue)
    }

    /// How many calls reached `residue`.
    pub(crate) fn hits(&self, residue: usize) -> u32 {
        self.hits.get(residue).copied().unwrap_or(0)
    }

    /// Counts the chain's residues as reached.
    pub(crate) fn keep(&mut self) {
        for residue in self.staged.drain(..) {
            self.kept.insert(residue);
        }
    }

    /// Drops the chain's residues.
    pub(crate) fn forget(&mut self) {
        self.staged.clear();
    }
}

/// The term of `variable` at abstraction `level`; level 0, the root's, is no term.
fn term(variable: Variable, level: u64) -> u64 {
    if level == 0 {
        return 0;
    }
    let (address, id) = variable;
    let mut hash = level;
    for limb in U256::from_be_slice(address.as_slice()).as_limbs() {
        hash = mix(hash ^ limb);
    }
    mix(hash ^ u64::from(id)) | 1
}

/// SplitMix64's finalizer: every input bit moves about half the output bits.
fn mix(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// The log2 bucket of an entry count relative to the root: 0 for none more, then the
/// count's bit length, with counts below the root's apart from those above.
fn log2(count: i64) -> u64 {
    let bits = u64::from(64 - count.unsigned_abs().leading_zeros());
    if count < 0 { bits | 1 << 32 } else { bits }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(id: u32, was: bool, is: bool) -> Change {
        Change {
            variable: (Address::with_last_byte(1), id),
            was,
            is,
        }
    }

    /// A signature follows each mapping value's entry count in log2 buckets: counts in one
    /// bucket share it, counts in another don't, and clearing what was set comes back to the
    /// root's.
    #[test]
    fn a_signature_follows_entry_counts_in_log2_buckets() {
        let root = Abstract::default();
        let one = root.after(&[set(0, false, true)]);
        let two = one.after(&[set(0, false, true)]);
        let three = two.after(&[set(0, false, true)]);
        assert_ne!(one.signature, root.signature);
        assert_ne!(two.signature, one.signature);
        assert_eq!(three.signature, two.signature);
        // Another value's count is a term of its own; a rewrite of a set entry changes nothing.
        let other = one.after(&[set(1, false, true), set(0, true, true)]);
        assert_ne!(other.signature, two.signature);
        assert_eq!(other.entries[&(Address::with_last_byte(1), 0)], 1);
        let cleared = two.after(&[set(0, true, false), set(0, true, false)]);
        assert_eq!(cleared.signature, root.signature);
        // Below the root's count is apart from above it.
        let below = root.after(&[set(0, true, false)]);
        assert_ne!(below.signature, one.signature);
        assert_ne!(below.signature, root.signature);
    }

    /// A residue is new once: staged by the chain that reached it, kept with the chain or
    /// dropped with it, and never for the root's signature. Every call counts a hit.
    #[test]
    fn a_signature_residue_counts_as_new_once_its_chain_is_kept() {
        let mut seen = Seen::default();
        let state = Abstract::default().after(&[set(0, false, true)]);
        let residue = usize::try_from(state.signature % CAPACITY as u64).unwrap();
        assert_eq!(seen.adds(&Abstract::default()), None);
        assert_eq!(seen.adds(&state), Some(residue));
        assert_eq!(seen.adds(&state), None, "staged");
        seen.forget();
        assert_eq!(seen.adds(&state), Some(residue));
        seen.keep();
        assert_eq!(seen.adds(&state), None, "kept");
        assert_eq!(seen.hits(residue), 4);
    }
}
