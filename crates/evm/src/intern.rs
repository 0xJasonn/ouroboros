//! Lists of `u32` in one flat arena, and an interner that stores each distinct list once:
//! an id is its list's position, and the interner's table holds only ids, so interning
//! allocates nothing per list.

use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;

/// Lists in one arena: list `i` is `words[starts[i]..starts[i + 1]]`.
#[derive(Clone, Debug, Default)]
pub(crate) struct Lists {
    words: Vec<u32>,
    starts: Vec<u32>,
}

impl Lists {
    /// Room for `lists` lists of `words` words in all before it grows.
    pub(crate) fn with_capacity(lists: usize, words: usize) -> Self {
        Self {
            words: Vec::with_capacity(words),
            starts: Vec::with_capacity(lists + 1),
        }
    }

    /// List `id`, or the empty list for an id not interned.
    pub(crate) fn get(&self, id: u32) -> &[u32] {
        let id = id as usize;
        let (Some(&start), Some(&end)) = (self.starts.get(id), self.starts.get(id + 1)) else {
            return &[];
        };
        self.words
            .get(start as usize..end as usize)
            .unwrap_or_default()
    }

    /// How many lists there are.
    pub(crate) fn len(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }

    /// Appends `list`, returning its id.
    pub(crate) fn push(&mut self, list: &[u32]) -> u32 {
        if self.starts.is_empty() {
            self.starts.push(0);
        }
        let id = index(self.len());
        self.words.extend_from_slice(list);
        self.starts.push(index(self.words.len()));
        id
    }
}

/// Interns lists into [`Lists`].
#[derive(Default)]
pub(crate) struct Interner {
    lists: Lists,
    table: HashTable<u32>,
}

impl Interner {
    /// The id of `list`, if it is interned.
    pub(crate) fn find(&self, list: &[u32]) -> Option<u32> {
        let hash = FxBuildHasher.hash_one(list);
        self.table
            .find(hash, |&id| self.lists.get(id) == list)
            .copied()
    }

    /// The id of `list`, interned if new.
    pub(crate) fn intern(&mut self, list: &[u32]) -> u32 {
        let hash = FxBuildHasher.hash_one(list);
        let Self { lists, table } = self;
        if let Some(&id) = table.find(hash, |&id| lists.get(id) == list) {
            return id;
        }
        let id = lists.push(list);
        table.insert_unique(hash, id, |&id| FxBuildHasher.hash_one(lists.get(id)));
        id
    }
}

fn index(i: usize) -> u32 {
    // Lists are interned from code of at most a few hundred kilobytes.
    u32::try_from(i).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_list_interned_twice_has_one_id_and_reads_back_as_it_was() {
        let mut interner = Interner::default();
        assert_eq!(interner.find(&[]), None);
        let a = interner.intern(&[1, 2, 3]);
        let empty = interner.intern(&[]);
        let b = interner.intern(&[1, 2]);
        assert_eq!(interner.intern(&[1, 2, 3]), a);
        assert_eq!(interner.intern(&[]), empty);
        assert_eq!((a, empty, b), (0, 1, 2));
        assert_eq!(interner.find(&[1, 2]), Some(b));
        assert_eq!(interner.find(&[2, 1]), None);
        assert_eq!(interner.lists.get(a), [1, 2, 3]);
        assert_eq!(interner.lists.get(empty), [] as [u32; 0]);
        assert_eq!(interner.lists.get(b), [1, 2]);
        assert_eq!(interner.lists.get(3), [] as [u32; 0]);
    }

    #[test]
    fn lists_past_the_tables_growth_are_all_found() {
        let mut interner = Interner::default();
        let ids: Vec<u32> = (0..1000u32).map(|i| interner.intern(&[i, i % 7])).collect();
        for (i, &id) in (0..1000u32).zip(&ids) {
            assert_eq!(interner.find(&[i, i % 7]), Some(id));
            assert_eq!(interner.lists.get(id), [i, i % 7]);
        }
    }
}
