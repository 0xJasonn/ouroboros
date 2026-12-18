//! The coverage the kept calls found, by where each call came from: the fuzzer's own draws
//! (`call`, `mutated`, `repeat`, `transplant`, a chain's `tail` property), the directed calls,
//! the input domains or the symbolic worker (`worker`, `gap`). The run reports it at its end,
//! so a helper's share of the coverage shows beside the fuzzer's, as Echidna labels each
//! worker's finds.

use std::collections::BTreeMap;
use std::fmt;

/// By source, the calls that found coverage and what they found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Found(BTreeMap<&'static str, Finds>);

/// What one source's calls found: how many calls found anything, and the paths, changed
/// slots and value buckets new to the campaign among them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Finds {
    pub calls: u64,
    pub paths: u64,
    pub slots: u64,
    pub values: u64,
}

impl Found {
    /// Counts a call from `source` that found `[paths, slots, values]`; one that found none
    /// isn't counted.
    pub(super) fn add(&mut self, source: &'static str, [paths, slots, values]: [usize; 3]) {
        if paths == 0 && slots == 0 && values == 0 {
            return;
        }
        let finds = self.0.entry(source).or_default();
        finds.calls += 1;
        finds.paths += count(paths);
        finds.slots += count(slots);
        finds.values += count(values);
    }

    /// Adds another campaign's finds, as a parallel run sums its workers'.
    pub(super) fn merge(&mut self, other: &Self) {
        for (&source, other) in &other.0 {
            let finds = self.0.entry(source).or_default();
            finds.calls += other.calls;
            finds.paths += other.paths;
            finds.slots += other.slots;
            finds.values += other.values;
        }
    }

    /// What `source`'s calls found.
    pub fn get(&self, source: &str) -> Finds {
        self.0.get(source).copied().unwrap_or_default()
    }
}

/// `call 120 (98 paths, 20 slots, 7 values); worker 3 (2 paths, 1 slot, 0 values)`, the
/// sources by name; `none` when no call found anything.
impl fmt::Display for Found {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("none");
        }
        for (at, (source, finds)) in self.0.iter().enumerate() {
            if at > 0 {
                f.write_str("; ")?;
            }
            write!(
                f,
                "{source} {} ({}, {}, {})",
                finds.calls,
                plural(finds.paths, "path"),
                plural(finds.slots, "slot"),
                plural(finds.values, "value"),
            )?;
        }
        Ok(())
    }
}

fn count(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

fn plural(n: u64, word: &str) -> String {
    if n == 1 {
        format!("1 {word}")
    } else {
        format!("{n} {word}s")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn calls_that_found_nothing_are_left_out_and_sources_sum_across_campaigns() {
        let mut found = Found::default();
        assert_eq!(found.to_string(), "none");
        found.add("call", [2, 1, 0]);
        found.add("call", [0, 0, 0]);
        found.add("worker", [1, 0, 1]);
        assert_eq!(
            found.get("call"),
            Finds {
                calls: 1,
                paths: 2,
                slots: 1,
                values: 0
            }
        );
        let mut other = Found::default();
        other.add("worker", [0, 2, 0]);
        other.add("gap", [1, 0, 0]);
        found.merge(&other);
        assert_eq!(
            found.get("worker"),
            Finds {
                calls: 2,
                paths: 1,
                slots: 2,
                values: 1
            }
        );
        assert_eq!(found.get("domain"), Finds::default());
        assert_eq!(
            found.to_string(),
            "call 1 (2 paths, 1 slot, 0 values); gap 1 (1 path, 0 slots, 0 values); \
             worker 2 (1 path, 2 slots, 1 value)"
        );
    }
}
