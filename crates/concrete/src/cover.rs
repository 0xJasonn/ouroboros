//! What a fuzzer's kept calls covered, and whether another call adds to it: novelty is
//! state coverage, not edges. A call adds to it when it runs a viable path no kept call
//! ran, a Ball–Larus id over relevant branches ([`track`]), changes a slot no kept call
//! changed, or puts a variable in a value bucket no kept call did ([`ValueKey`]; the caller
//! classes the writes, from the contracts' storage layouts).
//!
//! Code is one program whatever its immutables: a [`Template`] names the bytes a constructor
//! fills, so each `new` of a contract that stores a price or an address in an immutable
//! shares the first one's analysis, paths, slots and value buckets, rather than counting as
//! new code. Slots and buckets are keyed by program, not account, for the same reason.

use alloy_primitives::{Address, B256, U256, keccak256};
use fixedbitset::FixedBitSet;
use ouroboros_evm::{End, EntryKind, Leaf, NumberedPath, Opcode, PathEnd, Target};
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use std::collections::BTreeMap;
use std::hash::{BuildHasher, BuildHasherDefault, Hash};
use std::ops::Range;

use crate::conditions::Conditions;
use crate::track::{self, Analysis, Detail, Flip, WalkEnd};
use crate::{Pair, Trace, World};

/// A path a frame ran: its code by index into [`Coverage::analyses`], the function
/// ([`NO_FUNCTION`] for the dispatcher alone), where the piece starts, and its id.
type PathKey = (u32, u32, u32, u64);

/// A function's path as [`Frontier`] counts it: its code, by the index [`Coverage::code`]
/// takes, the function's index among the code's, and the path's pruned id.
pub type PathId = (u32, u32, u64);

/// What of an account's storage a call changed: its account's code by index into
/// [`Coverage::analyses`] ([`NO_PROGRAM`] for an account the call left without one), and
/// the [`Stored`]. Keyed by program, not account, so a handler that deploys the same contract
/// on every call changes the same slots each time, not new ones.
type SlotKey = (u32, Stored);

/// Slot coverage's unit of storage: a slot, or an entry of a mapping or array as one with
/// all the others, so that a call writing the entry for a fresh key, as each new vault, asset
/// or nonce is, adds nothing a call before it hadn't. Counted by key, each entry would be new
/// coverage once, a state kept for it, and stay as rare as when it was found.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Stored {
    /// A slot past none of the call's hashes: a variable the layout places.
    Slot(U256),
    /// An entry, or a field of one, of the mapping at this slot, nested mappings followed to
    /// the outermost.
    Entry(U256),
    /// Any other hashed slot: an array's element, or a slot hashed in assembly.
    Hashed,
}

/// How far past its entry's hash a field may lie: a struct of up to this many slots.
pub const MAX_FIELD: u64 = 256;

/// A variable in a value bucket, as [`ValueKey`] with its account's program in place of the
/// account, as [`SlotKey`] has.
type BucketKey = (u32, u32, u32, u8);

/// The walks of a call's frames, and beside them the program each frame's code is
/// ([`NO_PROGRAM`] for none).
struct Walked {
    programs: Vec<u32>,
    walks: Vec<track::FrameWalk>,
}

impl Walked {
    fn frames(&self) -> impl Iterator<Item = (u32, &track::FrameWalk)> {
        self.programs.iter().copied().zip(&self.walks)
    }
}

/// A program's relevant `JUMPI`s, by pc, and the sides of them kept paths take, at
/// `2 * pc + side` (side 0 the jump).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Sides {
    relevant: FixedBitSet,
    taken: FixedBitSet,
}

/// What a call would add to the coverage, as told from a symbolic path before any input is
/// solved for: its world's accounts by program, and per program the sides kept paths take
/// and the slots kept calls changed ([`Coverage::novelty`]). Owned, for another thread.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Novelty {
    programs: FxHashMap<Address, u32>,
    sides: Vec<Sides>,
    slots: FxHashSet<SlotKey>,
}

impl Novelty {
    /// Whether the side of the `JUMPI` at `pc` in the code `code` holds (jumping if
    /// `jumped`) is relevant and no kept path takes it: a call taking it runs a path no kept
    /// call ran, at least where the branch is relevant in the context it runs in.
    pub fn side(&self, code: Address, pc: usize, jumped: bool) -> bool {
        let Some(sides) = self
            .programs
            .get(&code)
            .and_then(|&program| self.sides.get(program as usize))
        else {
            return false;
        };
        sides.relevant.contains(pc) && !sides.taken.contains(pc * 2 + usize::from(!jumped))
    }

    /// Whether `key` of `address` is a slot no kept call changed. A hashed slot never is
    /// here: which mapping it is an entry of takes the hashes of the call that writes it.
    pub fn slot(&self, address: Address, key: U256) -> bool {
        !hashed(key)
            && self
                .programs
                .get(&address)
                .is_some_and(|&program| !self.slots.contains(&(program, Stored::Slot(key))))
    }
}

/// Whether `key` is a hashed slot: past any slot a layout gives a variable.
fn hashed(key: U256) -> bool {
    key > U256::from(u64::MAX)
}

/// What `key` of `address` is, by the mapping lookups `pairs` the call made.
fn stored(address: Address, key: U256, pairs: &[Pair]) -> Stored {
    if !hashed(key) {
        return Stored::Slot(key);
    }
    let mut at = key;
    // Each step goes out one mapping, so there are at most as many as lookups.
    for _ in 0..pairs.len() {
        let Some(pair) = pairs.iter().find(|pair| {
            pair.address == address && pair.hash <= at && at - pair.hash < U256::from(MAX_FIELD)
        }) else {
            break;
        };
        if !hashed(pair.base) {
            return Stored::Entry(pair.base);
        }
        at = pair.base;
    }
    Stored::Hashed
}

/// The most states [`Coverage::reached_from`] keeps a path's first call from, the lowest:
/// [`Coverage::frontier`] takes the lowest, and the others stand in once a campaign drops
/// its state. One per state would grow with every state a campaign holds; fewer than 64
/// on Superform's `CryticTester` found its failures later, at 4 three of them not in 12 minutes.
const MAX_REACHING: usize = 64;

/// The program of an account the call left without one.
const NO_PROGRAM: u32 = u32::MAX;

/// The function of a frame the dispatcher never handed on.
const NO_FUNCTION: u32 = u32::MAX;

/// The most pruned ids a function may have for [`Coverage::frontier`] to list its gaps: each
/// is decoded against each id calls ran.
const MAX_LISTED: u64 = 4096;

/// A variable in a value bucket: the account, the variable's number in its layout, the
/// class of the mapping key it lies under, and the bucket.
pub type ValueKey = (Address, u32, u32, u8);

/// A program whose deployed code differs from deployment to deployment only in `masked`: its
/// length, those `(start, length)` ranges, and the hash of its code with them zeroed.
#[derive(Clone, Debug)]
pub struct Template {
    len: usize,
    masked: Vec<(usize, usize)>,
    hash: B256,
}

impl Template {
    /// `code`'s template, with `masked` the ranges its constructor or linker fills; none for
    /// code with no such range, or one past its end.
    pub fn new(code: &[u8], masked: Vec<(usize, usize)>) -> Option<Self> {
        let hash = masked_hash(code, &masked)?;
        (!masked.is_empty()).then_some(Self {
            len: code.len(),
            masked,
            hash,
        })
    }

    /// Whether `code` is this program: as long, and the same outside its masked ranges.
    pub fn matches(&self, code: &[u8]) -> bool {
        self.len == code.len() && masked_hash(code, &self.masked) == Some(self.hash)
    }
}

/// The hash of `code` with the `masked` ranges zeroed, if they all lie in it.
fn masked_hash(code: &[u8], masked: &[(usize, usize)]) -> Option<B256> {
    let mut bytes = code.to_vec();
    for &(start, length) in masked {
        bytes.get_mut(start..start.checked_add(length)?)?.fill(0);
    }
    Some(keccak256(bytes))
}

#[derive(Default)]
pub struct Coverage {
    templates: Vec<Template>,
    /// Each code walked, by hash, as its index into `analyses`, and each [`Template`] met, by
    /// its hash.
    codes: FxHashMap<B256, u32>,
    analyses: Vec<Analysis>,
    /// By program, as `analyses`: its relevant `JUMPI`s and the sides of them kept paths
    /// take.
    sides: Vec<Sides>,
    paths: FxHashSet<PathKey>,
    slots: FxHashSet<SlotKey>,
    values: FxHashSet<BucketKey>,
    /// What the calls since the last [`Coverage::keep`] or [`Coverage::forget`] found that
    /// isn't covered yet.
    new_paths: Vec<PathKey>,
    new_slots: Vec<SlotKey>,
    new_values: Vec<BucketKey>,
    /// How many of each the last call found before it: what [`Coverage::retract`] goes back
    /// to.
    before_last: (usize, usize, usize),
    /// The blocks calls ran, once [`Coverage::record_lines`] asks for them.
    lines: Option<Lines>,
    /// How many calls [`Coverage::adds`] looked at reached each path, slot and value
    /// bucket, by [`feature`] hash: how rare what a state first reached has stayed.
    hits: FxHashMap<u64, u32>,
    /// The paths each state's calls ran, once [`Coverage::record_reach`] asks for them.
    reach: Option<Reach>,
    /// The comparison sites calls ran, by program, and how close kept calls came to the
    /// outcomes none had there.
    conditions: Conditions,
}

impl Coverage {
    /// No coverage yet, with code matching one of `templates` taken as its program.
    pub fn new(templates: Vec<Template>) -> Self {
        Self {
            templates,
            ..Self::default()
        }
    }

    /// Whether the call `trace` recorded, on `world` as it left it, ran a path, changed a
    /// slot or reached one of the `values` that no kept call did. A slot in `folded` doesn't
    /// count on its own: the caller counts it with others, as a mapping's entries count
    /// together. What it found counts only once [`Coverage::keep`] keeps it, with what the
    /// calls before it since the last keep or forget found.
    pub fn adds(
        &mut self,
        world: &World,
        trace: &Trace,
        values: &[ValueKey],
        folded: &[(Address, U256)],
    ) -> bool {
        let before = self.staged();
        self.before_last = before;
        self.conditions.start();
        let walks = self.walk(world, trace);
        self.mark(&walks, true);
        let keys = Self::path_keys(&walks);
        for &key in &keys {
            *self.hits.entry(feature(&key)).or_default() += 1;
            if !self.paths.contains(&key) && !self.new_paths.contains(&key) {
                self.new_paths.push(key);
            }
        }
        if let Some(reach) = &mut self.reach {
            reach.last = keys;
        }
        let mut slots: Vec<SlotKey> = trace
            .writes
            .iter()
            .filter(|write| write.old != write.new && !folded.contains(&(write.address, write.key)))
            .map(|write| {
                (
                    self.program_at(world, write.address),
                    stored(write.address, write.key, &trace.pairs),
                )
            })
            .collect();
        slots.sort_unstable();
        slots.dedup();
        for slot in slots {
            *self.hits.entry(feature(&slot)).or_default() += 1;
            if !self.slots.contains(&slot) && !self.new_slots.contains(&slot) {
                self.new_slots.push(slot);
            }
        }
        let mut buckets: Vec<BucketKey> = values
            .iter()
            .map(|&(address, variable, class, bucket)| {
                (self.program_at(world, address), variable, class, bucket)
            })
            .collect();
        buckets.sort_unstable();
        buckets.dedup();
        for value in buckets {
            *self.hits.entry(feature(&value)).or_default() += 1;
            if !self.values.contains(&value) && !self.new_values.contains(&value) {
                self.new_values.push(value);
            }
        }
        self.staged() != before
    }

    /// The index in `analyses` of the program `bytes` is: its template's when it has one,
    /// analysed the first time any code of it is met.
    fn program(&mut self, bytes: &[u8]) -> u32 {
        let template = self
            .templates
            .iter()
            .find(|template| template.matches(bytes));
        if let Some(template) = template
            && let Some(&program) = self.codes.get(&template.hash)
        {
            return program;
        }
        let program = u32::try_from(self.analyses.len()).unwrap_or(u32::MAX);
        let analysis = Analysis::new(bytes);
        let relevant = analysis.relevant_branches();
        self.sides.push(Sides {
            taken: FixedBitSet::with_capacity(relevant.len() * 2),
            relevant,
        });
        self.analyses.push(analysis);
        if let Some(template) = template {
            self.codes.insert(template.hash, program);
        }
        program
    }

    /// The program of the code `address` holds in `world`, registered as [`Coverage::walk`]
    /// registers the code a frame enters: a contract created and never called has one too.
    fn program_at(&mut self, world: &World, address: Address) -> u32 {
        let Some(account) = world.accounts.get(&address) else {
            return NO_PROGRAM;
        };
        let code = &account.code;
        if let Some(&program) = self.codes.get(&code.hash()) {
            return program;
        }
        let program = self.program(code.bytes());
        self.codes.insert(code.hash(), program);
        program
    }

    fn staged(&self) -> (usize, usize, usize) {
        (
            self.new_paths.len(),
            self.new_slots.len(),
            self.new_values.len(),
        )
    }

    /// Counts what the calls [`Coverage::adds`] looked at since the last keep or forget
    /// found as covered.
    pub fn keep(&mut self) {
        for &(program, function, _, id) in &self.new_paths {
            let (Some(analysis), Some(sides)) = (
                self.analyses.get(program as usize),
                self.sides.get_mut(program as usize),
            ) else {
                continue;
            };
            let Some(path) = analysis
                .functions()
                .get(function as usize)
                .and_then(|entry| entry.pruned.decode(id))
            else {
                continue;
            };
            for (pc, side) in analysis.relevant_sides(function, &path) {
                sides.taken.insert(pc as usize * 2 + side as usize);
            }
        }
        self.paths.extend(self.new_paths.drain(..));
        self.slots.extend(self.new_slots.drain(..));
        self.values.extend(self.new_values.drain(..));
        self.before_last = (0, 0, 0);
    }

    /// Drops what those calls found, as calls whose states aren't kept.
    pub fn forget(&mut self) {
        self.new_paths.clear();
        self.new_slots.clear();
        self.new_values.clear();
        self.before_last = (0, 0, 0);
    }

    /// Drops what the last call found, as a call whose state isn't kept while those before
    /// it may be. Once only, before the next call.
    pub fn retract(&mut self) {
        self.conditions.undo();
        let (paths, slots, values) = self.before_last;
        self.new_paths.truncate(paths);
        self.new_slots.truncate(slots);
        self.new_values.truncate(values);
    }

    /// How many paths, slots and values the last call [`Coverage::adds`] looked at found
    /// that no kept call had, nor a call before it since the last keep or forget.
    pub fn last_counts(&self) -> [usize; 3] {
        let (paths, slots, values) = self.before_last;
        [
            self.new_paths.len().saturating_sub(paths),
            self.new_slots.len().saturating_sub(slots),
            self.new_values.len().saturating_sub(values),
        ]
    }

    /// The `feature` hashes of what the last call [`Coverage::adds`] looked at found that
    /// no kept call had.
    pub fn last_found(&self) -> impl Iterator<Item = u64> + '_ {
        let (paths, slots, values) = self.before_last;
        let paths = self
            .new_paths
            .get(paths..)
            .unwrap_or_default()
            .iter()
            .map(feature);
        let slots = self
            .new_slots
            .get(slots..)
            .unwrap_or_default()
            .iter()
            .map(feature);
        let values = self
            .new_values
            .get(values..)
            .unwrap_or_default()
            .iter()
            .map(feature);
        paths.chain(slots).chain(values)
    }

    /// How many calls reached the feature `hash`, none if it is unknown.
    pub fn hits(&self, hash: u64) -> u32 {
        self.hits.get(&hash).copied().unwrap_or(0)
    }

    /// Notes the comparisons `trace` recorded, on `world` as the call left it: the outcomes
    /// each had, and if `scored` (the call's state may be kept) whether one came strictly
    /// closer than any kept call to an outcome no call had at its site, or had it
    /// ([`Conditions::see`]). What a call [`Coverage::adds`] looked at lowered, and the
    /// checks run after it, [`Coverage::retract`] puts back.
    pub fn comparisons(&mut self, world: &World, trace: &Trace, scored: bool) -> bool {
        let mut closer = false;
        // A call's comparisons run in a few accounts, back and forth between them.
        let mut programs = [(Address::ZERO, NO_PROGRAM); 8];
        let mut met = 0;
        for condition in &trace.conditions {
            let known = programs.get(..met).and_then(|seen| {
                seen.iter()
                    .find(|&&(address, _)| address == condition.address)
            });
            let program = if let Some(&(_, program)) = known {
                program
            } else {
                let program = self.program_at(world, condition.address);
                if let Some(slot) = programs.get_mut(met) {
                    *slot = (condition.address, program);
                    met += 1;
                }
                program
            };
            if program != NO_PROGRAM {
                closer |= self.conditions.see(program, condition, scored);
            }
        }
        closer
    }

    /// The comparison sites calls ran and how close kept calls came at each.
    pub fn conditions(&self) -> &Conditions {
        &self.conditions
    }

    /// How many paths kept calls ran.
    pub fn paths(&self) -> usize {
        self.paths.len()
    }

    /// How many slots kept calls changed.
    pub fn slots(&self) -> usize {
        self.slots.len()
    }

    /// How many variables in value buckets kept calls reached.
    pub fn values(&self) -> usize {
        self.values.len()
    }

    /// How many programs were analysed: one per [`Template`] met, one per other code.
    pub fn programs(&self) -> usize {
        self.analyses.len()
    }

    /// Records from now on the blocks each call [`Coverage::adds`] or [`Coverage::ran`] is
    /// given ran, for line coverage. Each call's frames are walked for them, so a call that
    /// fails costs a walk too.
    pub fn record_lines(&mut self) {
        self.lines.get_or_insert_with(Lines::default);
    }

    /// Records the blocks and paths the call `trace` recorded ran, on `world` as it left it,
    /// for a call that failed and so isn't given to [`Coverage::adds`]; nothing unless
    /// [`Coverage::record_lines`] or [`Coverage::record_reach`] asked for them.
    pub fn ran(&mut self, world: &World, trace: &Trace) {
        if self.lines.is_none() && self.reach.is_none() {
            return;
        }
        let walks = self.walk(world, trace);
        if self.lines.is_some() {
            self.mark(&walks, false);
        }
        let keys = Self::path_keys(&walks);
        if let Some(reach) = &mut self.reach {
            reach.last = keys;
        }
    }

    /// The pieces the call `trace` recorded ran, on `world` as it left it, as the hashes
    /// [`Coverage::hits`] counts, sorted: two calls give the same only if they ran
    /// the same pieces. Covers nothing.
    pub fn path_features(&mut self, world: &World, trace: &Trace) -> Vec<u64> {
        let walks = self.walk(world, trace);
        let mut features: Vec<u64> = Self::path_keys(&walks).iter().map(feature).collect();
        features.sort_unstable();
        features
    }

    /// The paths a call ran, as `(code, function, id)` in [`Frontier`]'s numbering: each
    /// piece a frame's walk finished, once, sorted.
    pub fn paths_run(&mut self, world: &World, trace: &Trace) -> Vec<(u32, u32, u64)> {
        let walks = self.walk(world, trace);
        let mut paths: Vec<(u32, u32, u64)> = Self::path_keys(&walks)
            .into_iter()
            .map(|(code, function, _, id)| (code, function, id))
            .collect();
        paths.dedup();
        paths
    }

    /// The paths `walks` finished, each once however often a loop ran it, sorted.
    fn path_keys(walked: &Walked) -> Vec<PathKey> {
        let mut keys = Vec::new();
        for (code, walk) in walked.frames() {
            if code == NO_PROGRAM {
                continue;
            }
            // A piece the walk didn't finish has no id.
            let finished = match walk.end {
                WalkEnd::Complete => walk.pruned.len(),
                WalkEnd::Aborted | WalkEnd::Lost(_) => walk.pruned.len().saturating_sub(1),
                WalkEnd::Unknown => 0,
            };
            let function = walk.function.unwrap_or(NO_FUNCTION);
            keys.extend(
                walk.pruned
                    .iter()
                    .take(finished)
                    .map(|piece| (code, function, piece.start, piece.id)),
            );
        }
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    /// What calls ran, by program, if [`Coverage::record_lines`] asked for it.
    pub fn lines(&self) -> Option<Ran<'_>> {
        let lines = self.lines.as_ref()?;
        Some(Ran {
            programs: self
                .analyses
                .iter()
                .enumerate()
                .map(|(at, analysis)| {
                    let empty = || FixedBitSet::with_capacity(analysis.blocks().len());
                    let bits = |of: &[FixedBitSet]| of.get(at).cloned().unwrap_or_else(empty);
                    (analysis, bits(&lines.succeeded), bits(&lines.failed))
                })
                .collect(),
            frames: lines.frames,
            lost: lines.lost,
        })
    }

    /// The walks of the frames `trace` recorded, each with its frame's program, each code
    /// met analysed first.
    fn walk(&mut self, world: &World, trace: &Trace) -> Walked {
        let programs: Vec<u32> = trace
            .entered
            .iter()
            .map(|&address| self.program_at(world, address))
            .collect();
        let detail = match self.lines {
            Some(_) => Detail::Lines,
            None => Detail::Pruned,
        };
        // The walk asks for the frames' analyses in the order they entered.
        let mut entered = programs.iter();
        let walks = track::walk(
            &trace.trace,
            &trace.writes,
            |_| {
                entered
                    .next()
                    .and_then(|&program| self.analyses.get(program as usize))
            },
            detail,
        );
        Walked { programs, walks }
    }

    /// Adds the blocks `walks` ran to the lines of calls that `succeeded` or failed.
    fn mark(&mut self, walked: &Walked, succeeded: bool) {
        let Some(lines) = &mut self.lines else {
            return;
        };
        for (code, walk) in walked.frames() {
            if code == NO_PROGRAM {
                continue;
            }
            lines.frames += 1;
            if matches!(walk.end, WalkEnd::Lost(_)) {
                lines.lost += 1;
            }
            let of = if succeeded {
                &mut lines.succeeded
            } else {
                &mut lines.failed
            };
            let code = code as usize;
            if of.len() <= code {
                of.resize_with(code + 1, FixedBitSet::new);
            }
            let Some(bits) = of.get_mut(code) else {
                continue;
            };
            for &block in &walk.blocks {
                bits.grow(block as usize + 1);
                bits.insert(block as usize);
            }
        }
    }

    /// Records from now on the paths each call [`Coverage::adds`] or [`Coverage::ran`] is
    /// given ran, for [`Coverage::reached_from`] to put under the state it ran from. Each
    /// call's frames are walked for them, so a call that fails costs a walk too.
    pub fn record_reach(&mut self) {
        self.reach.get_or_insert_with(Reach::default);
    }

    /// Puts the paths the last call given to [`Coverage::adds`] or [`Coverage::ran`] ran
    /// under `state`, the state it ran from, with `call`, the caller's name for the call, for
    /// the paths no call from `state` ran before, while `state` is among the
    /// 64 lowest states whose calls ran them: a higher state's call then makes
    /// way. Nothing unless [`Coverage::record_reach`] asked. Whether it named any.
    pub fn reached_from(&mut self, state: u32, call: u32) -> bool {
        let Some(reach) = &mut self.reach else {
            return false;
        };
        let mut named = false;
        for key in reach.last.drain(..) {
            let runs = reach.by_path.entry(key).or_default();
            if let Err(at) = runs.binary_search_by_key(&state, |&(state, _)| state)
                && at < MAX_REACHING
            {
                runs.insert(at, (state, call));
                runs.truncate(MAX_REACHING);
                named = true;
            }
        }
        named
    }

    /// The calls [`Coverage::reached_from`] named that still stand for a path: a call made
    /// way for, or whose paths were all dropped, is in none.
    pub fn reaching_calls(&self) -> impl Iterator<Item = u32> + '_ {
        self.reach
            .iter()
            .flat_map(|reach| reach.by_path.values().flatten().map(|&(_, call)| call))
    }

    /// Keeps only the paths whose state and call, as [`Coverage::reached_from`] was given them,
    /// `keep` accepts: a caller whose states go drops theirs.
    pub fn retain_reach(&mut self, keep: impl Fn(u32, u32) -> bool) {
        if let Some(reach) = &mut self.reach {
            reach.by_path.retain(|_, runs| {
                runs.retain(|&(state, call)| keep(state, call));
                !runs.is_empty()
            });
        }
    }

    /// The paths the last call given to [`Coverage::adds`] or [`Coverage::ran`] ran, by code,
    /// function and id, the dispatcher's alone left out, until [`Coverage::reached_from`]
    /// takes them. Nothing unless [`Coverage::record_reach`] asked.
    pub fn last_paths(&self) -> impl Iterator<Item = PathId> + '_ {
        self.reach
            .iter()
            .flat_map(|reach| &reach.last)
            .filter(|&&(_, function, ..)| function != NO_FUNCTION)
            .map(|&(code, function, _, id)| (code, function, id))
    }

    /// Each path [`Coverage::reached_from`] put under states, by code, function and id, with
    /// those states and the names of their calls, the lowest state first; the dispatcher's
    /// alone left out. A path of several pieces comes once for each.
    pub fn reaching(&self) -> impl Iterator<Item = (PathId, &[(u32, u32)])> + '_ {
        self.reach
            .iter()
            .flat_map(|reach| &reach.by_path)
            .filter(|&(&(_, function, ..), _)| function != NO_FUNCTION)
            .map(|(&(code, function, _, id), runs)| ((code, function, id), runs.as_slice()))
    }

    /// Whether some call ran the side of the `JUMPI` at `pc` in code `code` (an index into the
    /// analyses) that `jumped` names: the block it goes to. `None` unless
    /// [`Coverage::record_lines`] asked for blocks, or if `pc` isn't a `JUMPI` ending a block or
    /// the side is a computed jump.
    pub fn side_ran(&self, code: u32, pc: u32, jumped: bool) -> Option<bool> {
        let lines = self.lines.as_ref()?;
        let analysis = self.analyses.get(usize::try_from(code).ok()?)?;
        let pc = usize::try_from(pc).ok()?;
        let instrs = analysis.program().instrs();
        let at = instrs
            .binary_search_by_key(&pc, |instr| instr.pc.get())
            .ok()?;
        if instrs.get(at)?.op != Opcode::JumpI {
            return None;
        }
        let blocks = analysis.blocks();
        let Some(End::Branch { taken, fall }) = blocks.end(blocks.block_of(at)?) else {
            return None;
        };
        let to = match (jumped, taken) {
            (true, Target::Block(to)) => to,
            (true, Target::Invalid | Target::Dynamic) => return None,
            (false, Target::Block(_) | Target::Invalid | Target::Dynamic) => fall?,
        };
        let ran = |of: &[FixedBitSet]| {
            of.get(usize::try_from(code).unwrap_or(usize::MAX))
                .is_some_and(|bits| bits.contains(usize::try_from(to).unwrap_or(usize::MAX)))
        };
        Some(ran(&lines.succeeded) || ran(&lines.failed))
    }

    /// The bytes of the code at index `code` among the analyses, as [`Frontier::code`] has it:
    /// the first of its program's deployments a walk met.
    pub fn code(&self, code: u32) -> Option<&[u8]> {
        Some(self.analyses.get(code as usize)?.program().code())
    }

    /// The instructions pruned id `id` of function `function` of code `code` runs, as
    /// [`Frontier`] numbers them ([`Analysis::instrs`]).
    pub fn instrs(&self, code: u32, function: u32, id: u64) -> Option<Vec<Range<usize>>> {
        let analysis = self.analyses.get(code as usize)?;
        let path = analysis
            .functions()
            .get(function as usize)?
            .pruned
            .decode(id)?;
        analysis.instrs(function, &path)
    }

    /// Where pruned id `id` of function `function` of code `code` ends, as [`Frontier`]
    /// numbers them.
    pub fn end(&self, code: u32, function: u32, id: u64) -> Option<PathEnd> {
        let analysis = self.analyses.get(code as usize)?;
        let path = analysis
            .functions()
            .get(function as usize)?
            .pruned
            .decode(id)?;
        analysis.end(function, &path)
    }

    /// What names the program at index `code` whichever of its deployments a walk met first:
    /// its template's hash, or its code's hash if no template matches it. Another
    /// [`Coverage`] gives its program the same.
    pub fn program_hash(&self, code: u32) -> Option<B256> {
        let bytes = self.code(code)?;
        let template = self
            .templates
            .iter()
            .find(|template| template.matches(bytes));
        Some(template.map_or_else(|| keccak256(bytes), |template| template.hash))
    }

    /// The index of the code hashed `hash` among the analyses, as [`Frontier::code`] has it,
    /// once a walk has met it.
    pub fn code_index(&self, hash: B256) -> Option<u32> {
        self.codes.get(&hash).copied()
    }

    /// What a call from `world` would add, for a search that asks before solving: each of
    /// its accounts with code by program, registered as a walk registers them, and what the
    /// kept calls covered.
    pub fn novelty(&mut self, world: &World) -> Novelty {
        let programs = world
            .accounts
            .iter()
            .filter(|(_, account)| !account.code.bytes().is_empty())
            .map(|(&address, _)| (address, self.program_at(world, address)))
            .collect();
        Novelty {
            programs,
            sides: self.sides.clone(),
            slots: self.slots.clone(),
        }
    }

    /// The frontier of what calls ran ([`Coverage::record_reach`]): for each function a call
    /// entered, its pruned ids no call ran, and for each the closest any state's call came;
    /// with `from`, only the calls from that state count. Gaps are listed for functions of at
    /// most `MAX_LISTED` ids.
    pub fn frontier(&self, from: Option<u32>) -> Vec<Frontier> {
        let Some(reach) = &self.reach else {
            return Vec::new();
        };
        let mut out: Vec<Frontier> = Vec::new();
        // By code and function, its index in `out`; and the ids each already has.
        let mut at_of: FxHashMap<(u32, u32), usize> = FxHashMap::default();
        let mut listed_ids: FxHashSet<(usize, u64)> = FxHashSet::default();
        // By state, then path: functions come in the order the lowest states reached them, and
        // each path's run is its lowest state's, as the directed calls line gaps up by.
        let mut runs: Vec<(u32, PathKey, u32)> = reach
            .by_path
            .iter()
            .flat_map(|(&key, runs)| runs.iter().map(move |&(state, call)| (state, key, call)))
            .filter(|&(state, _, _)| from.is_none_or(|from| from == state))
            .collect();
        runs.sort_unstable();
        for (state, (code, function, _, id), call) in runs {
            if function == NO_FUNCTION {
                continue;
            }
            let Some(analysis) = self.analyses.get(code as usize) else {
                continue;
            };
            let Some(entry) = analysis.functions().get(function as usize) else {
                continue;
            };
            let at = *at_of.entry((code, function)).or_insert_with(|| {
                let total = entry.pruned.total();
                out.push(Frontier {
                    code,
                    function,
                    entry: entry.entry.kind,
                    enumerated: entry.full.total(),
                    total,
                    non_reverting: entry.pruned.count_ending(|end| !reverts(end)),
                    reached_non_reverting: 0,
                    listed: total <= MAX_LISTED,
                    reached: Vec::new(),
                    gaps: Vec::new(),
                });
                out.len() - 1
            });
            if listed_ids.insert((at, id))
                && let Some(frontier) = out.get_mut(at)
            {
                frontier.reached.push(Run { state, id, call });
            }
        }
        for frontier in &mut out {
            frontier.reached.sort_unstable_by_key(|run| run.id);
            let Some(analysis) = self.analyses.get(frontier.code as usize) else {
                continue;
            };
            let Some(entry) = analysis.functions().get(frontier.function as usize) else {
                continue;
            };
            // Each path decoded once, not once per pair.
            let reached: Vec<(Run, NumberedPath)> = frontier
                .reached
                .iter()
                .filter_map(|&run| Some((run, entry.pruned.decode(run.id)?)))
                .collect();
            frontier.reached_non_reverting = reached
                .iter()
                .filter(|(_, path)| {
                    analysis
                        .end(frontier.function, path)
                        .is_some_and(|end| !reverts(end))
                })
                .count() as u64;
            if !frontier.listed {
                continue;
            }
            for target in 0..frontier.total {
                if frontier
                    .reached
                    .binary_search_by_key(&target, |run| run.id)
                    .is_ok()
                {
                    continue;
                }
                let Some(path) = entry.pruned.decode(target) else {
                    continue;
                };
                let closest = reached
                    .iter()
                    .filter_map(|(run, reached)| {
                        let flip = analysis.flip(frontier.function, &path, reached)?;
                        Some((*run, flip))
                    })
                    .max_by_key(|&(run, flip)| (flip.prefix, std::cmp::Reverse(run.id)));
                frontier.gaps.push(Gap {
                    target,
                    end: analysis.end(frontier.function, &path),
                    closest,
                });
            }
        }
        out
    }
}

/// Whether a path ending at `end` reverts: it ends at a guard.
fn reverts(end: PathEnd) -> bool {
    end == PathEnd::Leaf(Leaf::Guard)
}

/// What each state's calls ran ([`Coverage::record_reach`]).
#[derive(Default)]
struct Reach {
    /// The paths the last call given to [`Coverage::adds`] or [`Coverage::ran`] ran.
    last: Vec<PathKey>,
    /// The paths calls ran, failed calls included, each with the states whose calls ran it
    /// and the first call from each, by state, at most [`MAX_REACHING`].
    by_path: BTreeMap<PathKey, Vec<(u32, u32)>>,
}

/// One function's frontier ([`Coverage::frontier`]): its code, by index into the analyses,
/// and its index among the code's functions.
#[derive(Debug)]
pub struct Frontier {
    pub code: u32,
    pub function: u32,
    pub entry: EntryKind,
    /// How many ids it has over every branch ([`track::Function::full`]).
    pub enumerated: u64,
    /// How many pruned ids it has.
    pub total: u64,
    /// How many pruned ids end other than at a guard (`REVERT`, `INVALID`): at an exit, a
    /// back edge, a cut, or an unresolved or collapsed edge. Counted over the numbering's
    /// graph, so exact whether or not the function is `listed`.
    pub non_reverting: u64,
    /// How many of `reached` end other than at a guard.
    pub reached_non_reverting: u64,
    /// Whether it has at most `MAX_LISTED` pruned ids, so that `gaps` holds every id no call
    /// ran.
    pub listed: bool,
    /// Each id calls ran, by id, with the first state whose call ran it.
    pub reached: Vec<Run>,
    /// Each id no call ran, if `listed`.
    pub gaps: Vec<Gap>,
}

/// An id no call ran ([`Frontier::gaps`]): how it ends, and the closest a call came, with
/// where the id that call ran leaves this one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gap {
    pub target: u64,
    pub end: Option<PathEnd>,
    pub closest: Option<(Run, Flip)>,
}

/// A call that ran pruned id `id`: the state it ran from, by index, and the name
/// [`Coverage::reached_from`] was given for it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    pub state: u32,
    pub id: u64,
    pub call: u32,
}

/// The blocks calls ran, by program, as indexes into [`Coverage::analyses`].
#[derive(Default)]
struct Lines {
    /// Blocks some call that succeeded ran, and blocks some call that failed ran.
    succeeded: Vec<FixedBitSet>,
    failed: Vec<FixedBitSet>,
    /// The frames walked, and those whose walk stopped before the frame did: blocks they
    /// ran after that point aren't counted.
    frames: u64,
    lost: u64,
}

/// What a campaign's calls ran ([`Coverage::lines`]).
pub struct Ran<'a> {
    /// Each program, with the blocks calls that succeeded ran and those calls that failed
    /// ran.
    pub programs: Vec<(&'a Analysis, FixedBitSet, FixedBitSet)>,
    pub frames: u64,
    pub lost: u64,
}

/// A feature's hash: a path, a slot or a value bucket, told apart by their types' layouts.
pub(crate) fn feature(key: &impl Hash) -> u64 {
    BuildHasherDefault::<FxHasher>::default().hash_one(key)
}
