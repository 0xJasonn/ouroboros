//! What a runner compares to tell whether a state between transactions is one it has kept
//! already: the state with the constraints that don't concern it sliced away, and its
//! variables renamed in the order they first appear.
//!
//! A constraint concerns the state when it shares a variable, directly or through other
//! constraints, with anything the state holds. The rest only decide whether the state is
//! reachable, and once a model of every constraint is known they can go: their variables
//! appear nowhere later transactions can read, and they are satisfiable, so the state's
//! set of concrete states is the same with or without them. Without such a model, every
//! constraint stays, since an unsatisfiable leftover would make an unreachable state look
//! like a reachable one.
//!
//! Renaming maps every variable, of the state and of the constraints kept, one to one onto
//! canonical variables, so two identities are equal only when one state is the other with
//! its variables renamed: the same set of concrete states. The order follows a walk of
//! the state and then the constraints, which the constructors' operand order steers for
//! commutative nodes; a few rounds of renaming the renamed state settle most of that, and
//! what they don't is a merge missed, never a wrong one.

use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};

use alloy_primitives::{Address, U256};
use ouroboros_branch::{Budget, Feasibility};
use rustc_hash::{FxHashMap, FxHasher};

use ouroboros_expr::{
    BinOp, ExprId, ExprPool, Model, Node, Positions, Sort, SortError, VarId, Width,
};

use super::{Block, State};
use crate::alias::PathFacts;
use crate::memory::Byte;
use crate::storage::Storage;
use crate::word::{self, Word, well_sorted};

/// How many times a state is renamed at most, each time in the order its last renaming
/// gives.
const ROUNDS: usize = 3;

/// What a run's delays add to the clock between transactions: their variables, the
/// constraints that bound them, and the time and block count [`State::with_free_clock`]
/// puts in place of theirs. The delays have no maximum, and each one's link between time
/// and blocks still holds of two delays added together, so every state the delays alone
/// moved, by one of them or several, can be at the same times and blocks.
#[derive(Clone, Debug, Default)]
pub struct Clock {
    delays: BTreeSet<VarId>,
    bounds: BTreeSet<ExprId>,
    moved: Option<(ExprId, ExprId)>,
}

impl Clock {
    /// Records a delay of `time` and `blocks`, two variables.
    pub fn delay(&mut self, pool: &mut ExprPool, time: VarId, blocks: VarId) {
        self.delays.extend([time, blocks]);
        if self.moved.is_none() {
            let word = Sort::BitVec(Width::WORD);
            self.moved = Some((
                pool.fresh_var("delayed_time", word),
                pool.fresh_var("delayed_blocks", word),
            ));
        }
    }

    /// Records `constraint`, one that bounds delays and says nothing else.
    pub fn bound(&mut self, constraint: ExprId) {
        self.bounds.insert(constraint);
    }
}

impl State {
    /// This state, for comparing by, with its block's time and number one fixed delay past
    /// where they started, when the delays [`Clock`] records are all that moved them and
    /// nothing else the state holds or assumes mentions them but their bounds: the state
    /// then holds the same concrete states at every time and block number delays reach
    /// from there, whichever delays and how many. Otherwise the state itself.
    ///
    /// # Panics
    ///
    /// Never: a word replaced by a word keeps every expression well sorted.
    #[must_use]
    pub fn with_free_clock(&self, pool: &mut ExprPool, clock: &Clock) -> Self {
        let Some((time, blocks)) = clock.moved else {
            return self.clone();
        };
        let (now, number) = (
            self.block.timestamp.expr(pool),
            self.block.number.expr(pool),
        );
        let moved = pool.vars_in_order(&[now, number]);
        if moved.is_empty() || moved.iter().any(|var| !clock.delays.contains(var)) {
            return self.clone();
        }
        let zero = Word::Concrete(U256::ZERO);
        let rest = Self {
            block: Block {
                timestamp: zero,
                number: zero,
                ..self.block
            },
            ..self.clone()
        };
        let mut roots = rest.parts();
        let assumed: Vec<ExprId> = self
            .constraints
            .iter()
            .copied()
            .filter(|constraint| !clock.bounds.contains(constraint))
            .collect();
        roots.extend(&assumed);
        if pool
            .vars_in_order(&roots)
            .iter()
            .any(|var| moved.contains(var))
        {
            return self.clone();
        }
        let none = pool.word(U256::ZERO);
        let unmoved: FxHashMap<VarId, ExprId> = moved.iter().map(|&var| (var, none)).collect();
        #[expect(
            clippy::expect_used,
            reason = "a word replaced by a word keeps every expression well sorted"
        )]
        let image = pool
            .substitute(&[now, number], &unmoved)
            .expect("substituting words keeps sorts");
        let start = |id: ExprId| image.get(&id).copied().unwrap_or(id);
        let (from_now, from_number) = (start(now), start(number));
        let at = |pool: &mut ExprPool, from: ExprId, by: ExprId| {
            let (from, by) = (Word::from_expr(pool, from), Word::from_expr(pool, by));
            crate::word::bin(pool, BinOp::Add, from, by)
        };
        Self {
            block: Block {
                timestamp: at(pool, from_now, time),
                number: at(pool, from_number, blocks),
                ..self.block
            },
            constraints: assumed,
            ..self.clone()
        }
    }

    /// What to compare this state by, as a state: equal for two states exactly when one is
    /// the other with its variables renamed, once the constraints that share no variable
    /// with anything the state holds are gone. Storage written back to how it started
    /// compares as never written. `reachable` says that the witness, or another model,
    /// satisfies every constraint with the real hash functions, so those constraints can
    /// be dropped; otherwise they stay.
    /// The result has no witness and nothing created, which comparing doesn't read. A
    /// state whose code has symbolic bytes, which renaming can't rewrite, keeps its
    /// variables and every constraint.
    pub fn identity(&self, pool: &mut ExprPool, reachable: bool) -> Result<Self, SortError> {
        let mut identity = Self {
            world: self.world.canonical(),
            snapshots: self.snapshots.canonical(),
            witness: None,
            created: Vec::new(),
            ..self.clone()
        };
        identity.constraints = if reachable {
            sliced(pool, &identity.parts(), &self.constraints)
        } else {
            sorted(&self.constraints)
        };
        for _ in 0..ROUNDS {
            let mut roots = identity.parts();
            roots.extend(&identity.constraints);
            let order = pool.vars_in_order(&roots);
            let mut renaming = FxHashMap::default();
            let mut changed = false;
            for (index, &var) in order.iter().enumerate() {
                let sort = pool.var_sort(var);
                let canonical = pool.var(&format!("\u{1}v{index}:{sort:?}"), sort)?;
                changed |= *pool.node(canonical) != Node::Var(var);
                renaming.insert(var, canonical);
            }
            if !changed {
                break;
            }
            let image = pool.substitute(&roots, &renaming)?;
            let mut rename = |id: ExprId| image.get(&id).copied().unwrap_or(id);
            identity = identity.map_parts(&mut rename);
            let constraints: Vec<ExprId> =
                identity.constraints.iter().map(|&c| rename(c)).collect();
            identity.constraints = sorted(&constraints);
        }
        Ok(identity)
    }

    /// This state with what its constraints decide replaced in what it holds: each variable
    /// they equate with a constant by that constant, and then each other term they equate
    /// with one, or each condition they assert or deny, by its value. The constraints stay
    /// as they are, so the concrete states are the same, and a variable the calls'
    /// history names keeps its value in a model. Two paths that fixed a variable alike
    /// then hold the same, and a call to a symbolic address the path resolved to one
    /// account, the usual source, leaves concrete storage keys and balances.
    pub fn pinned(self, pool: &mut ExprPool) -> Result<Self, SortError> {
        let marked: BTreeSet<Address> = self.arbitrary.keys().copied().collect();
        let marked = |address| marked.contains(&address);
        let pins = pool.constant_vars(&self.constraints)?;
        let mut state = if pins.is_empty() {
            self
        } else {
            self.with_pins(pool, &pins)?
        };
        let decided = decided_terms(pool, &state.constraints);
        if !decided.is_empty() {
            let image = pool.replace(&state.parts(), &decided)?;
            let mut decide = |id: ExprId| image.get(&id).copied().unwrap_or(id);
            let world = state.world.replayed(pool, &mut decide, &marked);
            state = Self {
                world,
                ..state.map_parts(&mut decide)
            };
        }
        Ok(state)
    }

    /// This state with each variable in `pins` replaced by its constant, and the terms over
    /// them refolded. The constraints stay as they are.
    pub(crate) fn with_pins(
        &self,
        pool: &mut ExprPool,
        pins: &FxHashMap<VarId, ExprId>,
    ) -> Result<Self, SortError> {
        let marked: BTreeSet<Address> = self.arbitrary.keys().copied().collect();
        let marked = |address| marked.contains(&address);
        let image = pool.substitute(&self.parts(), pins)?;
        let mut pin = |id: ExprId| image.get(&id).copied().unwrap_or(id);
        let world = self.world.replayed(pool, &mut pin, &marked);
        Ok(Self {
            world,
            ..self.clone().map_parts(&mut pin)
        })
    }

    /// Whether every concrete state this one holds is one `parent` holds too, by SmarTrim's
    /// NoModify rule (Song, Han and So, FSE 2026), for a state that transactions from
    /// `parent` left, whose constraints therefore imply the parent's: it holds the same of
    /// everything but storage and balances, and the branch checker
    /// proves within `budget` that no slot or balance either wrote can read differently
    /// under its constraints. Such a state adds nothing to a search that has the parent,
    /// which has as many transactions left or more. `false` when that isn't proved.
    pub fn unchanged_from(&self, pool: &mut ExprPool, parent: &Self, budget: Budget) -> bool {
        let same_rest = self.block == parent.block
            && self.snapshots == parent.snapshots
            && self.arbitrary == parent.arbitrary
            && self.marks == parent.marks
            && self.labels == parent.labels
            && self.delegations == parent.delegations
            && self.blob_hashes == parent.blob_hashes
            && self.pranks == parent.pranks
            && self.mocks == parent.mocks
            && self.block_hashes == parent.block_hashes
            && self.hooks == parent.hooks
            && self.records == parent.records
            && self.history_unknown == parent.history_unknown
            && self.world.code == parent.world.code
            && self.world.usable_nonces() == parent.world.usable_nonces()
            && self.world.pending_nonces == parent.world.pending_nonces
            && self.world.symbolic == parent.world.symbolic;
        if !same_rest {
            return false;
        }
        let zero = Storage::zero();
        let addresses: BTreeSet<Address> = self
            .world
            .storage
            .keys()
            .chain(parent.world.storage.keys())
            .copied()
            .collect();
        let mut pairs = vec![(&self.world.balances, &parent.world.balances)];
        pairs.extend(addresses.into_iter().map(|address| {
            (
                self.world.storage.get(&address).unwrap_or(&zero),
                parent.world.storage.get(&address).unwrap_or(&zero),
            )
        }));
        let mut facts = PathFacts::new(&self.constraints);
        let mut differs = pool.bool_const(false);
        for (mine, theirs) in pairs {
            if mine == theirs {
                continue;
            }
            if !mine.same_start(theirs) {
                return false;
            }
            let mut keys: Vec<Word> = Vec::new();
            for key in mine.written_keys().into_iter().chain(theirs.written_keys()) {
                if !keys.contains(&key) {
                    keys.push(key);
                }
            }
            for key in keys {
                let (Ok(now), Ok(before)) = (
                    mine.load(pool, key, &mut facts),
                    theirs.load(pool, key, &mut facts),
                ) else {
                    return false;
                };
                if now == before {
                    continue;
                }
                let (now, before) = (now.expr(pool), before.expr(pool));
                let same = well_sorted(pool.eq(now, before));
                let changed = well_sorted(pool.not(same));
                differs = well_sorted(pool.or(differs, changed));
            }
        }
        let fallback = Model::new();
        let witness = self.witness.as_ref().unwrap_or(&fallback);
        matches!(
            ouroboros_branch::check(pool, &self.constraints, witness, differs, budget),
            Feasibility::Infeasible
        )
    }

    /// [`State::identity`] with every constraint left out: equal for two states that hold
    /// the same world, block and snapshots up to renaming, whatever their conditions. Two
    /// such states from one call could be merged into one whose condition is the
    /// disjunction of theirs.
    pub fn shape(&self, pool: &mut ExprPool) -> Result<Self, SortError> {
        self.literal_shape().identity(pool, true)
    }

    /// [`State::shape`] without the renaming: equal for two states that hold the same
    /// expressions, so the disjunction of their conditions is exact with no variable
    /// mapped onto another.
    #[must_use]
    pub fn literal_shape(&self) -> Self {
        Self {
            world: self.world.canonical(),
            snapshots: self.snapshots.canonical(),
            witness: None,
            created: Vec::new(),
            constraints: Vec::new(),
            ..self.clone()
        }
    }

    /// A hash of what the state holds and its constraints, by content: the same from run
    /// to run whatever order its expressions were made in, and so whatever order the
    /// calls that made them ran in. Expressions hash by [`ExprPool::structure_hashes`] and
    /// constraints as a set, so states the same up to renaming hash the same, and some
    /// that differ do too: it orders states, and never tells them apart.
    pub fn content_hash(&self, pool: &ExprPool) -> u64 {
        let mut roots = self.parts();
        roots.extend(&self.constraints);
        let hashes = pool.structure_hashes(&roots);
        let word = |word: Word| match word {
            Word::Concrete(value) => {
                let mut hasher = FxHasher::default();
                value.hash(&mut hasher);
                hasher.finish()
            }
            Word::Symbolic(id) => hashes.get(&id).copied().unwrap_or(0),
        };
        let mut hasher = FxHasher::default();
        self.world.hash_content(&mut hasher, &word);
        for value in self.block.words() {
            word(value).hash(&mut hasher);
        }
        for prank in self.pranks.values() {
            word(prank.sender).hash(&mut hasher);
            prank.origin.map(word).hash(&mut hasher);
            (prank.setter, prank.depth, prank.persistent).hash(&mut hasher);
            (prank.delegate, prank.used).hash(&mut hasher);
        }
        let mut constraints: Vec<u64> = self
            .constraints
            .iter()
            .filter_map(|id| hashes.get(id).copied())
            .collect();
        constraints.sort_unstable();
        constraints.dedup();
        constraints.hash(&mut hasher);
        hasher.finish()
    }

    /// How many variables the state holds outside its constraints: 0 for a state the
    /// constraints left nothing open in, after [`State::pinned`].
    pub fn degree(&self, pool: &ExprPool) -> usize {
        pool.vars_in_order(&self.parts()).len()
    }

    /// Every expression the state holds outside its constraints, in a fixed order.
    fn parts(&self) -> Vec<ExprId> {
        let mut parts = Vec::new();
        let _ = self.map_parts(&mut |id| {
            parts.push(id);
            id
        });
        parts
    }

    /// This state with each expression it holds outside its constraints replaced by `f`'s
    /// image of it: the world, the block, the state snapshots, the arbitrary-storage
    /// values, a pending prank's accounts, the mocks, the set block hashes, the blob hashes and the records. A field added to [`State`] that holds
    /// expressions belongs here.
    fn map_parts(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        Self {
            world: self.world.map_exprs(f),
            block: self.block.map_exprs(f),
            snapshots: self.snapshots.map_exprs(f),
            arbitrary: self
                .arbitrary
                .iter()
                .map(|(&address, marked)| (address, marked.map_exprs(f)))
                .collect(),
            constraints: self.constraints.clone(),
            index: self.index.clone(),
            witness: self.witness.clone(),
            verified: self.verified,
            hint: self.hint.clone(),
            created: self.created.clone(),
            nested_panics: self.nested_panics.clone(),
            pool: self.pool,
            history_unknown: self.history_unknown,
            marks: self.marks,
            labels: self.labels.clone(),
            delegations: self.delegations.clone(),
            blob_hashes: self
                .blob_hashes
                .as_ref()
                .map(|blobs| blobs.iter().map(|hash| hash.map_expr(f)).collect()),
            pranks: self
                .pranks
                .iter()
                .map(|(&depth, prank)| (depth, prank.map_exprs(f)))
                .collect(),
            mocks: self.mocks.map_exprs(f),
            block_hashes: self
                .block_hashes
                .iter()
                .map(|(&number, hash)| (number, hash.map_expr(f)))
                .collect(),
            hooks: self.hooks.clone(),
            records: self.records.map_exprs(f),
        }
    }
}

/// What each constraint decides about a term that isn't a variable: a term it equates with a
/// constant is that constant, and a condition it asserts or denies is true or false. The
/// constraints stay as they are, so replacing these terms in what a state holds, and only
/// there, leaves the same concrete states.
fn decided_terms(pool: &mut ExprPool, constraints: &[ExprId]) -> FxHashMap<ExprId, ExprId> {
    let mut decided = FxHashMap::default();
    let (yes, no) = (pool.bool_const(true), pool.bool_const(false));
    for &constraint in constraints {
        match *pool.node(constraint) {
            Node::Eq(a, b) => {
                for (constant, term) in [(a, b), (b, a)] {
                    if pool.const_value(constant).is_some() && pool.const_value(term).is_none() {
                        decided.entry(term).or_insert(constant);
                    }
                }
                decided.entry(constraint).or_insert(yes);
            }
            Node::Not(inner) => {
                decided.entry(inner).or_insert(no);
            }
            Node::Bool(_)
            | Node::Const { .. }
            | Node::Var(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Ite(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(..)
            | Node::AddMod(..)
            | Node::MulMod(..)
            | Node::MulHigh(..)
            | Node::MulDiv(..)
            | Node::Concat(..)
            | Node::Extract { .. }
            | Node::ZeroExtend { .. }
            | Node::ConstArray { .. }
            | Node::Select { .. }
            | Node::Store { .. }
            | Node::Apply { .. } => {
                decided.entry(constraint).or_insert(yes);
            }
        }
    }
    decided
}

/// `bytes` with what `constraints` decide replaced in them, as [`State::pinned`] does.
pub(super) fn decided_bytes(
    pool: &mut ExprPool,
    constraints: &[ExprId],
    bytes: &[Byte],
) -> Result<Vec<Byte>, SortError> {
    let roots: Vec<ExprId> = bytes
        .iter()
        .filter_map(|byte| match *byte {
            Byte::Symbolic(id) => Some(id),
            Byte::Concrete(_) => None,
        })
        .collect();
    let pins = pool.constant_vars(constraints)?;
    let pinned = pool.substitute(&roots, &pins)?;
    let decided = decided_terms(pool, constraints);
    let images: Vec<ExprId> = roots
        .iter()
        .map(|root| pinned.get(root).copied().unwrap_or(*root))
        .collect();
    let settled = pool.replace(&images, &decided)?;
    let image = |id: ExprId| {
        let id = pinned.get(&id).copied().unwrap_or(id);
        settled.get(&id).copied().unwrap_or(id)
    };
    Ok(bytes
        .iter()
        .map(|byte| match *byte {
            Byte::Symbolic(id) => word::byte_of(pool, image(id)),
            Byte::Concrete(_) => *byte,
        })
        .collect())
}

/// `constraints` sorted, each once.
fn sorted(constraints: &[ExprId]) -> Vec<ExprId> {
    let mut sorted = constraints.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    sorted
}

/// The constraints that share a variable with `parts`, directly or through other
/// constraints, sorted. A constraint without variables is a constant, true on a reachable
/// path, and goes.
fn sliced(pool: &ExprPool, parts: &[ExprId], constraints: &[ExprId]) -> Vec<ExprId> {
    // One walk over every node, each joined with its children that hold a variable: two
    // constraints end in one class exactly when they share a variable, directly or through
    // other constraints, as with a union of each constraint's variables, and without a
    // walk per constraint over the subterms they share.
    let mut roots = constraints.to_vec();
    roots.extend_from_slice(parts);
    let nodes = pool.reachable_all(&roots);
    let positions = Positions::new(pool, &nodes);
    let mut classes = Classes::new(nodes.len());
    for (i, &id) in nodes.iter().enumerate() {
        let node = pool.node(id);
        if let Node::Var(_) = node {
            classes.mark(i);
        }
        pool.for_each_child(id, |child| {
            if let Some(child) = positions.get(child)
                && classes.marked(child)
            {
                classes.mark(i);
                classes.union(child, i);
            }
        });
    }
    let mut class = |id: ExprId| {
        let i = positions.get(id)?;
        classes.marked(i).then(|| classes.find(i))
    };
    let live: BTreeSet<usize> = parts.iter().filter_map(|&part| class(part)).collect();
    let kept: Vec<ExprId> = constraints
        .iter()
        .copied()
        .filter(|&constraint| class(constraint).is_some_and(|c| live.contains(&c)))
        .collect();
    sorted(&kept)
}

/// Union-find over node positions, with a mark on each node that holds a variable.
struct Classes {
    parent: Vec<usize>,
    marked: Vec<u64>,
}

impl Classes {
    fn new(len: usize) -> Self {
        Self {
            parent: (0..len).collect(),
            marked: vec![0; len.div_ceil(64)],
        }
    }

    fn mark(&mut self, i: usize) {
        if let Some(word) = self.marked.get_mut(i / 64) {
            *word |= 1 << (i % 64);
        }
    }

    fn marked(&self, i: usize) -> bool {
        self.marked
            .get(i / 64)
            .is_some_and(|word| word & (1 << (i % 64)) != 0)
    }

    fn find(&mut self, i: usize) -> usize {
        let mut root = i;
        while let Some(&parent) = self.parent.get(root) {
            if parent == root {
                break;
            }
            root = parent;
        }
        let mut at = i;
        while at != root {
            let Some(parent) = self.parent.get_mut(at) else {
                break;
            };
            at = std::mem::replace(parent, root);
        }
        root
    }

    fn union(&mut self, a: usize, b: usize) {
        let (a, b) = (self.find(a), self.find(b));
        if let Some(parent) = self.parent.get_mut(a.max(b)) {
            *parent = a.min(b);
        }
    }
}
