use alloy_primitives::U256;
use hashbrown::HashTable;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::hash::BuildHasher;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::crypto::{self, Signed};
use crate::{Args, BinOp, ConstId, ExprId, FunId, Node, Sort, VarId, Width, evm, precompile};

/// A constructor was given operands of the wrong sort. This is an engine bug, never a
/// property of the analysed bytecode.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SortError {
    #[error("expected {expected}, found {found}")]
    Expected { expected: &'static str, found: Sort },
    #[error("operand sorts differ: {left} vs {right}")]
    Mismatch { left: Sort, right: Sort },
    #[error("bitvector width {bits} is outside 1..=256")]
    Width { bits: u32 },
    #[error("constant {value} does not fit in {width} bits")]
    ConstTooWide { value: U256, width: Width },
    #[error("extract [{hi}:{lo}] is out of range for width {width}")]
    Extract { hi: u16, lo: u16, width: Width },
    #[error("variable {name} already declared as {existing}, requested {requested}")]
    VarRedeclared {
        name: String,
        existing: Sort,
        requested: Sort,
    },
    #[error(
        "function {name} already declared as {}, requested {}",
        signature(.existing_domain, *.existing_range),
        signature(.requested_domain, *.requested_range)
    )]
    FunRedeclared {
        name: String,
        existing_domain: Vec<Sort>,
        existing_range: Sort,
        requested_domain: Vec<Sort>,
        requested_range: Sort,
    },
    #[error("function {name} takes {expected} arguments, got {found}")]
    Arity {
        name: String,
        expected: usize,
        found: usize,
    },
}

fn signature(domain: &[Sort], range: Sort) -> String {
    let mut out = String::from("(");
    for (i, sort) in domain.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&sort.to_string());
    }
    out.push_str(") -> ");
    out.push_str(&range.to_string());
    out
}

#[derive(Debug, Clone)]
struct VarDecl {
    name: String,
    sort: Sort,
}

#[derive(Debug, Clone)]
pub struct FunDecl {
    pub name: String,
    pub domain: Vec<Sort>,
    pub range: Sort,
    /// What the function computes, if it is a real function rather than an unknown one.
    pub interpretation: Option<Interpretation>,
}

/// A function with a definition. Solvers see it as uninterpreted, constrained by axioms;
/// evaluating an application a model leaves unassigned computes the real function, so
/// witnesses agree with what the EVM computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Interpretation {
    /// Keccak-256 of the arguments' bytes, most significant first, in order.
    Keccak,
    /// `vm.addr(key)`: the address of a private key.
    VmAddr,
    /// `vm.sign(key, digest)`'s `v`, `r` or `s`.
    SignV,
    SignR,
    SignS,
    /// `ecrecover(digest, v, r, s)`: the signer, or zero for an invalid signature.
    EcRecover,
    /// `part` of what the precompile at the small address `address` gives for the
    /// arguments' bytes, as [`Interpretation::Keccak`] reads them.
    Precompile {
        address: u16,
        part: precompile::Part,
    },
}

/// Whose signatures a run has seen, any of which it may use again, and whether a query
/// assumed that nobody else signed.
#[derive(Clone, Debug, Default)]
pub struct Signers {
    known: FxHashSet<U256>,
    /// Whether a symbolic key signed, whose address may be any.
    any: bool,
    assumed: bool,
}

impl Signers {
    /// Whether the run has a signature that may recover to `address`: one a known key
    /// made, whatever it signed, or a concrete one it recovered the address from.
    pub fn may_be(&self, address: U256) -> bool {
        self.any || self.known.contains(&address)
    }

    /// Records that a query took the signature of an address nobody signed for as a
    /// forgery.
    pub fn assume(&mut self) {
        self.assumed = true;
    }

    /// Whether [`Signers::assume`] was called.
    pub fn assumed(&self) -> bool {
        self.assumed
    }
}

/// Result of a local simplification rule.
#[derive(Clone, Copy)]
enum Folded {
    Expr(ExprId),
    Const(U256),
}

/// What [`ExprPool::known_bits`] found: the bits in `mask` are known, with the values in
/// `value`, which is zero outside `mask`.
#[derive(Clone, Copy)]
struct Known {
    mask: U256,
    value: U256,
}

impl Known {
    const NOTHING: Self = Self {
        mask: U256::ZERO,
        value: U256::ZERO,
    };

    fn ones(self) -> U256 {
        self.mask & self.value
    }

    fn zeros(self) -> U256 {
        self.mask & !self.value
    }
}

/// Hash-consed arena of expressions: structurally equal expressions get one [`ExprId`].
///
/// Constructors check sorts, fold constants with EVM semantics and apply cheap
/// identities, so concrete operands never produce symbolic nodes.
///
/// ```
/// use alloy_primitives::U256;
/// use ouroboros_expr::{BinOp, ExprPool, Sort, Width};
///
/// let mut pool = ExprPool::new();
/// let x = pool.var("x", Sort::BitVec(Width::WORD))?;
/// let two = pool.word(U256::from(2));
/// // Building the same expression twice gives the same ID.
/// assert_eq!(pool.bin(BinOp::Mul, x, two)?, pool.bin(BinOp::Mul, x, two)?);
/// // EVM arithmetic wraps: MAX + 2 folds to 1, with no node for the addition.
/// let max = pool.word(U256::MAX);
/// let sum = pool.bin(BinOp::Add, max, two)?;
/// assert_eq!(pool.const_value(sum), Some(U256::from(1)));
/// // Division by zero is 0, not an error.
/// let zero = pool.word(U256::ZERO);
/// let quotient = pool.bin(BinOp::Div, two, zero)?;
/// assert_eq!(pool.const_value(quotient), Some(U256::ZERO));
/// # Ok::<(), ouroboros_expr::SortError>(())
/// ```
#[derive(Debug, Clone)]
pub struct ExprPool {
    id: PoolId,
    /// Each expression's node, by ID. Kept apart from its sort and bound, so a traversal,
    /// which reads only nodes, walks 16-byte entries.
    nodes: Vec<Node>,
    sorts: Vec<Sort>,
    /// For a bitvector, a value it never exceeds; zero for other sorts.
    uppers: Vec<U256>,
    /// For each node, bit `v % 64` set for each variable `v` under it. A subterm whose bits
    /// share none with a substitution's variables is its own image, so the substitution
    /// skips it without walking it.
    var_bits: Vec<u64>,
    /// The ID of each node, hashed and compared through `nodes`, so each node is stored
    /// once rather than again as a map key.
    interned: HashTable<ExprId>,
    /// Each constant's value, by [`ConstId`], and the ID of each value.
    consts: Vec<U256>,
    const_ids: FxHashMap<U256, ConstId>,
    /// Every application's arguments, one run each.
    args: Vec<ExprId>,
    /// Each run in `args`, hashed and compared through `args`, so a list is stored once.
    arg_runs: HashTable<Args>,
    vars: Vec<VarDecl>,
    var_ids: FxHashMap<String, VarId>,
    funs: Vec<FunDecl>,
    fun_ids: FxHashMap<String, FunId>,
    /// The number arguments of invariant handlers ([`Self::mark_argument`]).
    arguments: FxHashSet<ExprId>,
    /// The inputs of the hashes [`ExprPool::keccak_bytes`] computed, the empty input's,
    /// and those of the slot numbers below [`KNOWN_SLOTS`], which solc folds into
    /// literals for dynamic arrays, and of [`PROXY_SLOTS`]. Ordered, so a hash plus an offset
    /// finds its hash.
    preimages: BTreeMap<U256, Vec<u8>>,
    /// Each hash in `preimages` by its low 160 bits, the address a contract derives from
    /// it, which is all that may reach a query once `setUp` has stored it.
    by_address: FxHashMap<U256, U256>,
    /// The key of each address [`ExprPool::vm_addr`] computed from a concrete one.
    keys: FxHashMap<U256, U256>,
    /// Each signature [`ExprPool::vm_sign`] computed from a concrete key and digest, by
    /// its `r`.
    signatures: FxHashMap<U256, Signing>,
    signers: Signers,
    /// The hashes [`ExprPool::guess_keccak`] alone computed.
    guessed_hashes: FxHashSet<U256>,
    /// Each address [`ExprPool::created_address`] made, with its hash, in the order made.
    created: Vec<(ExprId, ExprId)>,
    created_hash: FxHashMap<ExprId, ExprId>,
    /// What the pool's precompiles computed from concrete bytes, by precompile, part and
    /// input, so final queries can give an application at an equal input the same value.
    precompiled: BTreeMap<(u16, precompile::Part, Vec<u8>), U256>,
    /// Whether a hash of an input that isn't concrete may equal a constant no known input
    /// hashes to. See [`ExprPool::allow_chosen_preimages`].
    chosen_preimages: bool,
    /// The literals [`ExprPool::storage_key`] searches for folded slots, until a storage
    /// key needs it; empty once searched.
    slot_literals: Vec<U256>,
    /// [`ExprPool::selector_keys`].
    selector_keys: Vec<U256>,
}

/// A signature the pool computed, with what it signed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signing {
    pub key: U256,
    pub digest: U256,
    pub signed: Signed,
}

/// The most nodes [`ExprPool::cancelled_sum`] visits in a sum before leaving it alone.
const MAX_SUM_TERMS: usize = 32;

/// The precompiles that hash their input.
const SHA256: u16 = 2;
const RIPEMD160: u16 = 3;

/// The least value final queries assume a symbolic Keccak-256 hash takes, `2^128`. Slots
/// that aren't hashes sit below it: Solidity's state variables below `2^64`, and the
/// slots libraries pick themselves are small constants, such as Solady's
/// `_TOTAL_SUPPLY_SLOT`, `0x05345cdf77eb68f44c`, about `2^66`. A real hash is below it
/// with probability `2^-128`.
pub const HASH_FLOOR: U256 = U256::from_limbs([0, 0, 1, 0]);

/// The high 96 bits of the ids the engine gives accounts at symbolic addresses, the first
/// 12 bytes of `keccak256("ouroboros.account")`; the low 64 bits count the accounts. Final
/// queries assume no created address has them.
pub const ACCOUNT_ID_PREFIX: U256 = U256::from_limbs([0xface_8771_372f_5f48, 0x2543_71a7, 0, 0]);

/// The slot numbers whose 32-byte hashes every pool knows: the base of a dynamic array
/// or long string at slot `n` is `keccak256(n)`, which solc computes at compile time.
const KNOWN_SLOTS: u16 = 256;

/// Which pool made an [`ExprId`]: IDs from one pool mean nothing in another. A clone keeps
/// its original's ID, since every ID valid in the original is valid in the clone.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PoolId(u64);

impl Default for ExprPool {
    fn default() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let mut pool = Self {
            id: PoolId(NEXT.fetch_add(1, Ordering::Relaxed)),
            nodes: Vec::new(),
            sorts: Vec::new(),
            uppers: Vec::new(),
            var_bits: Vec::new(),
            interned: HashTable::new(),
            consts: Vec::new(),
            const_ids: FxHashMap::default(),
            args: Vec::new(),
            arg_runs: HashTable::new(),
            vars: Vec::new(),
            var_ids: FxHashMap::default(),
            funs: Vec::new(),
            fun_ids: FxHashMap::default(),
            arguments: FxHashSet::default(),
            preimages: BTreeMap::new(),
            by_address: FxHashMap::default(),
            keys: FxHashMap::default(),
            signatures: FxHashMap::default(),
            signers: Signers::default(),
            guessed_hashes: FxHashSet::default(),
            created: Vec::new(),
            created_hash: FxHashMap::default(),
            precompiled: BTreeMap::new(),
            chosen_preimages: false,
            slot_literals: Vec::new(),
            selector_keys: Vec::new(),
        };
        for slot in 0..KNOWN_SLOTS {
            pool.keccak_bytes(&U256::from(slot).to_be_bytes::<32>());
        }
        for name in PROXY_SLOTS {
            pool.keccak_bytes(name.as_bytes());
        }
        pool.keccak_bytes(&[]);
        pool
    }
}

/// The names whose hashes, or the numbers just below them, are where proxies keep their
/// implementation and admin: OpenZeppelin's before EIP-1967 (USDC's), EIP-1967's and
/// EIP-1822's. solc folds the hash, so a deployed proxy's code doesn't hold the name, and
/// without it a write to a mapping's entry at a symbolic key might replace the implementation.
const PROXY_SLOTS: [&str; 7] = [
    "org.zeppelinos.proxy.implementation",
    "org.zeppelinos.proxy.admin",
    "eip1967.proxy.implementation",
    "eip1967.proxy.admin",
    "eip1967.proxy.beacon",
    "eip1967.proxy.rollback",
    "PROXIABLE",
];

/// The low 160 bits, an address's.
fn address_mask() -> U256 {
    (U256::from(1u8) << 160usize) - U256::from(1u8)
}

/// Which known inputs of a hash count as its preimages.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Preimages {
    /// Only inputs of the hashed input's own length.
    OfItsLength,
    /// Inputs of any length.
    OfAnyLength,
}

fn ordered(a: ExprId, b: ExprId) -> (ExprId, ExprId) {
    if b < a { (b, a) } else { (a, b) }
}

/// Every value `mask` keeps of some word, if there are at most `limit`.
fn submasks(mask: U256, limit: usize) -> Option<Vec<U256>> {
    let count = 1usize.checked_shl(mask.count_ones().try_into().ok()?)?;
    if count > limit {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut subset = mask;
    loop {
        out.push(subset);
        if subset.is_zero() {
            return Some(out);
        }
        subset = (subset - U256::from(1u8)) & mask;
    }
}

/// How far down [`ExprPool::zero_in`] looks: enough for solc's masked merges.
const KNOWN_ZERO_DEPTH: u8 = 4;

/// How many levels of choices [`ExprPool::unmasked`] looks through.
const UNMASK_DEPTH: u8 = 4;

/// How far down [`ExprPool::known_bits`] looks: enough for solc's short `bytes` length,
/// `and(shr(1, or(and(data, not(0xff)), length * 2)), 0x7f)`.
const KNOWN_BITS_DEPTH: u8 = 6;

/// The most powers [`ExprPool::power_table`] lists for an odd base: as many as a byte exponent
/// takes.
const POWER_TABLE: usize = 256;

/// Most leaves, counted with repeats, of the choices among constants an operation applies
/// to leaf by leaf (both operands' leaves multiplied): past this it stays one term, so a run
/// of merged words can't multiply the work of every operation on them.
const VALUE_LEAVES: usize = 16;

/// How many levels of a term [`ExprPool::length_bound`] reads.
const LENGTH_DEPTH: u8 = 6;

impl ExprPool {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn id(&self) -> PoolId {
        self.id
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// How many variables the pool has declared: each `VarId` indexes below it.
    pub(crate) fn var_count(&self) -> usize {
        self.vars.len()
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "ExprIds are only created by intern(), and nodes are never removed"
    )]
    pub fn node(&self, id: ExprId) -> &Node {
        &self.nodes[id.index()]
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "ExprIds are only created by intern(), which pushes a sort for each"
    )]
    pub fn sort(&self, id: ExprId) -> Sort {
        self.sorts[id.index()]
    }

    /// The value of a constant node's [`ConstId`].
    #[expect(
        clippy::indexing_slicing,
        reason = "ConstIds are only created by mk_const(), and constants are never removed"
    )]
    pub fn constant(&self, value: ConstId) -> U256 {
        self.consts[value.index()]
    }

    /// The arguments of an application node.
    #[expect(
        clippy::indexing_slicing,
        reason = "Args are only created by apply(), over a run it pushed, never removed"
    )]
    pub fn args(&self, args: Args) -> &[ExprId] {
        let start = args.start();
        &self.args[start..start + args.len()]
    }

    /// Calls `f` on each child of `id`, in order.
    pub fn for_each_child(&self, id: ExprId, mut f: impl FnMut(ExprId)) {
        match *self.node(id) {
            Node::Bool(_) | Node::Const { value: _, width: _ } | Node::Var(_) => {}
            Node::Not(a)
            | Node::BvNot(a)
            | Node::Clz(a)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: a,
            }
            | Node::ZeroExtend { by: _, arg: a }
            | Node::ConstArray { index: _, value: a } => f(a),
            Node::And(a, b)
            | Node::Or(a, b)
            | Node::Eq(a, b)
            | Node::Ult(a, b)
            | Node::Slt(a, b)
            | Node::Bin(_, a, b)
            | Node::Concat(a, b)
            | Node::MulHigh(a, b)
            | Node::Select { array: a, index: b } => {
                f(a);
                f(b);
            }
            Node::Ite(a, b, c)
            | Node::AddMod(a, b, c)
            | Node::MulMod(a, b, c)
            | Node::MulDiv(a, b, c)
            | Node::Store {
                array: a,
                index: b,
                value: c,
            } => {
                f(a);
                f(b);
                f(c);
            }
            Node::Apply { fun: _, args } => self.args(args).iter().copied().for_each(f),
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "VarIds are only created by var(), and declarations are never removed"
    )]
    fn var_decl(&self, var: VarId) -> &VarDecl {
        &self.vars[var.index()]
    }

    pub fn var_name(&self, var: VarId) -> &str {
        &self.var_decl(var).name
    }

    pub fn var_sort(&self, var: VarId) -> Sort {
        self.var_decl(var).sort
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "FunIds are only created by declare_fun(), and declarations are never removed"
    )]
    pub fn fun(&self, fun: FunId) -> &FunDecl {
        &self.funs[fun.index()]
    }

    pub fn const_value(&self, id: ExprId) -> Option<U256> {
        if let Node::Const { value, width: _ } = *self.node(id) {
            Some(self.constant(value))
        } else {
            None
        }
    }

    /// A constant's value and width.
    pub fn literal(&self, id: ExprId) -> Option<(U256, Width)> {
        if let Node::Const { value, width } = *self.node(id) {
            Some((self.constant(value), width))
        } else {
            None
        }
    }

    pub fn bool_value(&self, id: ExprId) -> Option<bool> {
        if let Node::Bool(b) = self.node(id) {
            Some(*b)
        } else {
            None
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "the table holds only IDs this function pushed a node for, never removed"
    )]
    pub(crate) fn intern(&mut self, node: Node, sort: Sort) -> ExprId {
        let hash = FxBuildHasher.hash_one(node);
        let nodes = &self.nodes;
        if let Some(&id) = self.interned.find(hash, |&id| nodes[id.index()] == node) {
            return id;
        }
        #[expect(
            clippy::expect_used,
            reason = "4 billion nodes would exhaust memory long before the u32 range"
        )]
        let id = ExprId(u32::try_from(self.nodes.len()).expect("ExprId space exhausted"));
        let upper = self.upper_of(&node, sort);
        self.nodes.push(node);
        self.sorts.push(sort);
        self.uppers.push(upper);
        let bits = if let Node::Var(var) = node {
            var_bit(var)
        } else {
            let mut bits = 0;
            self.for_each_child(id, |child| bits |= self.var_bits(child));
            bits
        };
        self.var_bits.push(bits);
        let nodes = &self.nodes;
        self.interned
            .insert_unique(hash, id, |&id| FxBuildHasher.hash_one(nodes[id.index()]));
        id
    }

    /// [`ExprPool::var_bits`]' entry for `id`: a bit for each variable under it.
    #[expect(
        clippy::indexing_slicing,
        reason = "ExprIds are only created by intern(), which pushes the bits for each"
    )]
    pub(crate) fn var_bits(&self, id: ExprId) -> u64 {
        self.var_bits[id.index()]
    }

    /// Whether `id` reads a variable: a constant term reads none.
    pub fn reads_vars(&self, id: ExprId) -> bool {
        self.var_bits(id) != 0
    }

    /// Whether `id` may read one of `vars`: `false` only when none of them is under it.
    pub fn may_read_any(&self, id: ExprId, vars: &[VarId]) -> bool {
        let mask = vars.iter().fold(0, |mask, &var| mask | var_bit(var));
        self.var_bits(id) & mask != 0
    }

    /// A value a bitvector expression never exceeds, from its children's bounds. It is
    /// computed once per node, so reading it costs nothing and nothing recurses.
    #[expect(
        clippy::indexing_slicing,
        reason = "ExprIds are only created by intern(), which pushes a bound for each"
    )]
    pub fn upper_bound(&self, id: ExprId) -> U256 {
        self.uppers[id.index()]
    }

    /// The values a bitvector expression can take, sorted, if there are at most `limit`
    /// of them. The set may hold values the expression never takes, but never misses
    /// one. `None` when the set would be larger, or a part of the expression has values
    /// this can't list, such as a variable.
    pub fn values(&self, id: ExprId, limit: usize) -> Option<Vec<U256>> {
        let mut known: FxHashMap<ExprId, Option<Vec<U256>>> = FxHashMap::default();
        let mut stack = vec![id];
        while let Some(&top) = stack.last() {
            if known.contains_key(&top) {
                stack.pop();
                continue;
            }
            // Children one at a time, so that a child without a set ends the node before
            // its siblings are visited.
            let mut sets = Vec::new();
            let mut pending = None;
            for child in self.value_children(top) {
                match known.get(&child) {
                    Some(Some(set)) => sets.push(set.as_slice()),
                    Some(None) => break,
                    None => {
                        pending = Some(child);
                        break;
                    }
                }
            }
            if let Some(child) = pending {
                stack.push(child);
                continue;
            }
            let set = self.values_of(top, &sets, limit);
            known.insert(top, set);
            stack.pop();
        }
        known.remove(&id).flatten()
    }

    /// The children whose sets [`ExprPool::values_of`] needs: none for a remainder by a
    /// constant or a mask with one, whose set is read from the constant alone.
    fn value_children(&self, id: ExprId) -> Vec<ExprId> {
        match *self.node(id) {
            Node::Bin(BinOp::Mod, _, b) if self.const_value(b).is_some() => Vec::new(),
            Node::Bin(BinOp::And, a, b)
                if self.const_value(a).is_some() || self.const_value(b).is_some() =>
            {
                Vec::new()
            }
            Node::Bin(_, a, b) | Node::Ite(_, a, b) => vec![a, b],
            Node::ZeroExtend { by: _, arg } => vec![arg],
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => Vec::new(),
        }
    }

    /// The set for `id`, from its children's `sets` in [`ExprPool::value_children`]'s
    /// order; fewer sets than children means a child has none.
    fn values_of(&self, id: ExprId, sets: &[&[U256]], limit: usize) -> Option<Vec<U256>> {
        let Sort::BitVec(width) = self.sort(id) else {
            return None;
        };
        let wanted = self.value_children(id).len();
        if sets.len() < wanted {
            return None;
        }
        let mut values: Vec<U256> = match *self.node(id) {
            Node::Const { value, width: _ } => vec![self.constant(value)],
            Node::Bin(BinOp::Mod, _, b) if wanted == 0 => {
                let modulus = self.const_value(b)?;
                if modulus.is_zero() {
                    vec![U256::ZERO]
                } else if modulus <= U256::from(limit) {
                    (0..modulus.to::<usize>()).map(U256::from).collect()
                } else {
                    return None;
                }
            }
            Node::Bin(BinOp::And, a, b) if wanted == 0 => {
                let mask = self.const_value(a).or_else(|| self.const_value(b))?;
                submasks(mask, limit)?
            }
            Node::Bin(op, _, _) => {
                let [left, right] = sets else { return None };
                if left.len().saturating_mul(right.len()) > limit.saturating_mul(limit) {
                    return None;
                }
                left.iter()
                    .flat_map(|&a| right.iter().map(move |&b| evm::bin(op, a, b, width)))
                    .collect()
            }
            Node::Ite(_, _, _) | Node::ZeroExtend { by: _, arg: _ } => sets.concat(),
            Node::Bool(_)
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => return None,
        };
        values.sort_unstable();
        values.dedup();
        (values.len() <= limit).then_some(values)
    }

    fn upper_of(&self, node: &Node, sort: Sort) -> U256 {
        let Sort::BitVec(width) = sort else {
            return U256::ZERO;
        };
        let mask = width.mask();
        let up = |id: ExprId| self.upper_bound(id);
        let bound = match *node {
            Node::Const { value, width: _ } => self.constant(value),
            Node::Bin(op, a, b) => match op {
                BinOp::And => up(a).min(up(b)),
                BinOp::Add => up(a).checked_add(up(b)).unwrap_or(mask),
                // A product of the bounds that fits can't wrap.
                BinOp::Mul => up(a)
                    .checked_mul(up(b))
                    .filter(|&product| product <= mask)
                    .unwrap_or(mask),
                BinOp::Div => up(a),
                // Zero for a zero modulus, else below the modulus.
                BinOp::Mod => up(a).min(up(b).saturating_sub(U256::from(1u8))),
                // `a` is the shift amount.
                BinOp::Shr => up(b),
                BinOp::Byte => U256::from(0xffu8),
                BinOp::Sub
                | BinOp::Or
                | BinOp::Xor
                | BinOp::SDiv
                | BinOp::SMod
                | BinOp::Exp
                | BinOp::Shl
                | BinOp::Sar
                | BinOp::SignExtend => mask,
            },
            Node::Clz(_) => U256::from(256u16),
            Node::Ite(_, then, other) => up(then).max(up(other)),
            Node::ZeroExtend { by: _, arg } | Node::Extract { hi: _, lo: 0, arg } => up(arg),
            Node::Concat(hi, lo) => {
                let lo_bits = match self.sort(lo) {
                    Sort::BitVec(width) => usize::from(width.bits()),
                    Sort::Bool | Sort::Array { index: _, value: _ } => 0,
                };
                (up(hi) << lo_bits) | (U256::MAX >> (256 - lo_bits))
            }
            Node::Bool(_)
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => mask,
        };
        bound.min(mask)
    }

    fn width_of(&self, id: ExprId) -> Result<Width, SortError> {
        match self.sort(id) {
            Sort::BitVec(w) => Ok(w),
            found @ (Sort::Bool | Sort::Array { index: _, value: _ }) => Err(SortError::Expected {
                expected: "a bitvector",
                found,
            }),
        }
    }

    fn word_of(&self, id: ExprId) -> Result<(), SortError> {
        let found = self.sort(id);
        if found == Sort::BitVec(Width::WORD) {
            Ok(())
        } else {
            Err(SortError::Expected {
                expected: "a 256-bit word",
                found,
            })
        }
    }

    fn bool_of(&self, id: ExprId) -> Result<(), SortError> {
        let found = self.sort(id);
        if found == Sort::Bool {
            Ok(())
        } else {
            Err(SortError::Expected {
                expected: "a Bool",
                found,
            })
        }
    }

    fn same_width(&self, a: ExprId, b: ExprId) -> Result<Width, SortError> {
        let (wa, wb) = (self.width_of(a)?, self.width_of(b)?);
        if wa == wb {
            Ok(wa)
        } else {
            Err(SortError::Mismatch {
                left: Sort::BitVec(wa),
                right: Sort::BitVec(wb),
            })
        }
    }

    fn array_of(&self, id: ExprId) -> Result<(Width, Width), SortError> {
        match self.sort(id) {
            Sort::Array { index, value } => Ok((index, value)),
            found @ (Sort::Bool | Sort::BitVec(_)) => Err(SortError::Expected {
                expected: "an array",
                found,
            }),
        }
    }

    fn mk_const(&mut self, value: U256, width: Width) -> ExprId {
        let consts = &mut self.consts;
        let id = *self.const_ids.entry(value).or_insert_with(|| {
            #[expect(
                clippy::expect_used,
                reason = "4 billion constants would exhaust memory long before the u32 range"
            )]
            let id = ConstId(u32::try_from(consts.len()).expect("ConstId space exhausted"));
            consts.push(value);
            id
        });
        self.intern(Node::Const { value: id, width }, Sort::BitVec(width))
    }

    /// The handle of the argument list `args`, added to the table if it is new.
    #[expect(
        clippy::indexing_slicing,
        reason = "the table holds only runs this function pushed into args, never removed"
    )]
    pub(crate) fn arg_run(&mut self, args: &[ExprId]) -> Args {
        let hash = FxBuildHasher.hash_one(args);
        let table = &self.args;
        let run_of = |run: &Args| &table[run.start()..run.start() + run.len()];
        if let Some(&run) = self.arg_runs.find(hash, |run| run_of(run) == args) {
            return run;
        }
        #[expect(
            clippy::expect_used,
            reason = "4 billion arguments would exhaust memory long before the u32 range"
        )]
        let run = Args {
            start: u32::try_from(self.args.len()).expect("argument space exhausted"),
            len: u32::try_from(args.len()).expect("argument space exhausted"),
        };
        self.args.extend_from_slice(args);
        let table = &self.args;
        self.arg_runs.insert_unique(hash, run, |run| {
            FxBuildHasher.hash_one(&table[run.start()..run.start() + run.len()])
        });
        run
    }

    fn folded(&mut self, folded: Folded, width: Width) -> ExprId {
        match folded {
            Folded::Expr(id) => id,
            Folded::Const(value) => self.mk_const(value, width),
        }
    }

    pub fn bool_const(&mut self, b: bool) -> ExprId {
        self.intern(Node::Bool(b), Sort::Bool)
    }

    pub fn bv_const(&mut self, value: U256, width: Width) -> Result<ExprId, SortError> {
        if value > width.mask() {
            return Err(SortError::ConstTooWide { value, width });
        }
        Ok(self.mk_const(value, width))
    }

    pub fn word(&mut self, value: U256) -> ExprId {
        self.mk_const(value, Width::WORD)
    }

    /// The variable `name`; declaring the same name twice with the same sort returns
    /// the same expression.
    pub fn var(&mut self, name: &str, sort: Sort) -> Result<ExprId, SortError> {
        let var = if let Some(&var) = self.var_ids.get(name) {
            let existing = self.var_sort(var);
            if existing != sort {
                return Err(SortError::VarRedeclared {
                    name: name.to_owned(),
                    existing,
                    requested: sort,
                });
            }
            var
        } else {
            let var = self.declare_var(name.to_owned(), sort);
            self.var_ids.insert(name.to_owned(), var);
            var
        };
        Ok(self.var_expr(var))
    }

    /// The expression that reads `var`, a fresh one included.
    pub fn var_expr(&mut self, var: VarId) -> ExprId {
        self.intern(Node::Var(var), self.var_sort(var))
    }

    /// A new variable that no other call returns, named `prefix#n` for display. It is
    /// not registered by name, so [`ExprPool::var`] never returns it, even for its
    /// display name: two fresh values stay independent however many runs share a pool.
    pub fn fresh_var(&mut self, prefix: &str, sort: Sort) -> ExprId {
        let name = format!("{prefix}#{}", self.vars.len());
        let var = self.declare_var(name, sort);
        self.intern(Node::Var(var), sort)
    }

    /// Marks `id`, a variable, as a number argument an invariant handler takes, whose clamps the
    /// engine reads as assumptions.
    pub fn mark_argument(&mut self, id: ExprId) {
        self.arguments.insert(id);
    }

    /// Whether `id` is a variable [`Self::mark_argument`] marked.
    pub fn is_argument(&self, id: ExprId) -> bool {
        self.arguments.contains(&id)
    }

    fn declare_var(&mut self, name: String, sort: Sort) -> VarId {
        #[expect(
            clippy::expect_used,
            reason = "4 billion variables would exhaust memory long before the u32 range"
        )]
        let var = VarId(u32::try_from(self.vars.len()).expect("VarId space exhausted"));
        self.vars.push(VarDecl { name, sort });
        var
    }

    /// Declaring the same name and signature again returns the same function, so equal
    /// applications stay one expression.
    pub fn declare_fun(
        &mut self,
        name: &str,
        domain: Vec<Sort>,
        range: Sort,
    ) -> Result<FunId, SortError> {
        self.declare(name, domain, range, None)
    }

    pub(crate) fn declare(
        &mut self,
        name: &str,
        domain: Vec<Sort>,
        range: Sort,
        interpretation: Option<Interpretation>,
    ) -> Result<FunId, SortError> {
        if let Some(&fun) = self.fun_ids.get(name) {
            let decl = self.fun(fun);
            if decl.domain != domain || decl.range != range || decl.interpretation != interpretation
            {
                return Err(SortError::FunRedeclared {
                    name: name.to_owned(),
                    existing_domain: decl.domain.clone(),
                    existing_range: decl.range,
                    requested_domain: domain,
                    requested_range: range,
                });
            }
            return Ok(fun);
        }
        #[expect(
            clippy::expect_used,
            reason = "4 billion functions would exhaust memory long before the u32 range"
        )]
        let fun = FunId(u32::try_from(self.funs.len()).expect("FunId space exhausted"));
        self.funs.push(FunDecl {
            name: name.to_owned(),
            domain,
            range,
            interpretation,
        });
        self.fun_ids.insert(name.to_owned(), fun);
        Ok(fun)
    }

    /// Keccak-256 of `bytes`, 8-bit expressions, as a word: a constant if every byte is
    /// one, else an application of `keccak256#len` to the bytes in 32-byte words, the last
    /// one shorter. One length always splits the same way, so equal inputs give one term.
    ///
    /// ```
    /// use alloy_primitives::{U256, keccak256};
    /// use ouroboros_expr::{ExprPool, Sort, Width};
    ///
    /// let mut pool = ExprPool::new();
    /// let byte = |pool: &mut ExprPool, value: u8| pool.bv_const(U256::from(value), Width::BYTE);
    /// let bytes = [byte(&mut pool, 0xab)?, byte(&mut pool, 0xcd)?];
    /// let hash = pool.keccak(&bytes)?;
    /// let expected = U256::from_be_bytes(keccak256([0xab, 0xcd]).0);
    /// assert_eq!(pool.const_value(hash), Some(expected));
    ///
    /// let b = pool.var("b", Sort::BitVec(Width::BYTE))?;
    /// let symbolic = pool.keccak(&[b, bytes[1]])?;
    /// assert_eq!(pool.const_value(symbolic), None);
    /// assert_eq!(pool.keccak(&[b, bytes[1]])?, symbolic);
    /// # Ok::<(), ouroboros_expr::SortError>(())
    /// ```
    pub fn keccak(&mut self, bytes: &[ExprId]) -> Result<ExprId, SortError> {
        let mut concrete = Vec::with_capacity(bytes.len());
        for &byte in bytes {
            let found = self.sort(byte);
            if found != Sort::BitVec(Width::BYTE) {
                return Err(SortError::Mismatch {
                    left: Sort::BitVec(Width::BYTE),
                    right: found,
                });
            }
            if let Some(value) = self.const_value(byte) {
                concrete.push(value.byte(0));
            }
        }
        if concrete.len() == bytes.len() {
            let hash = self.keccak_bytes(&concrete);
            return Ok(self.word(hash));
        }
        let args = self.byte_words(bytes)?;
        let domain = args.iter().map(|&arg| self.sort(arg)).collect();
        let name = format!("keccak256#{}", bytes.len());
        let fun = self.declare(
            &name,
            domain,
            Sort::BitVec(Width::WORD),
            Some(Interpretation::Keccak),
        )?;
        self.apply(fun, &args)
    }

    /// [`ExprPool::apply`], a constant where `fun` is a hash or precompile and every
    /// argument is one, as [`ExprPool::keccak`] and [`ExprPool::precompile`] compute it:
    /// substituting constants for variables reaches applications the constructors never
    /// saw constant. Plain `apply` leaves them, since final queries state each known hash
    /// as the function's value at its input.
    pub(crate) fn apply_folded(
        &mut self,
        fun: FunId,
        args: &[ExprId],
    ) -> Result<ExprId, SortError> {
        let applied = self.apply(fun, args)?;
        if let Sort::BitVec(width) = self.sort(applied)
            && let Some(value) = self.applied_to_constants(fun, args)
        {
            return Ok(self.mk_const(value & width.mask(), width));
        }
        Ok(applied)
    }

    fn applied_to_constants(&mut self, fun: FunId, args: &[ExprId]) -> Option<U256> {
        let interpretation = self.fun(fun).interpretation?;
        let mut bytes = Vec::new();
        for &arg in args {
            let value = self.const_value(arg)?;
            let Sort::BitVec(width) = self.sort(arg) else {
                return None;
            };
            let len = usize::from(width.bits() / 8);
            bytes.extend_from_slice(value.to_be_bytes::<32>().get(32 - len..)?);
        }
        match interpretation {
            Interpretation::Keccak => Some(self.keccak_bytes(&bytes)),
            Interpretation::Precompile { address, part } => {
                let value = precompile::part(address, part, &bytes);
                self.precompiled.insert((address, part, bytes), value);
                Some(value)
            }
            Interpretation::VmAddr
            | Interpretation::SignV
            | Interpretation::SignR
            | Interpretation::SignS
            | Interpretation::EcRecover => None,
        }
    }

    /// `bytes` in 32-byte words, the last one shorter, as a function of them takes them.
    fn byte_words(&mut self, bytes: &[ExprId]) -> Result<Vec<ExprId>, SortError> {
        let mut args = Vec::with_capacity(bytes.len().div_ceil(32));
        for chunk in bytes.chunks(32) {
            let mut word = None;
            for &byte in chunk {
                word = Some(match word {
                    None => byte,
                    Some(high) => self.concat(high, byte)?,
                });
            }
            args.extend(word);
        }
        Ok(args)
    }

    /// `part` of what the precompile at the small address `address` gives for `bytes`,
    /// 8-bit expressions, as a word: a constant if every byte is one, else an application
    /// of `precompile_<address>_<part>#len` to the bytes in words, as Keccak's.
    pub fn precompile(
        &mut self,
        address: u16,
        part: precompile::Part,
        bytes: &[ExprId],
    ) -> Result<ExprId, SortError> {
        let mut concrete = Vec::with_capacity(bytes.len());
        for &byte in bytes {
            let found = self.sort(byte);
            if found != Sort::BitVec(Width::BYTE) {
                return Err(SortError::Mismatch {
                    left: Sort::BitVec(Width::BYTE),
                    right: found,
                });
            }
            if let Some(value) = self.const_value(byte) {
                concrete.push(value.byte(0));
            }
        }
        if concrete.len() == bytes.len() {
            let value = precompile::part(address, part, &concrete);
            self.precompiled.insert((address, part, concrete), value);
            return Ok(self.word(value));
        }
        let args = self.byte_words(bytes)?;
        let domain = args.iter().map(|&arg| self.sort(arg)).collect();
        let suffix = match part {
            precompile::Part::Success => String::from("ok"),
            precompile::Part::Word(index) => format!("out{index}"),
        };
        let name = format!("precompile_{address:#x}_{suffix}#{}", bytes.len());
        let fun = self.declare(
            &name,
            domain,
            Sort::BitVec(Width::WORD),
            Some(Interpretation::Precompile { address, part }),
        )?;
        self.apply(fun, &args)
    }

    /// What the precompile at the small address `address` gives for concrete `bytes`, `None`
    /// if it fails, remembering each part of it for [`ExprPool::precompiled`] as
    /// [`ExprPool::keccak_bytes`] remembers a hash's input: a final query must know the value
    /// at every concrete input, or it can't tell a symbolic application equal to it from one
    /// that isn't.
    pub fn precompile_bytes(&mut self, address: u16, bytes: &[u8]) -> Option<Vec<u8>> {
        let output = precompile::run(address, bytes);
        let words = output
            .as_ref()
            .map_or(0, |output| output.len().div_ceil(32));
        let parts = std::iter::once(precompile::Part::Success).chain(
            (0..words)
                .map_while(|index| u16::try_from(index).ok())
                .map(precompile::Part::Word),
        );
        for part in parts {
            let value = precompile::part_of(address, part, output.as_deref());
            self.precompiled
                .insert((address, part, bytes.to_vec()), value);
        }
        output
    }

    /// The Keccak-256 hash of concrete `bytes`, remembering the input for
    /// [`ExprPool::keccak_preimage`]: a final query must know every concrete hash's
    /// input, or it can't tell a symbolic hash equal to it from one that isn't.
    pub fn keccak_bytes(&mut self, bytes: &[u8]) -> U256 {
        let hash = U256::from_be_bytes(alloy_primitives::keccak256(bytes).0);
        self.guessed_hashes.remove(&hash);
        self.preimages.entry(hash).or_insert_with(|| bytes.to_vec());
        self.by_address.entry(hash & address_mask()).or_insert(hash);
        hash
    }

    /// As [`ExprPool::keccak_bytes`], for an input the engine made up rather than the
    /// program: [`ExprPool::keccaks_of_len`] leaves it out unless the program hashes it too,
    /// or one round of guesses would be the next one's candidates.
    pub fn guess_keccak(&mut self, bytes: &[u8]) -> U256 {
        let hash = U256::from_be_bytes(alloy_primitives::keccak256(bytes).0);
        if !self.preimages.contains_key(&hash) {
            self.keccak_bytes(bytes);
            self.guessed_hashes.insert(hash);
        }
        hash
    }

    /// The known hash whose low 160 bits are `value`, as an address derived from it.
    pub fn keccak_with_address(&self, value: U256) -> Option<U256> {
        (value <= address_mask())
            .then(|| self.by_address.get(&value).copied())
            .flatten()
    }

    /// What the pool's precompiles computed from concrete bytes: each precompile, part and
    /// input, with the value.
    pub fn precompiled(&self) -> impl Iterator<Item = (u16, precompile::Part, &[u8], U256)> {
        self.precompiled
            .iter()
            .map(|((address, part, input), &value)| (*address, *part, input.as_slice(), value))
    }

    /// The input of `hash`, if the pool computed it from concrete bytes or seeded it.
    pub fn keccak_preimage(&self, hash: U256) -> Option<&[u8]> {
        self.preimages.get(&hash).map(Vec::as_slice)
    }

    /// The known hashes of inputs of `len` bytes, seeded ones included, ascending, but not
    /// those only [`ExprPool::guess_keccak`] computed.
    pub fn keccaks_of_len(&self, len: usize) -> impl Iterator<Item = U256> {
        self.preimages
            .iter()
            .filter(move |(hash, input)| input.len() == len && !self.guessed_hashes.contains(*hash))
            .map(|(&hash, _)| hash)
    }

    /// Searches `literals` for slots solc folded into constants ([`crate::slot_inputs`]) when
    /// [`ExprPool::storage_key`] first meets a key no known input hashes to, rather than now:
    /// the search hashes hundreds of thousands of candidates, and most tests never use such
    /// a key. Replaces literals given before that weren't searched.
    pub fn search_slots_later(&mut self, literals: Vec<U256>) {
        self.selector_keys = literals
            .iter()
            .copied()
            .filter_map(crate::selector_key)
            .take(crate::slots::SELECTOR_KEYS)
            .collect();
        self.slot_literals = literals;
    }

    /// The `bytes4` mapping keys among the literals [`ExprPool::search_slots_later`] was
    /// last given: the selectors a program's sources and code name.
    pub fn selector_keys(&self) -> &[U256] {
        &self.selector_keys
    }

    /// A concrete storage key about to be read or written. If it may be a hash no known
    /// input gives, the literals [`ExprPool::search_slots_later`] holds are searched now, so
    /// that [`ExprPool::keccak_base`] decodes the slots solc folded among them.
    pub fn storage_key(&mut self, key: U256) {
        if self.slot_literals.is_empty() || key < HASH_FLOOR || self.keccak_base(key).is_some() {
            return;
        }
        let literals = std::mem::take(&mut self.slot_literals);
        for input in crate::slot_inputs(literals) {
            self.keccak_bytes(&input);
        }
    }

    /// The known hash `value` is an offset below `2^64` from, with its input: the largest
    /// one at or below `value`. Concrete execution folds a slot such as a struct field of a
    /// mapping entry, `keccak256(key . slot) + 1`, into one constant.
    pub fn keccak_base(&self, value: U256) -> Option<(U256, &[u8])> {
        let (&hash, input) = self.preimages.range(..=value).next_back()?;
        (value - hash < U256::from(1u8) << 64usize).then_some((hash, input.as_slice()))
    }

    /// The known hash `value` is less than `2^64` below, with its input: the smallest one
    /// above `value`. ERC-1967-style storage bases are such constants, `keccak256(name) - 1`.
    pub fn keccak_above(&self, value: U256) -> Option<(U256, &[u8])> {
        let (&hash, input) = self
            .preimages
            .range(value..)
            .find(|&(&hash, _)| hash > value)?;
        (hash - value < U256::from(1u8) << 64usize).then_some((hash, input.as_slice()))
    }

    fn crypto_fun(
        &mut self,
        name: &str,
        arity: usize,
        range: Width,
        interpretation: Interpretation,
    ) -> Result<FunId, SortError> {
        let word = Sort::BitVec(Width::WORD);
        self.declare(
            name,
            vec![word; arity],
            Sort::BitVec(range),
            Some(interpretation),
        )
    }

    /// An application of `fun` to `args`, a 160-bit address, as a word.
    fn address_word(&mut self, fun: FunId, args: &[ExprId]) -> Result<ExprId, SortError> {
        let address = self.apply(fun, args)?;
        self.zero_extend(Width::WORD.bits() - Width::ADDRESS.bits(), address)
    }

    /// `vm.addr(key)` as a word, for a word `key` the path knows is a private key: the
    /// address itself if `key` is concrete, which the pool then remembers for
    /// [`ExprPool::vm_addr_key`].
    pub fn vm_addr(&mut self, key: ExprId) -> Result<ExprId, SortError> {
        if let Some(value) = self.const_value(key)
            && let Some(address) = crypto::address(value)
        {
            self.keys.insert(address, value);
            return Ok(self.word(address));
        }
        let fun = self.crypto_fun("vm_addr", 1, Width::ADDRESS, Interpretation::VmAddr)?;
        self.address_word(fun, &[key])
    }

    /// The address `CREATE2`, or `CREATE` from a symbolic address, gives from a symbolic
    /// `hash` of its preimage: the hash's low 160 bits, as a word, masked as Solidity masks
    /// it. [`ExprPool::eq`] and final queries assume it is no concrete address, since
    /// finding a salt or a deployer that gives a chosen address is a 160-bit preimage
    /// search. Evaluation doesn't assume it, so a model may put the
    /// address on a constant where the folds say it can't be: tests comparing folding with
    /// evaluation must not generate such models.
    pub fn created_address(&mut self, hash: ExprId) -> Result<ExprId, SortError> {
        let mask = self.word((U256::from(1u8) << 160usize) - U256::from(1u8));
        let address = self.bin(BinOp::And, hash, mask)?;
        if self.const_value(address).is_none() && self.created_hash.insert(address, hash).is_none()
        {
            self.created.push((address, hash));
        }
        Ok(address)
    }

    /// The hash the created address `address` was made from, if it is one.
    pub(crate) fn created_from(&self, address: ExprId) -> Option<ExprId> {
        self.created_hash.get(&address).copied()
    }

    /// Whether `id` is a hash the pool couldn't compute.
    pub(crate) fn is_symbolic_hash(&self, id: ExprId) -> bool {
        matches!(*self.node(id), Node::Apply { fun, args: _ }
            if self.fun(fun).interpretation == Some(Interpretation::Keccak))
    }

    /// Each address [`ExprPool::created_address`] made, with its hash.
    pub fn created_addresses(&self) -> &[(ExprId, ExprId)] {
        &self.created
    }

    /// The private key whose address [`ExprPool::vm_addr`] computed as `address`.
    pub fn vm_addr_key(&self, address: U256) -> Option<U256> {
        self.keys.get(&address).copied()
    }

    /// `vm.sign(key, digest)`'s `v`, `r` and `s`, words, for a `key` the path knows is a
    /// private key: constants if both are, which the pool then remembers for
    /// [`ExprPool::signing`].
    pub fn vm_sign(&mut self, key: ExprId, digest: ExprId) -> Result<[ExprId; 3], SortError> {
        match self.const_value(key).map(crypto::address) {
            Some(Some(signer)) => {
                self.signers.known.insert(signer);
            }
            // No key: nothing it gives is a signature.
            Some(None) => {}
            None => self.signers.any = true,
        }
        if let (Some(key_value), Some(digest_value)) =
            (self.const_value(key), self.const_value(digest))
            && let Some(signed) = crypto::sign(key_value, digest_value)
        {
            self.signatures.insert(
                signed.r,
                Signing {
                    key: key_value,
                    digest: digest_value,
                    signed,
                },
            );
            return Ok([signed.v, signed.r, signed.s].map(|value| self.word(value)));
        }
        let mut parts = [key; 3];
        for (part, (name, interpretation)) in parts.iter_mut().zip([
            ("vm_sign_v", Interpretation::SignV),
            ("vm_sign_r", Interpretation::SignR),
            ("vm_sign_s", Interpretation::SignS),
        ]) {
            let fun = self.crypto_fun(name, 2, Width::WORD, interpretation)?;
            *part = self.apply(fun, &[key, digest])?;
        }
        Ok(parts)
    }

    /// The signature [`ExprPool::vm_sign`] computed whose `r` is `r`, with its key and
    /// digest.
    pub fn signing(&self, r: U256) -> Option<Signing> {
        self.signatures.get(&r).copied()
    }

    /// What `ecrecover(digest, v, r, s)` returns, as a word: zero for an invalid signature.
    /// A constant if every argument is, or if a concrete one already makes it invalid.
    pub fn ecrecover(
        &mut self,
        digest: ExprId,
        v: ExprId,
        r: ExprId,
        s: ExprId,
    ) -> Result<ExprId, SortError> {
        let values = [digest, v, r, s].map(|arg| self.const_value(arg));
        if let [Some(digest), Some(v), Some(r), Some(s)] = values {
            let signer = crypto::recover(digest, v, r, s);
            self.signers.known.insert(signer);
            return Ok(self.word(signer));
        }
        let [_, v_value, r_value, s_value] = values;
        let parity = |v: U256| v == U256::from(27u8) || v == U256::from(28u8);
        let scalar = |x: U256| !x.is_zero() && x < crypto::SECP256K1_ORDER;
        if v_value.is_some_and(|v| !parity(v))
            || r_value.is_some_and(|r| !scalar(r))
            || s_value.is_some_and(|s| !scalar(s))
        {
            return Ok(self.word(U256::ZERO));
        }
        let fun = self.crypto_fun("ecrecover", 4, Width::ADDRESS, Interpretation::EcRecover)?;
        self.address_word(fun, &[digest, v, r, s])
    }

    /// Whose signatures the run has seen.
    pub fn signers(&self) -> &Signers {
        &self.signers
    }

    /// As [`ExprPool::signers`], to record an assumption, or to take one test's signers
    /// back out before the next.
    pub fn signers_mut(&mut self) -> &mut Signers {
        &mut self.signers
    }

    pub fn apply(&mut self, fun: FunId, args: &[ExprId]) -> Result<ExprId, SortError> {
        let decl = self.fun(fun);
        if decl.domain.len() != args.len() {
            return Err(SortError::Arity {
                name: decl.name.clone(),
                expected: decl.domain.len(),
                found: args.len(),
            });
        }
        for (&arg, &expected) in args.iter().zip(&decl.domain) {
            let found = self.sort(arg);
            if found != expected {
                return Err(SortError::Mismatch {
                    left: expected,
                    right: found,
                });
            }
        }
        let range = decl.range;
        let args = self.arg_run(args);
        Ok(self.intern(Node::Apply { fun, args }, range))
    }

    pub fn not(&mut self, a: ExprId) -> Result<ExprId, SortError> {
        self.bool_of(a)?;
        if let Some(b) = self.bool_value(a) {
            return Ok(self.bool_const(!b));
        }
        if let Node::Not(inner) = self.node(a) {
            return Ok(*inner);
        }
        Ok(self.intern(Node::Not(a), Sort::Bool))
    }

    fn is_negation_of(&self, a: ExprId, b: ExprId) -> bool {
        if let Node::Not(inner) = self.node(a) {
            *inner == b
        } else if let Node::Not(inner) = self.node(b) {
            *inner == a
        } else {
            false
        }
    }

    pub fn and(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        self.bool_of(a)?;
        self.bool_of(b)?;
        match (self.bool_value(a), self.bool_value(b)) {
            (Some(false), _) | (_, Some(false)) => return Ok(self.bool_const(false)),
            (Some(true), _) => return Ok(b),
            (_, Some(true)) => return Ok(a),
            (None, None) => {}
        }
        if a == b {
            return Ok(a);
        }
        if self.is_negation_of(a, b) {
            return Ok(self.bool_const(false));
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::And(a, b), Sort::Bool))
    }

    pub fn or(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        self.bool_of(a)?;
        self.bool_of(b)?;
        match (self.bool_value(a), self.bool_value(b)) {
            (Some(true), _) | (_, Some(true)) => return Ok(self.bool_const(true)),
            (Some(false), _) => return Ok(b),
            (_, Some(false)) => return Ok(a),
            (None, None) => {}
        }
        if a == b {
            return Ok(a);
        }
        if self.is_negation_of(a, b) {
            return Ok(self.bool_const(true));
        }
        if let Some(either) = self.looser_bound(a, b) {
            return Ok(either);
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::Or(a, b), Sort::Bool))
    }

    /// `x < j || x < k` is `x < max(j, k)`, as in solc's checked `**`, which tests the base
    /// against two limits.
    fn looser_bound(&self, a: ExprId, b: ExprId) -> Option<ExprId> {
        let (&Node::Ult(term, limit), &Node::Ult(other, other_limit)) =
            (self.node(a), self.node(b))
        else {
            return None;
        };
        let (limit, other_limit) = (self.const_value(limit)?, self.const_value(other_limit)?);
        (term == other).then_some(if limit >= other_limit { a } else { b })
    }

    pub fn ite(&mut self, cond: ExprId, then: ExprId, other: ExprId) -> Result<ExprId, SortError> {
        self.bool_of(cond)?;
        let sort = self.sort(then);
        let other_sort = self.sort(other);
        if sort != other_sort {
            return Err(SortError::Mismatch {
                left: sort,
                right: other_sort,
            });
        }
        if let Some(c) = self.bool_value(cond) {
            return Ok(if c { then } else { other });
        }
        // Under `cond` an inner choice on `cond` takes its first arm, and otherwise its
        // second: a merged `a && b` tests `a` once more inside the arm `a` chose.
        if let &Node::Ite(inner, first, _) = self.node(then)
            && inner == cond
        {
            return self.ite(cond, first, other);
        }
        if let &Node::Ite(inner, _, second) = self.node(other)
            && inner == cond
        {
            return self.ite(cond, then, second);
        }
        if then == other {
            return Ok(then);
        }
        match (self.bool_value(then), self.bool_value(other)) {
            (Some(true), Some(false)) => return Ok(cond),
            (Some(false), Some(true)) => return self.not(cond),
            (Some(_) | None, Some(_) | None) => {}
        }
        if let Node::Not(inner) = self.node(cond) {
            let inner = *inner;
            return self.ite(inner, other, then);
        }
        // Where `x == k` holds, `x` is `k`: a merged `a && b` is `a` where `a` is zero, and
        // with that arm a constant, testing the choice against zero splits into its parts.
        if let &Node::Eq(a, b) = self.node(cond) {
            for (x, k) in [(a, b), (b, a)] {
                if then == x && self.const_value(k).is_some() {
                    return self.ite(cond, k, other);
                }
            }
        }
        Ok(self.intern(Node::Ite(cond, then, other), sort))
    }

    pub fn eq(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        let sort = self.sort(a);
        let other = self.sort(b);
        if sort != other {
            return Err(SortError::Mismatch {
                left: sort,
                right: other,
            });
        }
        if let Sort::Array { index: _, value: _ } = sort {
            return Err(SortError::Expected {
                expected: "a Bool or bitvector",
                found: sort,
            });
        }
        if a == b {
            return Ok(self.bool_const(true));
        }
        if let (Some(x), Some(y)) = (self.const_value(a), self.const_value(b)) {
            return Ok(self.bool_const(x == y));
        }
        match (self.bool_value(a), self.bool_value(b)) {
            (Some(x), Some(y)) => return Ok(self.bool_const(x == y)),
            (Some(true), None) => return Ok(b),
            (None, Some(true)) => return Ok(a),
            (Some(false), None) => return self.not(b),
            (None, Some(false)) => return self.not(a),
            (None, None) => {}
        }
        if !self.two_flags(a, b)
            && let Some(each) = self.per_leaf(a, b, &mut |pool, x, y| pool.eq(x, y))?
        {
            return Ok(each);
        }
        if let Some(each) = self.against_own_arm(a, b, &mut |pool, x, y| pool.eq(x, y))? {
            return Ok(each);
        }
        for (k, other) in [(a, b), (b, a)] {
            let Some(k) = self.const_value(k) else {
                continue;
            };
            // solc tests `x != y` as `x - y`, nonzero: the equality of `x` and `y` is
            // what the folds below and the path's bounds read.
            if let &Node::Bin(op @ (BinOp::Sub | BinOp::Add), x, y) = self.node(other) {
                let width = self.width_of(other)?;
                if op == BinOp::Sub && k.is_zero() {
                    return self.eq(x, y);
                }
                if let Some(c) = self.const_value(y) {
                    let shifted = if op == BinOp::Sub {
                        k.wrapping_add(c)
                    } else {
                        k.wrapping_sub(c)
                    };
                    let shifted = self.mk_const(shifted & width.mask(), width);
                    return self.eq(x, shifted);
                }
            }
            // `t ^ c == k` is `t == c ^ k`.
            if let &Node::Bin(BinOp::Xor, x, y) = self.node(other) {
                for (term, operand) in [(x, y), (y, x)] {
                    if let Some(c) = self.const_value(operand) {
                        let width = self.width_of(other)?;
                        let k = self.mk_const(k ^ c, width);
                        return self.eq(term, k);
                    }
                }
            }
            if let Some(check) = self.overflow_check(k, other)? {
                return Ok(check);
            }
            // `c * flag == k` is the choice `flag ? c : 0` against `k`, which folds as the
            // sum the flag's multiple was folded into, `flag ? k2 + c : k2`, does.
            if let Some(choice) = self.as_choice(other)?
                && self.constant_arms(choice).is_some()
            {
                let width = self.width_of(other)?;
                let k = self.mk_const(k, width);
                return self.eq(choice, k);
            }
        }
        for (x, quotient) in [(a, b), (b, a)] {
            if let Some(check) = self.constant_overflow_check(x, quotient)? {
                return Ok(check);
            }
        }
        // A choice equals one of its arms where it picks it, or where the other arm is
        // equal too: `normalized(s) == expected` on the path that took one arm.
        for (choice, x) in [(a, b), (b, a)] {
            if let &Node::Ite(cond, then, other) = self.node(choice) {
                if then == x {
                    let rest = self.eq(other, x)?;
                    return self.or(cond, rest);
                }
                if other == x {
                    let rest = self.eq(then, x)?;
                    let not_cond = self.not(cond)?;
                    return self.or(not_cond, rest);
                }
            }
        }
        // `t ^ x == t ^ y` is `x == y`.
        if let (&Node::Bin(BinOp::Xor, a1, a2), &Node::Bin(BinOp::Xor, b1, b2)) =
            (self.node(a), self.node(b))
        {
            for (shared, x, other, y) in [
                (a1, a2, b1, b2),
                (a1, a2, b2, b1),
                (a2, a1, b1, b2),
                (a2, a1, b2, b1),
            ] {
                if shared == other {
                    return self.eq(x, y);
                }
            }
        }
        if let Some(same) = self.hashes_eq(a, b)? {
            return Ok(same);
        }
        let created_constant = |x: ExprId, y: ExprId| {
            self.created_hash.contains_key(&x) && self.const_value(y).is_some()
        };
        if created_constant(a, b) || created_constant(b, a) {
            return Ok(self.bool_const(false));
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::Eq(a, b), Sort::Bool))
    }

    /// `a == b` for two Keccak-256 hashes, under the assumption final queries make
    /// (`ouroboros_smt::keccak`) that hashes of distinct inputs differ: the conjunction of
    /// their input words' equalities when both are applications of one `keccak256#len`
    /// (one function per input length, so its words split alike), false when they are of
    /// different lengths. A hash whose input is itself a hash pair, as a mapping of
    /// mappings gives, is compared the same way, from a worklist. `None` when either
    /// isn't an application of a Keccak function: a constant may be a hash of an input
    /// the pool never saw, which only the final query's axioms can weigh.
    fn hashes_eq(&mut self, a: ExprId, b: ExprId) -> Result<Option<ExprId>, SortError> {
        let keccak = |pool: &Self, id: ExprId| {
            let &Node::Apply { fun, args } = pool.node(id) else {
                return None;
            };
            (pool.fun(fun).interpretation == Some(Interpretation::Keccak)).then_some((fun, args))
        };
        let (Some(_), Some(_)) = (keccak(self, a), keccak(self, b)) else {
            return Ok(None);
        };
        let mut same = self.bool_const(true);
        let mut pending = vec![(a, b)];
        while let Some((x, y)) = pending.pop() {
            let pair = match (keccak(self, x), keccak(self, y)) {
                (Some((f, xs)), Some((g, ys))) if x != y => Some((f, xs, g, ys)),
                (Some(_) | None, Some(_) | None) => None,
            };
            let Some((f, xs, g, ys)) = pair else {
                let words = self.eq(x, y)?;
                same = self.and(same, words)?;
                continue;
            };
            if f != g {
                return Ok(Some(self.bool_const(false)));
            }
            let words: Vec<(ExprId, ExprId)> = self
                .args(xs)
                .iter()
                .copied()
                .zip(self.args(ys).iter().copied())
                .collect();
            pending.extend(words);
        }
        Ok(Some(same))
    }

    /// Lets a hash of an input that isn't concrete equal any constant, as the real function
    /// can. By default [`ExprPool::eq_tested`] assumes that a Keccak-256, SHA-256 or RIPEMD-160
    /// hash equals a constant only if the pool has seen an input of the same length hash
    /// to it: finding an input for a constant from the code is a preimage search, unless
    /// the input is in the code too, and seeding [`ExprPool::keccak_bytes`] with the
    /// code's literals covers those. The assumption is only for whole hashes; a truncated
    /// one, such as a selector, can be brute-forced and is left alone.
    pub fn allow_chosen_preimages(&mut self) {
        self.chosen_preimages = true;
    }

    /// Whether [`ExprPool::allow_chosen_preimages`] was called.
    pub fn chosen_preimages(&self) -> bool {
        self.chosen_preimages
    }

    /// `a == b` as the program tests it, with an EVM `EQ` or `ISZERO`: [`ExprPool::eq`],
    /// false where it compares a whole hash with a constant no input the pool knows hashes
    /// to, unless [`ExprPool::allow_chosen_preimages`]. Only for the program's own tests:
    /// storage keys compare with [`ExprPool::eq`], since a slot may hold a value under a
    /// hash whose input the run never saw, written before it started or by a cheat. So
    /// the hash and the constant must be what the program compares, not an equality that
    /// folding exposes inside them, as testing a value read from a slot exposes whether
    /// the slot aliased.
    pub fn eq_tested(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        if !self.chosen_preimages && self.compares_unhashed(a, b, Preimages::OfItsLength) {
            return Ok(self.bool_const(false));
        }
        self.eq(a, b)
    }

    /// Whether [`ExprPool::eq_tested`] takes `a == b` as false because it assumes no input
    /// hashes to a constant no input of any length is known to hash to, which a verdict
    /// resting on it must say. Where an input of another length is known, the assumption
    /// is that the hash has no collisions, which every tool makes.
    pub fn assumes_no_preimage(&self, a: ExprId, b: ExprId) -> bool {
        !self.chosen_preimages && self.compares_unhashed(a, b, Preimages::OfAnyLength)
    }

    /// Whether `a == b` compares a whole hash with a constant no `known` input hashes to:
    /// directly, or as `x - y == 0` or `x ± c == k`, the forms [`ExprPool::eq`] reads as
    /// `x == y` and `x == k ∓ c`.
    fn compares_unhashed(&self, left: ExprId, right: ExprId, known: Preimages) -> bool {
        let unhashed = |hash: ExprId, constant: ExprId| {
            self.const_value(constant)
                .is_some_and(|value| self.no_known_preimage(hash, value, known))
        };
        if unhashed(left, right) || unhashed(right, left) {
            return true;
        }
        [(left, right), (right, left)]
            .into_iter()
            .any(|(constant, other)| {
                let Some(constant) = self.const_value(constant) else {
                    return false;
                };
                let &Node::Bin(op @ (BinOp::Sub | BinOp::Add), term, operand) = self.node(other)
                else {
                    return false;
                };
                if op == BinOp::Sub
                    && constant.is_zero()
                    && (unhashed(term, operand) || unhashed(operand, term))
                {
                    return true;
                }
                let (Some(addend), Ok(width)) = (self.const_value(operand), self.width_of(other))
                else {
                    return false;
                };
                let shifted = if op == BinOp::Sub {
                    constant.wrapping_add(addend)
                } else {
                    constant.wrapping_sub(addend)
                };
                self.no_known_preimage(term, shifted & width.mask(), known)
            })
    }

    /// Whether `hash` is a hash of an input that isn't concrete for which the pool knows
    /// no `known` input hashing to `value`.
    fn no_known_preimage(&self, hash: ExprId, value: U256, known: Preimages) -> bool {
        let Node::Apply { fun, args } = self.node(hash) else {
            return false;
        };
        let len: usize = self
            .args(*args)
            .iter()
            .map(|&arg| match self.sort(arg) {
                Sort::BitVec(width) => usize::from(width.bits() / 8),
                Sort::Bool | Sort::Array { .. } => 0,
            })
            .sum();
        match self.fun(*fun).interpretation {
            Some(Interpretation::Keccak) => self
                .preimages
                .get(&value)
                .is_none_or(|input| known == Preimages::OfItsLength && input.len() != len),
            Some(Interpretation::Precompile {
                address: address @ (SHA256 | RIPEMD160),
                part: part @ precompile::Part::Word(0),
            }) => !self.precompiled.iter().any(|((at, of, input), output)| {
                *at == address
                    && *of == part
                    && (known == Preimages::OfAnyLength || input.len() == len)
                    && *output == value
            }),
            Some(
                Interpretation::Precompile { .. }
                | Interpretation::VmAddr
                | Interpretation::SignV
                | Interpretation::SignR
                | Interpretation::SignS
                | Interpretation::EcRecover,
            )
            | None => false,
        }
    }

    /// solc's checked multiplication by a constant `c` tests `c == (x * c) / x`, which
    /// holds exactly when `x` is nonzero and `x * c` doesn't wrap: past a wrap the product
    /// is smaller than `x * c`, and so the quotient is smaller than `c`. With `c` one the
    /// product has already folded to `x`, and `x / x` is one exactly when `x` is nonzero.
    fn overflow_check(&mut self, c: U256, quotient: ExprId) -> Result<Option<ExprId>, SortError> {
        if c == U256::ZERO {
            return Ok(None);
        }
        let &Node::Bin(BinOp::Div, product, x) = self.node(quotient) else {
            return Ok(None);
        };
        if product == x {
            if c != U256::from(1u8) {
                return Ok(Some(self.bool_const(false)));
            }
            let width = self.width_of(x)?;
            let zero = self.mk_const(U256::ZERO, width);
            let is_zero = self.eq(x, zero)?;
            return self.not(is_zero).map(Some);
        }
        let &Node::Bin(BinOp::Mul, p, q) = self.node(product) else {
            return Ok(None);
        };
        let factor = if p == x {
            q
        } else if q == x {
            p
        } else {
            return Ok(None);
        };
        if self.const_value(factor) != Some(c) {
            return Ok(None);
        }
        let width = self.width_of(x)?;
        let zero = self.mk_const(U256::ZERO, width);
        let is_zero = self.eq(x, zero)?;
        let nonzero = self.not(is_zero)?;
        let limit = self.mk_const(width.mask() / c, width);
        let wraps = self.ult(limit, x)?;
        let fits = self.not(wraps)?;
        self.and(nonzero, fits).map(Some)
    }

    /// solc's checked multiplication by a constant `c` also tests `x == (x * c) / c`, which
    /// holds exactly when `x * c` doesn't wrap, `x <= MAX / c`: past a wrap the product is
    /// smaller than `x * c`, and so the quotient is smaller than `x`.
    fn constant_overflow_check(
        &mut self,
        x: ExprId,
        quotient: ExprId,
    ) -> Result<Option<ExprId>, SortError> {
        let &Node::Bin(BinOp::Div, product, divisor) = self.node(quotient) else {
            return Ok(None);
        };
        let Some(c) = self.const_value(divisor).filter(|c| !c.is_zero()) else {
            return Ok(None);
        };
        let &Node::Bin(BinOp::Mul, p, q) = self.node(product) else {
            return Ok(None);
        };
        if !((p == x && q == divisor) || (q == x && p == divisor)) {
            return Ok(None);
        }
        let width = self.width_of(x)?;
        let limit = self.mk_const(width.mask() / c, width);
        let wraps = self.ult(limit, x)?;
        self.not(wraps).map(Some)
    }

    /// Unsigned `a < b`.
    pub fn ult(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        let width = self.same_width(a, b)?;
        let (ca, cb) = (self.const_value(a), self.const_value(b));
        if let (Some(x), Some(y)) = (ca, cb) {
            return Ok(self.bool_const(evm::ult(x, y)));
        }
        if a == b || cb == Some(U256::ZERO) || ca == Some(width.mask()) {
            return Ok(self.bool_const(false));
        }
        if !self.two_flags(a, b)
            && let Some(each) = self.per_leaf(a, b, &mut |pool, x, y| pool.ult(x, y))?
        {
            return Ok(each);
        }
        if let Some(each) = self.against_own_arm(a, b, &mut |pool, x, y| pool.ult(x, y))? {
            return Ok(each);
        }
        // Bounds settle a comparison with a constant: `c < x` fails if `x` can't exceed
        // `c`, and `x < c` holds if `x` can't reach it.
        if ca.is_some_and(|x| self.upper_bound(b) <= x) {
            return Ok(self.bool_const(false));
        }
        if cb.is_some_and(|y| self.upper_bound(a) < y) {
            return Ok(self.bool_const(true));
        }
        // `a - y` wraps above `a` exactly when `y > a`: Solidity's checked subtraction
        // tests the first, and the second bounds `y`, which the branch checker can use.
        if let &Node::Bin(BinOp::Sub, x, y) = self.node(b)
            && x == a
        {
            return self.ult(a, y);
        }
        // `0 < x >> k` is `2^k - 1 < x`: Solar compiles the MSB steps' `gt(r, 2^k - 1)`
        // to the first, solc keeps the second, and one form lets the two meet.
        if ca == Some(U256::ZERO)
            && let &Node::Bin(BinOp::Shr, k, x) = self.node(b)
            && let Some(k) = self.const_value(k).and_then(|k| usize::try_from(k).ok())
            && k < 256
        {
            let below = self.mk_const((U256::from(1u8) << k) - U256::from(1u8), width);
            return self.ult(below, x);
        }
        // `0 < y` is `y != 0`, which `iszero` and solc's rounding test write.
        if ca == Some(U256::ZERO) {
            let is_zero = self.eq(b, a)?;
            return self.not(is_zero);
        }
        // Masking only clears bits, so `x & m` never exceeds `x`.
        if let &Node::Bin(BinOp::And, p, q) = self.node(b)
            && (p == a || q == a)
        {
            return Ok(self.bool_const(false));
        }
        // A sum whose addends' bounds add up within the width can't wrap, so it is never
        // below an addend: Solidity's checked addition of bounded values, as when summing
        // masked bytes.
        if let &Node::Bin(BinOp::Add, p, q) = self.node(a)
            && (p == b || q == b)
            && self
                .upper_bound(p)
                .checked_add(self.upper_bound(q))
                .is_some_and(|sum| sum <= width.mask())
        {
            return Ok(self.bool_const(false));
        }
        Ok(self.intern(Node::Ult(a, b), Sort::Bool))
    }

    /// Signed `a < b`.
    pub fn slt(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        let width = self.same_width(a, b)?;
        if let (Some(x), Some(y)) = (self.const_value(a), self.const_value(b)) {
            return Ok(self.bool_const(evm::slt(x, y, width)));
        }
        if a == b {
            return Ok(self.bool_const(false));
        }
        if !self.two_flags(a, b)
            && let Some(each) = self.per_leaf(a, b, &mut |pool, x, y| pool.slt(x, y))?
        {
            return Ok(each);
        }
        if let Some(each) = self.against_own_arm(a, b, &mut |pool, x, y| pool.slt(x, y))? {
            return Ok(each);
        }
        Ok(self.intern(Node::Slt(a, b), Sort::Bool))
    }

    pub fn bv_not(&mut self, a: ExprId) -> Result<ExprId, SortError> {
        let width = self.width_of(a)?;
        if let Some(x) = self.const_value(a) {
            return Ok(self.mk_const(evm::not(x, width), width));
        }
        if let Node::BvNot(inner) = self.node(a) {
            return Ok(*inner);
        }
        Ok(self.intern(Node::BvNot(a), Sort::BitVec(width)))
    }

    /// `CLZ`: leading zero bits of a word, 256 for zero.
    pub fn clz(&mut self, a: ExprId) -> Result<ExprId, SortError> {
        self.word_of(a)?;
        if let Some(x) = self.const_value(a) {
            return Ok(self.word(evm::clz(x)));
        }
        Ok(self.intern(Node::Clz(a), Sort::BitVec(Width::WORD)))
    }

    pub fn bin(&mut self, op: BinOp, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        let width = self.same_width(a, b)?;
        if op.is_word_only() {
            self.word_of(a)?;
        }
        if let Some(folded) = self.simplify_bin(op, a, b, width) {
            return Ok(self.folded(folded, width));
        }
        if (matches!(op, BinOp::And | BinOp::Or) || !self.is_flag(a) && !self.is_flag(b))
            && let Some(each) = self.per_leaf(a, b, &mut |pool, x, y| pool.bin(op, x, y))?
        {
            return Ok(each);
        }
        // A pair that one condition swaps, combined in either order: the sum, product or `XOR`
        // of a sorted pair is that of the pair.
        if op.is_commutative()
            && let (&Node::Ite(c, p, q), &Node::Ite(d, r, s)) = (self.node(a), self.node(b))
            && (c, p, q) == (d, s, r)
        {
            return self.bin(op, p, q);
        }
        if let Some(rewritten) = self.rewritten_bin(op, a, b, width)? {
            return Ok(rewritten);
        }
        if matches!(op, BinOp::Add | BinOp::Sub)
            && let Some(sum) = self.cancelled_sum(op, a, b, width)?
        {
            return Ok(sum);
        }
        // A mask that keeps every bit that may be set changes nothing.
        if op == BinOp::And {
            for (mask, other) in [(a, b), (b, a)] {
                if let Some(bits) = self.const_value(mask) {
                    let known = self.known_bits(other, KNOWN_BITS_DEPTH);
                    if width.mask() & !known.zeros() & !bits == U256::ZERO {
                        return Ok(other);
                    }
                    // Neither does a side of an `OR` or `XOR` with no bit under the mask:
                    // solc reading one field of a packed slot it has just written.
                    if let &Node::Bin(BinOp::Or | BinOp::Xor, p, q) = self.node(other) {
                        for (kept, dropped) in [(p, q), (q, p)] {
                            let zeros = self.known_bits(dropped, KNOWN_BITS_DEPTH).zeros();
                            if bits & !zeros == U256::ZERO {
                                return self.bin(BinOp::And, mask, kept);
                            }
                        }
                    }
                }
            }
        }
        // `concat(x, 0) >> k`, the zeros `k` bits wide, is `x` zero-extended: an address
        // read from the top of a word.
        if op == BinOp::Shr
            && let &Node::Concat(upper, zeros) = self.node(b)
            && self.const_value(zeros) == Some(U256::ZERO)
            && let Ok(zeros_width) = self.width_of(zeros)
            && self.const_value(a) == Some(U256::from(zeros_width.bits()))
        {
            return self.zero_extend(zeros_width.bits(), upper);
        }
        if op == BinOp::Div
            && let Some(quotient) = self.quotient_of_product(a, b, width)?
        {
            return Ok(quotient);
        }
        if op == BinOp::Exp
            && let Some(power) = self.exact_power(a, b)?
        {
            return Ok(power);
        }
        let (a, b) = if op.is_commutative() {
            ordered(a, b)
        } else {
            (a, b)
        };
        Ok(self.intern(Node::Bin(op, a, b), Sort::BitVec(width)))
    }

    /// Rewrites that let two ways of writing one word meet as one term, as Solady's
    /// `fullMulDiv` and Remco Bloemen's 512-bit product do for `x * y / 2^128`, and
    /// Solady's `P256.normalized` does with a product by a comparison:
    /// - `x - (x & m)` is `x & ~m`: the masked bits are a subset of `x`'s, so nothing
    ///   borrows.
    /// - `(x & m) >> k` is `x >> k` when `m` keeps every bit from `k` up.
    /// - In an `XOR`, a product with a flag, `x * ite(c, 1, 0)`, is the choice
    ///   `ite(c, x, 0)`.
    /// - `t ^ (u ^ t)` is `u`; `t ^ ite(c, u, 0)` is `ite(c, t ^ u, t)` when `t ^ u`
    ///   folds, as it does in `normalized`, so the choice is between the folded values.
    /// - In an `OR`, a product with or quotient by `2^k` is the shift it is as bits.
    /// - The sum of two shifts by constants with no bit both may set is their `OR`.
    ///
    /// Others let Solar's forms meet solc's:
    /// - Two shifts the same way by constants are one by their sum.
    /// - `(x << k) >> k` is a mask of the low bits, and so is a remainder by `2^k`.
    /// - `t + x * ite(c, 1, 0)` is `ite(c, t + x, t)` when `t + x` folds.
    /// - `SIGNEXTEND` drops a mask that keeps every byte it reads.
    ///
    /// Elsewhere products with flags or powers of two, and quotients by powers of two, stay
    /// as they are: solc's overflow checks, the mulDiv lemmas and the lifter's product
    /// lemmas look for them.
    fn rewritten_bin(
        &mut self,
        op: BinOp,
        a: ExprId,
        b: ExprId,
        width: Width,
    ) -> Result<Option<ExprId>, SortError> {
        match op {
            BinOp::Sub => {
                if let &Node::Bin(BinOp::And, p, q) = self.node(b) {
                    let mask = if p == a {
                        q
                    } else if q == a {
                        p
                    } else {
                        return Ok(None);
                    };
                    let kept = self.bv_not(mask)?;
                    return self.bin(BinOp::And, a, kept).map(Some);
                }
            }
            BinOp::Shl | BinOp::Shr
                if let &Node::Bin(inner, k2, x) = self.node(b)
                    && inner == op
                    && let (Some(k1), Some(k2)) = (self.const_value(a), self.const_value(k2)) =>
            {
                // Two shifts the same way by constants are one by their sum: Solar folds
                // log2's `shr(128, shr(127, r * r))` to `shr(255, r * r)`, solc doesn't.
                let total = self.word(k1.saturating_add(k2));
                return self.bin(op, total, x).map(Some);
            }
            BinOp::Shr => {
                // `(x << k) >> k` keeps the low `256 - k` bits: Solar's cast to a narrower
                // unsigned type, which solc writes as the mask.
                if let Some(k) = self.const_value(a).and_then(|k| usize::try_from(k).ok())
                    && k < 256
                    && let &Node::Bin(BinOp::Shl, k2, x) = self.node(b)
                    && self.const_value(k2) == self.const_value(a)
                {
                    let low = self.word(U256::MAX >> k);
                    return self.bin(BinOp::And, low, x).map(Some);
                }
                if let Some(k) = self.const_value(a).and_then(|k| usize::try_from(k).ok())
                    && k < 256
                    && let &Node::Bin(BinOp::And, p, q) = self.node(b)
                {
                    let below = (U256::from(1u8) << k) - U256::from(1u8);
                    for (mask, x) in [(p, q), (q, p)] {
                        if self
                            .const_value(mask)
                            .is_some_and(|m| m | below == U256::MAX)
                        {
                            return self.bin(BinOp::Shr, a, x).map(Some);
                        }
                    }
                }
            }
            BinOp::Xor => {
                let (choice_a, choice_b) = (self.as_choice(a)?, self.as_choice(b)?);
                if choice_a.is_some() || choice_b.is_some() {
                    let a = choice_a.unwrap_or(a);
                    let b = choice_b.unwrap_or(b);
                    return self.bin(BinOp::Xor, a, b).map(Some);
                }
                for (t, inner) in [(a, b), (b, a)] {
                    if let &Node::Bin(BinOp::Xor, p, q) = self.node(inner) {
                        if p == t {
                            return Ok(Some(q));
                        }
                        if q == t {
                            return Ok(Some(p));
                        }
                    }
                }
                for (t, choice) in [(a, b), (b, a)] {
                    let &Node::Ite(cond, then, other) = self.node(choice) else {
                        continue;
                    };
                    let (u, then_is_u) = if self.const_value(other) == Some(U256::ZERO) {
                        (then, true)
                    } else if self.const_value(then) == Some(U256::ZERO) {
                        (other, false)
                    } else {
                        continue;
                    };
                    let merged = self.bin(BinOp::Xor, t, u)?;
                    if matches!(self.node(merged), Node::Bin(BinOp::Xor, _, _)) {
                        continue;
                    }
                    return if then_is_u {
                        self.ite(cond, merged, t)
                    } else {
                        self.ite(cond, t, merged)
                    }
                    .map(Some);
                }
            }
            BinOp::Or if width == Width::WORD => {
                let (shift_a, shift_b) = (self.as_shift(a)?, self.as_shift(b)?);
                if shift_a.is_some() || shift_b.is_some() {
                    let a = shift_a.unwrap_or(a);
                    let b = shift_b.unwrap_or(b);
                    return self.bin(BinOp::Or, a, b).map(Some);
                }
            }
            BinOp::Add if width == Width::WORD => {
                // `t + x * flag` is `ite(flag, t + x, t)` when `t + x` folds: Solar's branchless
                // `lo + (hi - lo) * c` for `c ? hi : lo`.
                for (t, product) in [(a, b), (b, a)] {
                    let Some(choice) = self.as_choice(product)? else {
                        continue;
                    };
                    let &Node::Ite(cond, then, other) = self.node(choice) else {
                        continue;
                    };
                    let (u, then_is_u) = if self.const_value(other) == Some(U256::ZERO) {
                        (then, true)
                    } else if self.const_value(then) == Some(U256::ZERO) {
                        (other, false)
                    } else {
                        continue;
                    };
                    // A sum that folded only into another choice, as `t` a multiple of the
                    // same flag does, would nest choices no simpler than the sum.
                    let merged = self.bin(BinOp::Add, t, u)?;
                    if matches!(
                        self.node(merged),
                        Node::Bin(BinOp::Add, _, _) | Node::Ite(_, _, _)
                    ) {
                        continue;
                    }
                    return if then_is_u {
                        self.ite(cond, merged, t)
                    } else {
                        self.ite(cond, t, merged)
                    }
                    .map(Some);
                }
                let shifted = |pool: &Self, id: ExprId| {
                    matches!(pool.node(id), &Node::Bin(BinOp::Shl | BinOp::Shr, k, _)
                        if pool.const_value(k).is_some())
                };
                if shifted(self, a) && shifted(self, b) {
                    let zeros = self.known_bits(a, KNOWN_BITS_DEPTH).zeros()
                        | self.known_bits(b, KNOWN_BITS_DEPTH).zeros();
                    if zeros == width.mask() {
                        return self.bin(BinOp::Or, a, b).map(Some);
                    }
                }
            }
            // A remainder by `2^k` is the low `k` bits, the form Solar writes it in.
            BinOp::Mod
                if let Some(m) = self.const_value(b)
                    && m.is_power_of_two() =>
            {
                let low = self.mk_const(m - U256::from(1u8), width);
                return self.bin(BinOp::And, a, low).map(Some);
            }
            // Sign extension from byte `n` reads only the low `n + 1` bytes, so a mask that
            // keeps them changes nothing: Solar masks an `int24` it then extends, solc
            // doesn't.
            BinOp::SignExtend
                if let Some(n) = self.const_value(a).and_then(|n| usize::try_from(n).ok())
                    && n < 31 =>
            {
                let read = U256::MAX >> (248 - 8 * n);
                let stripped = self.unmasked(b, read, UNMASK_DEPTH)?;
                if stripped != b {
                    return self.bin(BinOp::SignExtend, a, stripped).map(Some);
                }
            }
            BinOp::Or
            | BinOp::Add
            | BinOp::Mul
            | BinOp::And
            | BinOp::Div
            | BinOp::SDiv
            | BinOp::Mod
            | BinOp::SMod
            | BinOp::Exp
            | BinOp::Shl
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend => {}
        }
        Ok(None)
    }

    /// `x` with every mask that keeps all of `read` removed, through up to `depth` levels of
    /// choices: equal to `x` on the bits in `read`.
    fn unmasked(&mut self, x: ExprId, read: U256, depth: u8) -> Result<ExprId, SortError> {
        match *self.node(x) {
            Node::Bin(BinOp::And, p, q) => {
                for (mask, inner) in [(p, q), (q, p)] {
                    if self.const_value(mask).is_some_and(|m| m & read == read) {
                        return self.unmasked(inner, read, depth);
                    }
                }
                Ok(x)
            }
            Node::Ite(cond, then, other) if depth > 0 => {
                let then_kept = self.unmasked(then, read, depth - 1)?;
                let other_kept = self.unmasked(other, read, depth - 1)?;
                if (then_kept, other_kept) == (then, other) {
                    return Ok(x);
                }
                self.ite(cond, then_kept, other_kept)
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Bin(_, _, _)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::BvNot(_)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => Ok(x),
        }
    }

    /// A product with a flag, `x * ite(c, 1, 0)`, as the choice `ite(c, x, 0)` it equals;
    /// `None` for anything else.
    fn as_choice(&mut self, id: ExprId) -> Result<Option<ExprId>, SortError> {
        let &Node::Bin(BinOp::Mul, p, q) = self.node(id) else {
            return Ok(None);
        };
        let width = self.width_of(id)?;
        for (flag, x) in [(p, q), (q, p)] {
            let Some((cond, then, other)) = self.constant_arms(flag) else {
                continue;
            };
            let zero = self.mk_const(U256::ZERO, width);
            let one = U256::from(1u8);
            if (then, other) == (one, U256::ZERO) {
                return self.ite(cond, x, zero).map(Some);
            }
            if (then, other) == (U256::ZERO, one) {
                return self.ite(cond, zero, x).map(Some);
            }
        }
        Ok(None)
    }

    /// A word's product with or quotient by a power of two `2^k`, with `k` from 1, as the
    /// shift by `k` it equals; `None` for anything else.
    fn as_shift(&mut self, id: ExprId) -> Result<Option<ExprId>, SortError> {
        let (op, x, factor) = match *self.node(id) {
            Node::Bin(BinOp::Mul, p, q) => match (self.const_value(p), self.const_value(q)) {
                (Some(c), None) => (BinOp::Shl, q, c),
                (None, Some(c)) => (BinOp::Shl, p, c),
                (Some(_) | None, Some(_) | None) => return Ok(None),
            },
            Node::Bin(BinOp::Div, x, d) => match self.const_value(d) {
                Some(c) => (BinOp::Shr, x, c),
                None => return Ok(None),
            },
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Bin(_, _, _)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::BvNot(_)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => return Ok(None),
        };
        if !factor.is_power_of_two() || factor == U256::from(1u8) {
            return Ok(None);
        }
        let k = self.word(U256::from(factor.trailing_zeros()));
        self.bin(op, k, x).map(Some)
    }

    /// `a + b` or `a - b` rebuilt as a constant plus the terms left, when some term of one
    /// side cancels one of the other: a flash loan's balance, `(x - amount) + (amount + fee)`,
    /// is then `x + fee`, so states that differ only in the amount lent hold one value.
    /// `None` when nothing cancels, which keeps the form other folds look for. A sum whose
    /// walk visits more than [`MAX_SUM_TERMS`] nodes is left as it is.
    fn cancelled_sum(
        &mut self,
        op: BinOp,
        a: ExprId,
        b: ExprId,
        width: Width,
    ) -> Result<Option<ExprId>, SortError> {
        let mask = width.mask();
        let negated = |c: U256| c.wrapping_neg() & mask;
        let mut terms: Vec<(ExprId, U256)> = Vec::new();
        let mut constant = U256::ZERO;
        let mut sides = [(a, U256::from(1u8)), (b, U256::from(1u8))];
        if op == BinOp::Sub {
            sides[1].1 = negated(U256::from(1u8));
        }
        let mut seen_left = Vec::new();
        let mut cancelled = false;
        // Nodes visited, shared ones each time: `x + x` repeated would double them.
        let mut visited = 0;
        for (side, (root, sign)) in sides.into_iter().enumerate() {
            let mut stack = vec![(root, sign)];
            while let Some((id, coeff)) = stack.pop() {
                if let Some(value) = self.const_value(id) {
                    constant = constant.wrapping_add(value.wrapping_mul(coeff)) & mask;
                    continue;
                }
                if let Node::Bin(BinOp::Add, x, y) = *self.node(id) {
                    stack.push((x, coeff));
                    stack.push((y, coeff));
                } else if let Node::Bin(BinOp::Sub, x, y) = *self.node(id) {
                    stack.push((x, coeff));
                    stack.push((y, negated(coeff)));
                } else if let Some(term) = terms.iter_mut().find(|(t, _)| *t == id) {
                    term.1 = term.1.wrapping_add(coeff) & mask;
                    cancelled |= side == 1 && seen_left.contains(&id) && term.1.is_zero();
                } else {
                    terms.push((id, coeff));
                    if side == 0 {
                        seen_left.push(id);
                    }
                }
                visited += 1;
                if visited > MAX_SUM_TERMS {
                    return Ok(None);
                }
            }
        }
        if !cancelled {
            return Ok(None);
        }
        let mut sum: Option<ExprId> = None;
        for (term, coeff) in terms.into_iter().filter(|(_, coeff)| !coeff.is_zero()) {
            let (term, add) = if coeff == U256::from(1u8) {
                (term, true)
            } else if coeff == mask {
                (term, false)
            } else {
                let factor = self.mk_const(coeff, width);
                (self.bin(BinOp::Mul, factor, term)?, true)
            };
            sum = Some(match (sum, add) {
                (None, true) => term,
                (None, false) => {
                    let zero = self.mk_const(U256::ZERO, width);
                    self.bin(BinOp::Sub, zero, term)?
                }
                (Some(sum), true) => self.bin(BinOp::Add, sum, term)?,
                (Some(sum), false) => self.bin(BinOp::Sub, sum, term)?,
            });
        }
        let constant = self.mk_const(constant, width);
        Ok(Some(match sum {
            None => constant,
            Some(sum) => self.bin(BinOp::Add, sum, constant)?,
        }))
    }

    fn constant_arms(&self, id: ExprId) -> Option<(ExprId, U256, U256)> {
        let &Node::Ite(cond, then, other) = self.node(id) else {
            return None;
        };
        Some((cond, self.const_value(then)?, self.const_value(other)?))
    }

    /// `f` applied leaf by leaf where `a` and `b` are constants or choices among constants
    /// and at least one is a choice, with at most `VALUE_LEAVES` pairs of leaves: a merged
    /// word stays a choice among the values each side left, so `result * 2` and `result > 0`
    /// fold arm by arm, equal results share one arm and a test that holds on every arm is
    /// `true`. `None` for anything else.
    fn per_leaf(
        &mut self,
        a: ExprId,
        b: ExprId,
        f: &mut impl FnMut(&mut Self, ExprId, ExprId) -> Result<ExprId, SortError>,
    ) -> Result<Option<ExprId>, SortError> {
        if !matches!(self.node(a), Node::Ite(_, _, _))
            && !matches!(self.node(b), Node::Ite(_, _, _))
        {
            return Ok(None);
        }
        let Some(left) = self.leaf_count(a, VALUE_LEAVES) else {
            return Ok(None);
        };
        if self.leaf_count(b, VALUE_LEAVES / left).is_none() {
            return Ok(None);
        }
        self.leafwise(a, b, f).map(Some)
    }

    /// The comparison `f` of a word that chooses between two with one of the two, arm by arm:
    /// on that arm it is `f(x, x)`, a constant, so the term doesn't grow. Where the choice
    /// itself compares the two, as in `max(x, k) >= x`, the rest often folds with it.
    fn against_own_arm(
        &mut self,
        a: ExprId,
        b: ExprId,
        f: &mut impl FnMut(&mut Self, ExprId, ExprId) -> Result<ExprId, SortError>,
    ) -> Result<Option<ExprId>, SortError> {
        if self.sort(a) == Sort::Bool {
            return Ok(None);
        }
        let (cond, then, other) = match (self.node(a), self.node(b)) {
            (&Node::Ite(cond, then, other), _) if then == b || other == b => {
                (cond, (then, b), (other, b))
            }
            (_, &Node::Ite(cond, then, other)) if then == a || other == a => {
                (cond, (a, then), (a, other))
            }
            _ => return Ok(None),
        };
        let then = f(self, then.0, then.1)?;
        let other = f(self, other.0, other.1)?;
        self.choose(cond, then, other).map(Some)
    }

    /// Whether `id` is a word that is 1 where a condition holds and 0 elsewhere: a
    /// comparison turned into a word. Its products and sums stay as they are, as solc's
    /// overflow checks, the mulDiv lemmas and linear normal forms read them, and a
    /// comparison of two stays one term the branch checker takes by congruence.
    fn is_flag(&self, id: ExprId) -> bool {
        let (zero, one) = (U256::ZERO, U256::from(1u8));
        self.constant_arms(id).is_some_and(|(_, then, other)| {
            (then, other) == (one, zero) || (then, other) == (zero, one)
        })
    }

    fn two_flags(&self, a: ExprId, b: ExprId) -> bool {
        self.is_flag(a) && self.is_flag(b)
    }

    /// The leaves of a constant or a choice among constants, counted with repeats, if
    /// there are at most `budget`; `None` past it or for anything else.
    fn leaf_count(&self, id: ExprId, budget: usize) -> Option<usize> {
        if self.const_value(id).is_some() {
            return (budget > 0).then_some(1);
        }
        let &Node::Ite(_, then, other) = self.node(id) else {
            return None;
        };
        let left = self.leaf_count(then, budget)?;
        let right = self.leaf_count(other, budget - left)?;
        Some(left + right)
    }

    /// [`ExprPool::per_leaf`] past its checks: splits on `a`'s condition first, taking the
    /// same arm of `b` where `b` chooses on that condition too, so two words merged at one
    /// join pair their arms rather than every arm with every other.
    fn leafwise(
        &mut self,
        a: ExprId,
        b: ExprId,
        f: &mut impl FnMut(&mut Self, ExprId, ExprId) -> Result<ExprId, SortError>,
    ) -> Result<ExprId, SortError> {
        let (cond, then, other) = if let &Node::Ite(cond, then, other) = self.node(a) {
            let (b_then, b_other) = (self.arm(b, cond, true), self.arm(b, cond, false));
            (cond, (then, b_then), (other, b_other))
        } else if let &Node::Ite(cond, then, other) = self.node(b) {
            (cond, (a, then), (a, other))
        } else {
            return f(self, a, b);
        };
        let then = self.leafwise(then.0, then.1, f)?;
        let other = self.leafwise(other.0, other.1, f)?;
        self.choose(cond, then, other)
    }

    /// The arm a choice on `cond` takes where `cond` is `side`, through every such choice
    /// at the top of `id`.
    fn arm(&self, mut id: ExprId, cond: ExprId, side: bool) -> ExprId {
        while let &Node::Ite(c, then, other) = self.node(id)
            && c == cond
        {
            id = if side { then } else { other };
        }
        id
    }

    /// `ite(cond, then, other)` for arms built leaf by leaf: a choice with a constant flag
    /// arm is the `and` or `or` it means, and a choice whose arm chooses between the other
    /// arm and a value is one choice on both conditions, so a test over a merged word
    /// becomes a Bool the path's bounds read, and a tree with a repeated leaf stays flat.
    fn choose(&mut self, cond: ExprId, then: ExprId, other: ExprId) -> Result<ExprId, SortError> {
        match (self.bool_value(then), self.bool_value(other)) {
            (Some(true), None) => return self.or(cond, other),
            (Some(false), None) => {
                let not_cond = self.not(cond)?;
                return self.and(not_cond, other);
            }
            (None, Some(true)) => {
                let not_cond = self.not(cond)?;
                return self.or(not_cond, then);
            }
            (None, Some(false)) => return self.and(cond, then),
            (None, None) if self.sort(then) == Sort::Bool => {
                // `ite(c, t, !t)` is `c == t`; otherwise both arms under their condition.
                if self.is_negation_of(then, other) {
                    return self.eq(cond, then);
                }
                let not_cond = self.not(cond)?;
                let (then, other) = (self.and(cond, then)?, self.and(not_cond, other)?);
                return self.or(then, other);
            }
            (Some(_), Some(_)) | (None, None) => {}
        }
        if let &Node::Ite(inner, x, y) = self.node(then) {
            if y == other {
                let both = self.and(cond, inner)?;
                return self.ite(both, x, other);
            }
            if x == other {
                let not_inner = self.not(inner)?;
                let both = self.and(cond, not_inner)?;
                return self.ite(both, y, other);
            }
        }
        if let &Node::Ite(inner, x, y) = self.node(other) {
            if x == then {
                let either = self.or(cond, inner)?;
                return self.ite(either, then, y);
            }
            if y == then {
                let not_inner = self.not(inner)?;
                let either = self.or(cond, not_inner)?;
                return self.ite(either, then, x);
            }
        }
        self.ite(cond, then, other)
    }

    /// `EXP` in operations the solvers take exactly, where there are some, so a model needn't
    /// fail its replay: a known exponent by repeated squaring, and a power-of-two base,
    /// as solc's packed storage indexes by `256 ** offset`, as a shift. Another known base
    /// goes to [`ExprPool::power_table`]. Any other `EXP` stays one node, which the printer
    /// leaves uninterpreted. Exponents 0 and 1, and base 1, are folded before this.
    fn exact_power(&mut self, base: ExprId, exponent: ExprId) -> Result<Option<ExprId>, SortError> {
        if let Some(n) = self.const_value(exponent) {
            let mut power = None;
            let mut square = base;
            for bit in 0..n.bit_len() {
                if n.bit(bit) {
                    power = Some(match power {
                        Some(power) => self.bin(BinOp::Mul, power, square)?,
                        None => square,
                    });
                }
                if bit + 1 < n.bit_len() {
                    square = self.bin(BinOp::Mul, square, square)?;
                }
            }
            return Ok(power);
        }
        let Some(value) = self.const_value(base) else {
            return Ok(None);
        };
        if !value.is_power_of_two() {
            return self.power_table(value, exponent);
        }
        // (2^k)^e is 2^(k * e), which wraps to 0 once k * e reaches 256.
        let k = value.trailing_zeros();
        let limit = self.word(U256::from(256usize.div_ceil(k)));
        let in_range = self.ult(exponent, limit)?;
        let k = self.word(U256::from(k));
        let shift = self.bin(BinOp::Mul, exponent, k)?;
        let one = self.word(U256::from(1u8));
        let shifted = self.bin(BinOp::Shl, shift, one)?;
        let zero = self.word(U256::ZERO);
        Ok(Some(self.ite(in_range, shifted, zero)?))
    }

    /// `base ** exponent` for a known `base` as a table of its powers, one per exponent the
    /// bound allows, below the first that wraps the power to 0: `2^k * m` with `m` odd reaches 0
    /// at exponent `ceil(256 / k)`, so an even base, `10 ** decimals` say, needs no bound on
    /// the exponent. An odd base needs one under [`POWER_TABLE`], or the `EXP` stays one node.
    /// On `10 ** e` with `e` a byte, a table took each solver under 1 s where a product over the
    /// exponent's bits took cvc5 up to 50 s.
    fn power_table(&mut self, base: U256, exponent: ExprId) -> Result<Option<ExprId>, SortError> {
        let zeros = base.trailing_zeros();
        let wraps_at = (zeros > 0).then(|| 256usize.div_ceil(zeros));
        let bounded = usize::try_from(self.upper_bound(exponent))
            .ok()
            .and_then(|bound| bound.checked_add(1))
            .filter(|&entries| entries <= POWER_TABLE);
        let Some(entries) = wraps_at.into_iter().chain(bounded).min() else {
            return Ok(None);
        };
        let mut powers = Vec::with_capacity(entries);
        let mut power = U256::from(1u8);
        for _ in 0..entries {
            powers.push(power);
            power = power.wrapping_mul(base);
        }
        // Past the table the power is 0, or the bound rules the exponent out.
        let mut table = self.word(U256::ZERO);
        for (i, &power) in powers.iter().enumerate().rev() {
            let at = self.word(U256::from(i));
            let here = self.eq(exponent, at)?;
            let power = self.word(power);
            table = self.ite(here, power, table)?;
        }
        Ok(Some(table))
    }

    /// `(p * q) / p` is `q`, or 0 when `p` is 0, if the bounds show the product can't wrap:
    /// solc's checked multiplication divides back to test for overflow, and fixed-point
    /// math divides by the scale it multiplied by.
    fn quotient_of_product(
        &mut self,
        a: ExprId,
        b: ExprId,
        width: Width,
    ) -> Result<Option<ExprId>, SortError> {
        let &Node::Bin(BinOp::Mul, p, q) = self.node(a) else {
            return Ok(None);
        };
        let other = if b == p {
            q
        } else if b == q {
            p
        } else {
            return Ok(None);
        };
        // DIV is on words only, so the product fits if it fits in a U256.
        if self
            .upper_bound(p)
            .checked_mul(self.upper_bound(q))
            .is_none()
        {
            return Ok(None);
        }
        let zero = self.mk_const(U256::ZERO, width);
        let by_zero = self.eq(b, zero)?;
        self.ite(by_zero, zero, other).map(Some)
    }

    fn simplify_bin(&self, op: BinOp, a: ExprId, b: ExprId, width: Width) -> Option<Folded> {
        let (ca, cb) = (self.const_value(a), self.const_value(b));
        if let (Some(x), Some(y)) = (ca, cb) {
            return Some(Folded::Const(evm::bin(op, x, y, width)));
        }
        if op == BinOp::Sub {
            // Offsets from one base, like two fields past a symbolic free memory pointer.
            let (base_a, offset_a) = self.base_and_offset(a);
            let (base_b, offset_b) = self.base_and_offset(b);
            if base_a == base_b {
                return Some(Folded::Const(
                    offset_a.wrapping_sub(offset_b) & width.mask(),
                ));
            }
        }
        let zero = Some(U256::ZERO);
        let one = Some(U256::from(1u8));
        let ones = Some(width.mask());
        let at_least = |c: Option<U256>, n: u16| c.is_some_and(|c| c >= U256::from(n));
        let rule = match op {
            BinOp::Add | BinOp::Shl | BinOp::Shr | BinOp::Sar if ca == zero => Folded::Expr(b),
            BinOp::Add | BinOp::Sub | BinOp::Xor | BinOp::Or if cb == zero => Folded::Expr(a),
            BinOp::Xor if a == b => Folded::Const(U256::ZERO),
            BinOp::Mul | BinOp::And if ca == zero || cb == zero => Folded::Const(U256::ZERO),
            BinOp::Mul if ca == one => Folded::Expr(b),
            BinOp::Mul | BinOp::Div | BinOp::SDiv if cb == one => Folded::Expr(a),
            BinOp::And if ca == ones => Folded::Expr(b),
            BinOp::And if cb == ones => Folded::Expr(a),
            // A mask of low bits that `a` already fits in, as solc masks a `uint128` it
            // has zero-extended.
            BinOp::And
                if cb.is_some_and(|m| {
                    m & m.wrapping_add(U256::from(1u8)) == U256::ZERO && self.upper_bound(a) <= m
                }) =>
            {
                Folded::Expr(a)
            }
            BinOp::And
                if ca.is_some_and(|m| {
                    m & m.wrapping_add(U256::from(1u8)) == U256::ZERO && self.upper_bound(b) <= m
                }) =>
            {
                Folded::Expr(b)
            }
            BinOp::And | BinOp::Or if a == b => Folded::Expr(a),
            BinOp::Or | BinOp::Xor if ca == zero => Folded::Expr(b),
            BinOp::Or if ca == ones || cb == ones => Folded::Const(width.mask()),
            BinOp::Div | BinOp::SDiv | BinOp::Mod | BinOp::SMod if ca == zero || cb == zero => {
                Folded::Const(U256::ZERO)
            }
            BinOp::Mod if cb == one => Folded::Const(U256::ZERO),
            BinOp::Mod | BinOp::SMod if a == b => Folded::Const(U256::ZERO),
            BinOp::Exp if cb == zero || ca == one => Folded::Const(U256::from(1u8)),
            BinOp::Exp if cb == one => Folded::Expr(a),
            BinOp::Shl | BinOp::Shr if at_least(ca, 256) => Folded::Const(U256::ZERO),
            BinOp::Shl | BinOp::Shr | BinOp::Sar | BinOp::Byte if cb == zero => {
                Folded::Const(U256::ZERO)
            }
            BinOp::Byte if at_least(ca, 32) => Folded::Const(U256::ZERO),
            BinOp::SignExtend if at_least(ca, 31) => Folded::Expr(b),
            // Sign-extending again from the same byte or a higher one changes nothing, as
            // when solc's ABI decoder and a cast each extend an `int24`: left alone, each
            // call tests its bits on a different term, which no path fact connects.
            BinOp::SignExtend
                if let &Node::Bin(BinOp::SignExtend, inner_byte, _) = self.node(b)
                    && let (Some(outer), Some(inner)) = (ca, self.const_value(inner_byte))
                    && outer >= inner =>
            {
                Folded::Expr(b)
            }
            // Masking, merging and shifting by constants can leave every bit known, as
            // in solc's length of a short `bytes` whose data is symbolic.
            BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::Shr => {
                let known = self.known_bin(op, a, b, width, KNOWN_BITS_DEPTH);
                return (known.mask == width.mask()).then_some(Folded::Const(known.value));
            }
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::SDiv
            | BinOp::Mod
            | BinOp::SMod
            | BinOp::Exp
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend => return None,
        };
        Some(rule)
    }

    /// `id` as `base + offset` with a constant offset, every constant term peeled:
    /// `(x + 5) + 3` is `(x, 8)`, and anything else is itself plus 0. The offset wraps at
    /// 2^256; callers mask it to their width.
    fn base_and_offset(&self, id: ExprId) -> (ExprId, U256) {
        let (mut base, mut offset) = (id, U256::ZERO);
        while let Node::Bin(BinOp::Add, a, b) = *self.node(base) {
            let (next, term) = if let Some(term) = self.const_value(a) {
                (b, term)
            } else if let Some(term) = self.const_value(b) {
                (a, term)
            } else {
                break;
            };
            base = next;
            offset = offset.wrapping_add(term);
        }
        (base, offset)
    }

    pub fn addmod(&mut self, a: ExprId, b: ExprId, n: ExprId) -> Result<ExprId, SortError> {
        self.word_of(a)?;
        self.word_of(b)?;
        self.word_of(n)?;
        let (ca, cb, cn) = (
            self.const_value(a),
            self.const_value(b),
            self.const_value(n),
        );
        if let (Some(x), Some(y), Some(m)) = (ca, cb, cn) {
            return Ok(self.word(evm::addmod(x, y, m)));
        }
        if cn.is_some_and(|m| m <= U256::from(1u8)) {
            return Ok(self.word(U256::ZERO));
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::AddMod(a, b, n), Sort::BitVec(Width::WORD)))
    }

    pub fn mulmod(&mut self, a: ExprId, b: ExprId, n: ExprId) -> Result<ExprId, SortError> {
        self.word_of(a)?;
        self.word_of(b)?;
        self.word_of(n)?;
        let (ca, cb, cn) = (
            self.const_value(a),
            self.const_value(b),
            self.const_value(n),
        );
        if let (Some(x), Some(y), Some(m)) = (ca, cb, cn) {
            return Ok(self.word(evm::mulmod(x, y, m)));
        }
        if cn.is_some_and(|m| m <= U256::from(1u8))
            || ca == Some(U256::ZERO)
            || cb == Some(U256::ZERO)
        {
            return Ok(self.word(U256::ZERO));
        }
        // Modulo 2^k, with k at most 256, the full product's remainder is its low k bits,
        // which the wrapped product has too: Solady's `fullMulDiv` by 2^128 takes it this
        // way, and left as a 512-bit product it hides that the low bits are the product's.
        if let Some(m) = cn.filter(|m| m.is_power_of_two()) {
            let product = self.bin(BinOp::Mul, a, b)?;
            let low = self.word(m - U256::from(1u8));
            return self.bin(BinOp::And, product, low);
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::MulMod(a, b, n), Sort::BitVec(Width::WORD)))
    }

    /// See [`Node::MulHigh`].
    pub fn mul_high(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        self.word_of(a)?;
        self.word_of(b)?;
        let (ca, cb) = (self.const_value(a), self.const_value(b));
        if let (Some(x), Some(y)) = (ca, cb) {
            return Ok(self.word(evm::mul_high(x, y)));
        }
        // A factor below 2 keeps the product within the low word, and so do two factors
        // whose lengths add up to at most a word, such as an 80-bit amount times `1e18`.
        if ca.is_some_and(|x| x <= U256::from(1u8))
            || cb.is_some_and(|y| y <= U256::from(1u8))
            || self.length_bound(a) + self.length_bound(b) <= 256
        {
            return Ok(self.word(U256::ZERO));
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::MulHigh(a, b), Sort::BitVec(Width::WORD)))
    }

    /// An upper bound on the bit length of the bitvector `id`'s value, read from its
    /// structure [`LENGTH_DEPTH`] levels down: a constant's length, a zero extension's argument,
    /// an extract's width, a product's lengths added, a quotient's dividend, a remainder's
    /// divisor, an `AND`'s shorter side, the longer side of an `OR`, an `XOR` or a choice, and a
    /// right shift's operand less the shift.
    pub(crate) fn length_bound(&self, id: ExprId) -> u16 {
        self.length_bound_to(id, LENGTH_DEPTH)
    }

    /// [`Self::length_bound`] reading `depth` levels down.
    fn length_bound_to(&self, id: ExprId, depth: u8) -> u16 {
        let own = match self.sort(id) {
            Sort::BitVec(width) => width.bits(),
            Sort::Bool | Sort::Array { .. } => return 256,
        };
        if let Some(value) = self.const_value(id) {
            return u16::try_from(value.bit_len()).unwrap_or(own);
        }
        let Some(depth) = depth.checked_sub(1) else {
            return own;
        };
        let bound = |arg: ExprId| self.length_bound_to(arg, depth);
        let found = match *self.node(id) {
            Node::ZeroExtend { by: _, arg } => bound(arg),
            Node::Extract { hi, lo, arg: _ } => hi - lo + 1,
            Node::Ite(_, a, b) => bound(a).max(bound(b)),
            Node::Bin(op, a, b) => match op {
                BinOp::Mul => bound(a).saturating_add(bound(b)),
                BinOp::Div => bound(a),
                BinOp::Mod => bound(b),
                BinOp::And => bound(a).min(bound(b)),
                BinOp::Or | BinOp::Xor => bound(a).max(bound(b)),
                // The shift amount comes first.
                BinOp::Shr => match self.const_value(a).and_then(|k| u16::try_from(k).ok()) {
                    Some(k) => bound(b).saturating_sub(k),
                    None => bound(b),
                },
                BinOp::Add
                | BinOp::Sub
                | BinOp::SDiv
                | BinOp::SMod
                | BinOp::Exp
                | BinOp::Shl
                | BinOp::Sar
                | BinOp::Byte
                | BinOp::SignExtend => own,
            },
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => own,
        };
        found.min(own)
    }

    /// See [`Node::MulDiv`].
    pub fn mul_div(&mut self, a: ExprId, b: ExprId, d: ExprId) -> Result<ExprId, SortError> {
        self.word_of(a)?;
        self.word_of(b)?;
        self.word_of(d)?;
        let (ca, cb, cd) = (
            self.const_value(a),
            self.const_value(b),
            self.const_value(d),
        );
        if let (Some(x), Some(y), Some(m)) = (ca, cb, cd) {
            return Ok(self.word(evm::mul_div(x, y, m)));
        }
        if cd == Some(U256::ZERO) || ca == Some(U256::ZERO) || cb == Some(U256::ZERO) {
            return Ok(self.word(U256::ZERO));
        }
        if cd == Some(U256::from(1u8)) {
            return self.bin(BinOp::Mul, a, b);
        }
        let (a, b) = ordered(a, b);
        Ok(self.intern(Node::MulDiv(a, b, d), Sort::BitVec(Width::WORD)))
    }

    pub fn concat(&mut self, hi: ExprId, lo: ExprId) -> Result<ExprId, SortError> {
        let (wh, wl) = (self.width_of(hi)?, self.width_of(lo)?);
        let bits = u32::from(wh.bits()) + u32::from(wl.bits());
        let width = u16::try_from(bits)
            .ok()
            .and_then(Width::new)
            .ok_or(SortError::Width { bits })?;
        if let (Some(x), Some(y)) = (self.const_value(hi), self.const_value(lo)) {
            return Ok(self.mk_const(evm::concat(x, y, wl), width));
        }
        // Zeros on top are a zero-extension, and stay outermost.
        if self.const_value(hi) == Some(U256::ZERO) {
            return self.zero_extend(wh.bits(), lo);
        }
        if let &Node::ZeroExtend { by, arg } = self.node(hi) {
            // Recurses on a narrower first argument, so at most once per bit of width.
            let inner = self.concat(arg, lo)?;
            return self.zero_extend(by, inner);
        }
        // Adjacent slices of one value join back into one slice, so a word that memory
        // stored byte by byte reads back as itself.
        if let Some(joined) = self.join_slices(hi, lo)? {
            return Ok(joined);
        }
        // Zero bytes appended one at a time, as memory reads a word whose low bytes are
        // zero, become one run of zeros, which shifts and masks can then see whole.
        if self.const_value(lo) == Some(U256::ZERO)
            && let &Node::Concat(upper, middle) = self.node(hi)
            && self.const_value(middle) == Some(U256::ZERO)
        {
            let zeros = self.bv_const(U256::ZERO, self.width_of(middle)?)?;
            let zeros = self.concat(zeros, lo)?;
            return self.concat(upper, zeros);
        }
        if let &Node::Concat(upper, middle) = self.node(hi)
            && let Some(joined) = self.join_slices(middle, lo)?
        {
            // Recurses on a narrower first argument, so at most once per bit of width.
            return self.concat(upper, joined);
        }
        Ok(self.intern(Node::Concat(hi, lo), Sort::BitVec(width)))
    }

    /// `hi` and `lo` as one slice, if they are adjacent slices of one value.
    fn join_slices(&mut self, hi: ExprId, lo: ExprId) -> Result<Option<ExprId>, SortError> {
        if let (
            &Node::Extract {
                hi: top,
                lo: upper_lo,
                arg: upper,
            },
            &Node::Extract {
                hi: lower_hi,
                lo: bottom,
                arg: lower,
            },
        ) = (self.node(hi), self.node(lo))
            && upper == lower
            && upper_lo == lower_hi + 1
        {
            return self.extract(top, bottom, upper).map(Some);
        }
        Ok(None)
    }

    /// Bits `hi` down to `lo` of `arg`, inclusive.
    pub fn extract(&mut self, hi: u16, lo: u16, arg: ExprId) -> Result<ExprId, SortError> {
        let width = self.width_of(arg)?;
        if hi < lo || hi >= width.bits() {
            return Err(SortError::Extract { hi, lo, width });
        }
        let result = Width::new(hi - lo + 1).ok_or(SortError::Extract { hi, lo, width })?;
        let (mut hi, mut lo, mut arg) = (hi, lo, arg);
        // Narrow through extracts, concats and zero-extensions that contain the range.
        loop {
            match *self.node(arg) {
                Node::Extract {
                    hi: _,
                    lo: inner_lo,
                    arg: inner,
                } => {
                    (hi, lo, arg) = (hi + inner_lo, lo + inner_lo, inner);
                    continue;
                }
                Node::Concat(upper, lower) => {
                    let lower_bits = self.width_of(lower)?.bits();
                    if hi < lower_bits {
                        arg = lower;
                        continue;
                    }
                    if lo >= lower_bits {
                        (hi, lo, arg) = (hi - lower_bits, lo - lower_bits, upper);
                        continue;
                    }
                }
                Node::ZeroExtend { by: _, arg: inner } => {
                    let inner_bits = self.width_of(inner)?.bits();
                    if hi < inner_bits {
                        arg = inner;
                        continue;
                    }
                    if lo >= inner_bits {
                        return Ok(self.mk_const(U256::ZERO, result));
                    }
                }
                // Masking and merging: solc writes a selector into memory as
                // `or(and(old, mask), selector)` over a symbolic word, whose top bytes are
                // then known.
                Node::Bin(BinOp::Or, a, b) => {
                    if self.zero_in(a, hi, lo, KNOWN_ZERO_DEPTH) {
                        arg = b;
                        continue;
                    }
                    if self.zero_in(b, hi, lo, KNOWN_ZERO_DEPTH) {
                        arg = a;
                        continue;
                    }
                }
                // A mask that keeps every bit read of a word joined from parts: solc's
                // `abi.encodeCall` packs a word four bytes past a word boundary through
                // `and(x, 2^224 - 1)`, and without this the word read back is another
                // expression than the one written. Any other masked word is read whole, to
                // join back into itself.
                Node::Bin(BinOp::And, a, b) if let Some(kept) = self.kept_by_mask(a, b, hi, lo) => {
                    arg = kept;
                    continue;
                }
                Node::Bool(_)
                | Node::Const { value: _, width: _ }
                | Node::Var(_)
                | Node::Not(_)
                | Node::And(_, _)
                | Node::Or(_, _)
                | Node::Ite(_, _, _)
                | Node::Eq(_, _)
                | Node::Ult(_, _)
                | Node::Slt(_, _)
                | Node::BvNot(_)
                | Node::Clz(_)
                | Node::Bin(_, _, _)
                | Node::AddMod(_, _, _)
                | Node::MulMod(_, _, _)
                | Node::MulHigh(_, _)
                | Node::MulDiv(_, _, _)
                | Node::ConstArray { index: _, value: _ }
                | Node::Select { array: _, index: _ }
                | Node::Store {
                    array: _,
                    index: _,
                    value: _,
                }
                | Node::Apply { fun: _, args: _ } => {}
            }
            break;
        }
        if lo == 0 && Sort::BitVec(result) == self.sort(arg) {
            return Ok(arg);
        }
        if let Some(x) = self.const_value(arg) {
            return Ok(self.mk_const(evm::extract(x, hi, lo), result));
        }
        if self.zero_in(arg, hi, lo, KNOWN_ZERO_DEPTH) {
            return Ok(self.mk_const(U256::ZERO, result));
        }
        Ok(self.intern(Node::Extract { hi, lo, arg }, Sort::BitVec(result)))
    }

    /// The operand of `a & b` that the other, a constant, leaves as it is in bits `hi` down to
    /// `lo`, if it is a word joined from parts.
    fn kept_by_mask(&self, a: ExprId, b: ExprId, hi: u16, lo: u16) -> Option<ExprId> {
        let ones = Width::new(hi - lo + 1)?.mask();
        [(a, b), (b, a)].into_iter().find_map(|(mask, kept)| {
            let mask = self.const_value(mask)?;
            let joined = matches!(self.node(kept), Node::Concat(_, _));
            (joined && evm::extract(mask, hi, lo) == ones).then_some(kept)
        })
    }

    /// Whether bits `hi` down to `lo` of `id` are known to be zero, from the bounded look
    /// down the term that `extract` folds with.
    pub fn known_zero(&self, id: ExprId, hi: u16, lo: u16) -> bool {
        self.zero_in(id, hi, lo, KNOWN_ZERO_DEPTH)
    }

    /// Whether bits `hi` down to `lo` of `id` are known to be zero, looking at most `depth`
    /// nodes down. Bounded, not a traversal: it can't overflow the stack on deep terms.
    fn zero_in(&self, id: ExprId, hi: u16, lo: u16, depth: u8) -> bool {
        let below =
            |pool: &Self, inner: ExprId| depth > 0 && pool.zero_in(inner, hi, lo, depth - 1);
        match *self.node(id) {
            Node::Const { value, width: _ } => evm::extract(self.constant(value), hi, lo).is_zero(),
            Node::ZeroExtend { by: _, arg } => self
                .width_of(arg)
                .is_ok_and(|inner| lo >= inner.bits() || below(self, arg)),
            Node::Concat(upper, lower) => self.width_of(lower).is_ok_and(|lower_width| {
                let lower_bits = lower_width.bits();
                if hi < lower_bits {
                    below(self, lower)
                } else if lo >= lower_bits {
                    depth > 0 && self.zero_in(upper, hi - lower_bits, lo - lower_bits, depth - 1)
                } else {
                    depth > 0
                        && self.zero_in(upper, hi - lower_bits, 0, depth - 1)
                        && self.zero_in(lower, lower_bits - 1, lo, depth - 1)
                }
            }),
            // A shift by a constant clears the bits it shifts in.
            Node::Bin(BinOp::Shl, shift, _) => self
                .const_value(shift)
                .is_some_and(|shift| shift > U256::from(hi)),
            Node::Bin(BinOp::Shr, shift, value) => self.width_of(value).is_ok_and(|width| {
                self.const_value(shift)
                    .is_some_and(|shift| shift >= U256::from(width.bits() - lo))
            }),
            Node::Extract {
                hi: _,
                lo: inner_lo,
                arg,
            } => depth > 0 && self.zero_in(arg, hi + inner_lo, lo + inner_lo, depth - 1),
            Node::Bin(BinOp::And, a, b) => below(self, a) || below(self, b),
            Node::Bin(BinOp::Or, a, b) => below(self, a) && below(self, b),
            Node::Bool(_)
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => false,
        }
    }

    /// The bits of `id` known from constants under masks, merges, shifts by constants,
    /// slices and extensions, looking at most `depth` nodes down. Bounded, not a
    /// traversal: it can't overflow the stack on deep terms.
    fn known_bits(&self, id: ExprId, depth: u8) -> Known {
        let Ok(width) = self.width_of(id) else {
            return Known::NOTHING;
        };
        if let Some(value) = self.const_value(id) {
            return Known {
                mask: width.mask(),
                value,
            };
        }
        let Some(depth) = depth.checked_sub(1) else {
            return Known::NOTHING;
        };
        match *self.node(id) {
            Node::Bin(op, a, b) => self.known_bin(op, a, b, width, depth),
            Node::Concat(upper, lower) => {
                let Ok(lower_width) = self.width_of(lower) else {
                    return Known::NOTHING;
                };
                let shift = usize::from(lower_width.bits());
                let (upper, lower) = (self.known_bits(upper, depth), self.known_bits(lower, depth));
                Known {
                    mask: (upper.mask << shift) | lower.mask,
                    value: (upper.value << shift) | lower.value,
                }
            }
            Node::ZeroExtend { by: _, arg } => {
                let Ok(inner) = self.width_of(arg) else {
                    return Known::NOTHING;
                };
                let known = self.known_bits(arg, depth);
                Known {
                    mask: known.mask | (width.mask() ^ inner.mask()),
                    value: known.value,
                }
            }
            Node::Extract { hi: _, lo, arg } => {
                let known = self.known_bits(arg, depth);
                let lo = usize::from(lo);
                Known {
                    mask: (known.mask >> lo) & width.mask(),
                    value: (known.value >> lo) & width.mask(),
                }
            }
            Node::BvNot(arg) => {
                let known = self.known_bits(arg, depth);
                Known {
                    mask: known.mask,
                    value: known.zeros(),
                }
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => Known::NOTHING,
        }
    }

    /// The known bits of `op` on `a` and `b`, of `width`, from theirs `depth` nodes down.
    fn known_bin(&self, op: BinOp, a: ExprId, b: ExprId, width: Width, depth: u8) -> Known {
        match op {
            BinOp::And | BinOp::Or | BinOp::Xor => {
                let (x, y) = (self.known_bits(a, depth), self.known_bits(b, depth));
                let both = x.mask & y.mask;
                let (ones, zeros) = if op == BinOp::And {
                    (x.ones() & y.ones(), x.zeros() | y.zeros())
                } else if op == BinOp::Or {
                    (x.ones() | y.ones(), x.zeros() & y.zeros())
                } else {
                    ((x.value ^ y.value) & both, !(x.value ^ y.value) & both)
                };
                Known {
                    mask: ones | zeros,
                    value: ones,
                }
            }
            // The shift comes first, as on the EVM stack.
            BinOp::Shl | BinOp::Shr => {
                let Some(shift) = self.const_value(a) else {
                    return Known::NOTHING;
                };
                let Some(shift) = usize::try_from(shift)
                    .ok()
                    .filter(|&shift| shift < usize::from(width.bits()))
                else {
                    return Known {
                        mask: width.mask(),
                        value: U256::ZERO,
                    };
                };
                let known = self.known_bits(b, depth);
                // The bits shifted in are zeros.
                let (mask, value) = if op == BinOp::Shl {
                    let shifted_in = (U256::from(1u8) << shift) - U256::from(1u8);
                    ((known.mask << shift) | shifted_in, known.value << shift)
                } else {
                    let shifted_in = width.mask() ^ (width.mask() >> shift);
                    ((known.mask >> shift) | shifted_in, known.value >> shift)
                };
                Known {
                    mask: mask & width.mask(),
                    value: value & width.mask(),
                }
            }
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::SDiv
            | BinOp::Mod
            | BinOp::SMod
            | BinOp::Exp
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend => Known::NOTHING,
        }
    }

    pub fn zero_extend(&mut self, by: u16, arg: ExprId) -> Result<ExprId, SortError> {
        let width = self.width_of(arg)?;
        if by == 0 {
            return Ok(arg);
        }
        let bits = u32::from(width.bits()) + u32::from(by);
        let result = u16::try_from(bits)
            .ok()
            .and_then(Width::new)
            .ok_or(SortError::Width { bits })?;
        if let Some(x) = self.const_value(arg) {
            return Ok(self.mk_const(x, result));
        }
        // The low bits of a value whose high bits are known zero, extended back to its
        // width, are the value: a masked word that memory stored byte by byte reads back
        // as itself.
        if let &Node::Extract {
            hi,
            lo: 0,
            arg: inner,
        } = self.node(arg)
            && self.width_of(inner)? == result
            && self.zero_in(inner, result.bits() - 1, hi + 1, KNOWN_ZERO_DEPTH)
        {
            return Ok(inner);
        }
        Ok(self.intern(Node::ZeroExtend { by, arg }, Sort::BitVec(result)))
    }

    pub fn const_array(&mut self, index: Width, value: ExprId) -> Result<ExprId, SortError> {
        let value_width = self.width_of(value)?;
        Ok(self.intern(
            Node::ConstArray { index, value },
            Sort::Array {
                index,
                value: value_width,
            },
        ))
    }

    /// Reads `array` at `index`, skipping stores whose index is provably different.
    pub fn select(&mut self, array: ExprId, index: ExprId) -> Result<ExprId, SortError> {
        let (index_width, value_width) = self.array_of(array)?;
        let found = self.width_of(index)?;
        if found != index_width {
            return Err(SortError::Mismatch {
                left: Sort::BitVec(index_width),
                right: Sort::BitVec(found),
            });
        }
        let target = self.const_value(index);
        let mut current = array;
        loop {
            match self.node(current) {
                Node::ConstArray { index: _, value } => return Ok(*value),
                Node::Store {
                    array: older,
                    index: stored,
                    value,
                } => {
                    if *stored == index {
                        return Ok(*value);
                    }
                    // A created address is no constant, as for `eq`.
                    let apart = match (target, self.const_value(*stored)) {
                        (Some(target), Some(stored)) => target != stored,
                        (None, Some(_)) => self.created_hash.contains_key(&index),
                        (Some(_) | None, None) => false,
                    };
                    if apart {
                        current = *older;
                        continue;
                    }
                }
                Node::Bool(_)
                | Node::Const { value: _, width: _ }
                | Node::Var(_)
                | Node::Not(_)
                | Node::And(_, _)
                | Node::Or(_, _)
                | Node::Ite(_, _, _)
                | Node::Eq(_, _)
                | Node::Ult(_, _)
                | Node::Slt(_, _)
                | Node::BvNot(_)
                | Node::Clz(_)
                | Node::Bin(_, _, _)
                | Node::AddMod(_, _, _)
                | Node::MulMod(_, _, _)
                | Node::MulHigh(_, _)
                | Node::MulDiv(_, _, _)
                | Node::Concat(_, _)
                | Node::Extract {
                    hi: _,
                    lo: _,
                    arg: _,
                }
                | Node::ZeroExtend { by: _, arg: _ }
                | Node::Select { array: _, index: _ }
                | Node::Apply { fun: _, args: _ } => {}
            }
            break;
        }
        Ok(self.intern(
            Node::Select {
                array: current,
                index,
            },
            Sort::BitVec(value_width),
        ))
    }

    pub fn store(
        &mut self,
        array: ExprId,
        index: ExprId,
        value: ExprId,
    ) -> Result<ExprId, SortError> {
        let (index_width, value_width) = self.array_of(array)?;
        let (found_index, found_value) = (self.width_of(index)?, self.width_of(value)?);
        if found_index != index_width || found_value != value_width {
            return Err(SortError::Mismatch {
                left: self.sort(array),
                right: Sort::Array {
                    index: found_index,
                    value: found_value,
                },
            });
        }
        let base = if let Node::Store {
            array: older,
            index: stored,
            value: _,
        } = self.node(array)
            && *stored == index
        {
            *older
        } else {
            array
        };
        let sort = self.sort(array);
        Ok(self.intern(
            Node::Store {
                array: base,
                index,
                value,
            },
            sort,
        ))
    }

    /// Every expression reachable from `root`, in ascending ID order: children before
    /// parents. Shared subterms appear once, so a DAG is walked in linear time.
    pub fn reachable(&self, root: ExprId) -> Vec<ExprId> {
        self.reachable_all(&[root])
    }

    /// Every node reachable from any of `roots`, each once, in ascending ID order.
    pub fn reachable_all(&self, roots: &[ExprId]) -> Vec<ExprId> {
        let mut seen = Visited::take(self.nodes.len());
        let mut stack = std::mem::take(&mut seen.stack);
        stack.extend_from_slice(roots);
        while let Some(id) = stack.pop() {
            if seen.insert(id.index()) {
                self.for_each_child(id, |child| {
                    if !seen.contains(child.index()) {
                        stack.push(child);
                    }
                });
            }
        }
        seen.stack = stack;
        seen.ascending(ExprId::at)
    }

    /// The nodes reachable from `roots` whose variable bits meet `mask`, in ascending ID
    /// order: the walk doesn't descend into a node whose bits miss `mask`, since nothing
    /// below it can either.
    pub(crate) fn reachable_meeting(&self, roots: &[ExprId], mask: u64) -> Vec<ExprId> {
        let mut seen = Visited::take(self.nodes.len());
        let mut stack = std::mem::take(&mut seen.stack);
        stack.extend(
            roots
                .iter()
                .copied()
                .filter(|&root| self.var_bits(root) & mask != 0),
        );
        while let Some(id) = stack.pop() {
            if seen.insert(id.index()) {
                self.for_each_child(id, |child| {
                    if self.var_bits(child) & mask != 0 && !seen.contains(child.index()) {
                        stack.push(child);
                    }
                });
            }
        }
        seen.stack = stack;
        seen.ascending(ExprId::at)
    }

    /// The variables `root` depends on, in ascending ID order.
    pub fn free_vars(&self, root: ExprId) -> Vec<VarId> {
        let mut vars = Vec::new();
        for id in self.reachable(root) {
            if let Node::Var(var) = self.node(id) {
                vars.push(*var);
            }
        }
        vars.sort_unstable();
        vars
    }
}

/// The bit [`ExprPool::var_bits`] sets for `var`.
pub(crate) fn var_bit(var: VarId) -> u64 {
    1 << (var.index() % 64)
}

/// No node at this ID in [`Positions`]' table.
const ABSENT: u32 = u32::MAX;

thread_local! {
    /// [`Positions`]' table, kept between uses so each use only sets and clears its nodes.
    static POSITIONS: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
}

/// Each listed node's position in its list, in a table by node ID: a lookup is an index,
/// where a map from IDs would hash. The table spans the pool and lives per thread, like
/// `Visited`'s, outside the pool, which threads share; only the listed nodes' entries are set,
/// and dropping clears just those.
pub struct Positions<'a> {
    table: Vec<u32>,
    ids: &'a [ExprId],
}

impl<'a> Positions<'a> {
    pub fn new(pool: &ExprPool, ids: &'a [ExprId]) -> Self {
        let mut table = POSITIONS.with_borrow_mut(std::mem::take);
        if table.len() < pool.len() {
            table.resize(pool.len(), ABSENT);
        }
        for (position, &id) in (0u32..).zip(ids) {
            if let Some(slot) = table.get_mut(id.index()) {
                *slot = position;
            }
        }
        Self { table, ids }
    }

    /// `id`'s position in the list, if it is listed.
    pub fn get(&self, id: ExprId) -> Option<usize> {
        let &position = self.table.get(id.index())?;
        (position != ABSENT).then(|| usize::try_from(position).ok())?
    }
}

impl Drop for Positions<'_> {
    fn drop(&mut self) {
        for id in self.ids {
            if let Some(slot) = self.table.get_mut(id.index()) {
                *slot = ABSENT;
            }
        }
        let table = std::mem::take(&mut self.table);
        POSITIONS.with_borrow_mut(|kept| {
            if kept.len() < table.len() {
                *kept = table;
            }
        });
    }
}

/// A bit per index, for walks that visit each node (or variable) once: a set bit is an
/// index, where a hash set hashes and grows. A table sized to the pool costs time in
/// proportion to it, so each thread reuses one: dropping a `Visited` clears the words it
/// set, which it keeps a list of, and hands the table back, with its lists' capacity. Not in
/// the pool, which threads share.
pub(crate) struct Visited {
    words: Vec<u64>,
    /// The words with a bit set, each once, in the order first set.
    touched: Vec<usize>,
    /// The walk's work list, handed back empty with the table so later walks don't grow one.
    pub(crate) stack: Vec<ExprId>,
}

// The largest table a thread has used: a bit per node, 1.25 MB for a 10M-node pool.
thread_local! {
    static VISITED: RefCell<(Vec<u64>, Vec<usize>, Vec<ExprId>)> =
        const { RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
}

impl Visited {
    /// A clear table for indices below `len`.
    pub(crate) fn take(len: usize) -> Self {
        let (mut words, touched, stack) = VISITED
            .try_with(|spare| std::mem::take(&mut *spare.borrow_mut()))
            .unwrap_or_default();
        let needed = len.div_ceil(64);
        if words.len() < needed {
            words.resize(needed, 0);
        }
        Self {
            words,
            touched,
            stack,
        }
    }

    /// Sets `index`'s bit; whether it was clear.
    pub(crate) fn insert(&mut self, index: usize) -> bool {
        let (at, bit) = (index / 64, 1u64 << (index % 64));
        let Some(word) = self.words.get_mut(at) else {
            unreachable!("the table has a bit for every index it was taken for")
        };
        if *word == 0 {
            self.touched.push(at);
        }
        let clear = *word & bit == 0;
        *word |= bit;
        clear
    }

    pub(crate) fn contains(&self, index: usize) -> bool {
        self.words
            .get(index / 64)
            .is_some_and(|word| word & (1u64 << (index % 64)) != 0)
    }

    /// `item` of each index set, in ascending order: the touched words sorted, then each
    /// one's bits low to high, so a dense set costs a sort of one word per 64 indices. The
    /// list is sized once, from the bits' count.
    pub(crate) fn ascending<T>(&mut self, item: impl Fn(usize) -> T) -> Vec<T> {
        self.touched.sort_unstable();
        let word = |at: usize| match self.words.get(at) {
            Some(&word) => word,
            None => unreachable!("a touched word is in the table"),
        };
        let count = self
            .touched
            .iter()
            .map(|&at| word(at).count_ones() as usize)
            .sum();
        let mut set = Vec::with_capacity(count);
        for &at in &self.touched {
            let mut bits = word(at);
            while bits != 0 {
                set.push(item(at * 64 + bits.trailing_zeros() as usize));
                bits &= bits - 1;
            }
        }
        set
    }
}

impl Drop for Visited {
    fn drop(&mut self) {
        for &at in &self.touched {
            if let Some(word) = self.words.get_mut(at) {
                *word = 0;
            }
        }
        self.touched.clear();
        self.stack.clear();
        let words = std::mem::take(&mut self.words);
        // Keep the larger table when two walks were under way at once. After the thread's
        // storage is gone, at thread exit, the table is just freed.
        let _ = VISITED.try_with(|spare| {
            let mut spare = spare.borrow_mut();
            if spare.0.len() < words.len() {
                *spare = (
                    words,
                    std::mem::take(&mut self.touched),
                    std::mem::take(&mut self.stack),
                );
            }
        });
    }
}
