//! What final queries assume about Keccak-256, which they leave uninterpreted, much as
//! halmos does: hashes of distinct inputs differ, and hashes don't sit at the ends of the
//! word range. A counterexample found under these assumptions is still replayed with the
//! real hash, so a wrong one shows up as a mismatch, never as a false FAIL. A PASS relies
//! on them with nothing to check it: no 160-bit collision among the query's hashes, no
//! hash below `2^128` or above `2^256 - 2^192`, and no created address at a concrete
//! address or an account id (below). Storage comparisons rely on the same assumptions
//! (`ouroboros_evm::alias`): they are applied when the query is built, so a storage key
//! that decodes reaches the query as its hash's input and offset, with no hash term and
//! so no axioms here. The set is the same, only applied earlier, with one more for slots:
//! a hash plus an offset its own input determines (`φ(x)`, free of hashes, such as
//! Solady's `2 * id` beside the hash of `id`'s high bytes) is a hash of `x` like any
//! other, in the range and `2^64` from every other hash of that kind. `H(x) + φ(x)` is as
//! random as `H(x)` when `φ` doesn't depend on `H`, so meeting another slot means a
//! preimage or a collision of that function, not a computation anyone can do.
//!
//! An account `CREATE2`, or `CREATE` from a symbolic address, makes at a symbolic address,
//! the low 160 bits of a hash, is assumed to be no concrete address the query names and
//! none of the engine's account ids: finding a salt or a deployer that gives a chosen
//! address is a 160-bit preimage search. The
//! engine keys a concrete address's account by that address alone, so without this a
//! model could put the new account where the engine saw an empty one.
//!
//! Constants that are hashes of inputs the pool never saw, such as literals solc folded
//! from slots of 256 and above or EIP-7201 roots, get no axioms; the pool knows the hashes
//! of the slot numbers below 256, those behind the usual proxies' slots, EIP-1967's among
//! them, and the folded slots `ouroboros_expr::slot_inputs` finds. A symbolic hash may equal
//! another, which can give a mismatch but never a false PASS.

use std::collections::BTreeSet;

use alloy_primitives::U256;
use ouroboros_expr::{
    ACCOUNT_ID_PREFIX, BinOp, ExprId, ExprPool, FunId, HASH_FLOOR, Interpretation, Node, Sort,
    SortError, Width,
};

/// A hash term: an application of `keccak256#len`, or a constant whose input the pool
/// knows. `words` are the input in 32-byte words, the last one shorter. `fun` is the
/// applied function, `None` for a constant.
struct Hash {
    term: ExprId,
    len: usize,
    words: Vec<ExprId>,
    fun: Option<FunId>,
}

/// The assumptions about every hash in `query`, as one Bool.
///
/// - Each known hash is the value of `keccak256#len` at its input, for every length the
///   query applies the function at, so an application whose input equals a known input
///   equals its hash. Without this a model may give `keccak256#64(x, 3)` any value when
///   `x` is a key whose slot setUp wrote.
/// - Injectivity, through inverse functions: `inv_len(h)` is the input's length and
///   `inv#len_k(h)` its `k`-th word. That takes one axiom per hash rather than one per
///   pair, and it covers constants whose input the pool knows, and constants that are
///   the low 160 bits of one, as an address stored from a hash is. The inverses read only
///   the low 160 bits of the hash, so addresses derived from distinct inputs differ too.
/// - Symbolic hashes lie in `[HASH_FLOOR, 2^256 - 2^192]`, `HASH_FLOOR` being `2^128`.
///   The slots of plain state variables, and those plus array offsets, sit below `2^64`,
///   slots a library picks itself are small constants below `2^128`, and a hash plus an
///   offset below `2^64` never wraps, so mapping and array slots stay apart from all of
///   them. A real hash falls outside the range with probability about `2^-64`.
/// - Distinct hashes are at least `2^64` apart, so the slot ranges of two arrays or
///   mappings, each a hash plus offsets below `2^64`, never overlap. Two real hashes are
///   closer with probability about `2^-191`. This takes one axiom per pair of hashes.
/// - A created address is none of the query's constants below `2^160`, has none of the
///   account ids' high bits, and is at least `2^32`, so no precompile and no small address
///   a test picks. A real one is below that with probability about `2^-128`, as a hash is
///   below `HASH_FLOOR`.
pub fn keccak_axioms(pool: &mut ExprPool, query: ExprId) -> Result<ExprId, SortError> {
    let hashes = hashes(pool, query)?;
    let gap = pool.word(U256::from(1u8) << 64usize);
    let low = Width::ADDRESS;
    let inv_len = pool.declare_fun("keccak256_inv_len", vec![Sort::BitVec(low)], word())?;
    let mut axioms = pool.bool_const(true);
    let mut assume = |pool: &mut ExprPool, axiom: ExprId| -> Result<(), SortError> {
        axioms = pool.and(axioms, axiom)?;
        Ok(())
    };
    for (index, hash) in hashes.iter().enumerate() {
        for other in hashes.iter().skip(index + 1) {
            if hash.fun.is_none() && other.fun.is_none() {
                continue;
            }
            let same = pool.eq(hash.term, other.term)?;
            let mut apart = pool.bool_const(true);
            for (a, b) in [(hash.term, other.term), (other.term, hash.term)] {
                let distance = pool.bin(BinOp::Sub, a, b)?;
                let close = pool.ult(distance, gap)?;
                let far = pool.not(close)?;
                apart = pool.and(apart, far)?;
            }
            let axiom = pool.or(same, apart)?;
            assume(pool, axiom)?;
        }
    }
    let funs: BTreeSet<(FunId, usize)> = hashes
        .iter()
        .filter_map(|hash| hash.fun.map(|fun| (fun, hash.len)))
        .collect();
    for (fun, len) in funs {
        for known in hashes
            .iter()
            .filter(|known| known.fun.is_none() && known.len == len)
        {
            let applied = pool.apply(fun, &known.words)?;
            let axiom = pool.eq(applied, known.term)?;
            assume(pool, axiom)?;
        }
    }
    for hash in hashes {
        let core = pool.extract(low.bits() - 1, 0, hash.term)?;
        let len = pool.apply(inv_len, &[core])?;
        let expected = pool.word(U256::from(hash.len));
        let axiom = pool.eq(len, expected)?;
        assume(pool, axiom)?;
        for (index, &word) in hash.words.iter().enumerate() {
            let name = format!("keccak256_inv#{}_{index}", hash.len);
            let inv = pool.declare_fun(&name, vec![Sort::BitVec(low)], pool.sort(word))?;
            let found = pool.apply(inv, &[core])?;
            let axiom = pool.eq(found, word)?;
            assume(pool, axiom)?;
        }
        if hash.fun.is_some() {
            let bottom = pool.word(HASH_FLOOR);
            let below = pool.ult(hash.term, bottom)?;
            let above_bottom = pool.not(below)?;
            assume(pool, above_bottom)?;
            let top = pool.word(U256::MAX - (U256::MAX >> 64usize));
            let above = pool.ult(top, hash.term)?;
            let within = pool.not(above)?;
            assume(pool, within)?;
        }
    }
    let addresses = created_addresses(pool, query);
    if !addresses.is_empty() {
        let constants = address_constants(pool, query);
        let prefix = pool.bv_const(ACCOUNT_ID_PREFIX, chunk_width(12))?;
        for hash in addresses {
            let address = pool.extract(low.bits() - 1, 0, hash)?;
            for &constant in &constants {
                let constant = pool.bv_const(constant, low)?;
                let same = pool.eq(address, constant)?;
                let axiom = pool.not(same)?;
                assume(pool, axiom)?;
            }
            let high = pool.extract(low.bits() - 1, 64, hash)?;
            let same = pool.eq(high, prefix)?;
            let axiom = pool.not(same)?;
            assume(pool, axiom)?;
            let floor = pool.bv_const(U256::from(1u8) << 32usize, low)?;
            let below = pool.ult(address, floor)?;
            let axiom = pool.not(below)?;
            assume(pool, axiom)?;
        }
    }
    Ok(axioms)
}

/// The hashes of the created addresses `query` contains, in the order the pool made them.
fn created_addresses(pool: &ExprPool, query: ExprId) -> Vec<ExprId> {
    let reachable: BTreeSet<ExprId> = pool.reachable(query).into_iter().collect();
    pool.created_addresses()
        .iter()
        .filter(|(address, _)| reachable.contains(address))
        .map(|&(_, hash)| hash)
        .collect()
}

/// The constants in `query` that could be addresses: words below `2^160` and 160-bit
/// values, in ascending order.
pub(crate) fn address_constants(pool: &ExprPool, query: ExprId) -> Vec<U256> {
    let limit = U256::from(1u8) << 160usize;
    let constants: BTreeSet<U256> = pool
        .reachable(query)
        .into_iter()
        .filter_map(|term| {
            let (value, width) = pool.literal(term)?;
            (width == Width::ADDRESS || (width == Width::WORD && value < limit)).then_some(value)
        })
        .collect();
    constants.into_iter().collect()
}

fn word() -> Sort {
    Sort::BitVec(Width::WORD)
}

/// The hashes `query` contains, in ascending ID order, each known one followed by the known
/// hashes inside its input. A constant less than `2^64` from a known hash brings in that
/// hash, once: storage comparisons decode a slot above one by the hash's input
/// (`ouroboros_evm::alias`), which takes the hash's axioms.
fn hashes(pool: &mut ExprPool, query: ExprId) -> Result<Vec<Hash>, SortError> {
    let mut hashes = Vec::new();
    let mut known = BTreeSet::new();
    for term in pool.reachable(query) {
        if let &Node::Apply { fun, args } = pool.node(term)
            && pool.fun(fun).interpretation == Some(Interpretation::Keccak)
        {
            let words = pool.args(args).to_vec();
            let len = words
                .iter()
                .map(|&word| match pool.sort(word) {
                    Sort::BitVec(width) => usize::from(width.bits() / 8),
                    Sort::Bool | Sort::Array { .. } => 0,
                })
                .sum();
            hashes.push(Hash {
                term,
                len,
                words,
                fun: Some(fun),
            });
        } else if let Some((value, width)) = pool.literal(term)
            && (width == Width::WORD || width == Width::ADDRESS)
        {
            if width == Width::WORD {
                known_hashes(pool, value, &mut known, &mut hashes)?;
            }
            // An address a contract derived from a known hash, which its inverse
            // functions then cover: all a query sees of `address(uint160(h))` stored by
            // setUp is the address.
            if let Some(hash) = pool.keccak_with_address(value) {
                known_hashes(pool, hash, &mut known, &mut hashes)?;
            }
        }
    }
    Ok(hashes)
}

/// The known hashes `value` is less than `2^64` above or below, and every known hash a word
/// of a known input is, transitively: a Merkle root brings in its inner nodes, and an
/// ERC-1967-style base, `keccak256(name) - 1024`, its hash. Without their axioms a model may
/// hash any input to an inner node, or put a mapping entry on the base, which no replay
/// reproduces.
fn known_hashes(
    pool: &mut ExprPool,
    value: U256,
    known: &mut BTreeSet<U256>,
    hashes: &mut Vec<Hash>,
) -> Result<(), SortError> {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        let near: Vec<(U256, Vec<u8>)> = [pool.keccak_base(value), pool.keccak_above(value)]
            .into_iter()
            .flatten()
            .map(|(hash, preimage)| (hash, preimage.to_vec()))
            .collect();
        for (hash, preimage) in near {
            if !known.insert(hash) {
                continue;
            }
            let term = pool.word(hash);
            let mut words = Vec::with_capacity(preimage.len().div_ceil(32));
            for chunk in preimage.chunks(32) {
                let word = U256::from_be_slice(chunk);
                if chunk.len() == 32 {
                    pending.push(word);
                }
                words.push(pool.bv_const(word, chunk_width(chunk.len()))?);
            }
            hashes.push(Hash {
                term,
                len: preimage.len(),
                words,
                fun: None,
            });
        }
    }
    Ok(())
}

#[expect(clippy::expect_used, reason = "1 to 32 bytes is 8 to 256 bits")]
fn chunk_width(bytes: usize) -> Width {
    Width::new(u16::try_from(bytes * 8).expect("at most 256")).expect("a width")
}
