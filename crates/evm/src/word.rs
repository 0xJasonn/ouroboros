//! Stack values: a concrete word, or an expression in the pool when it depends on
//! something symbolic. Operations on concrete words never touch the pool.

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, SortError, Width, evm};

use crate::memory::Byte;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Word {
    Concrete(U256),
    Symbolic(ExprId),
}

impl Word {
    pub fn concrete(self) -> Option<U256> {
        match self {
            Self::Concrete(value) => Some(value),
            Self::Symbolic(_) => None,
        }
    }

    /// A symbolic word's expression replaced by `f`'s image of it.
    pub(crate) fn map_expr(self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        match self {
            Self::Concrete(value) => Self::Concrete(value),
            Self::Symbolic(id) => Self::Symbolic(f(id)),
        }
    }

    /// [`Word::map_expr`], concrete if `f`'s image is a constant.
    pub(crate) fn map_folded(self, pool: &ExprPool, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        match self {
            Self::Concrete(value) => Self::Concrete(value),
            Self::Symbolic(id) => Self::from_expr(pool, f(id)),
        }
    }

    pub(crate) fn expr(self, pool: &mut ExprPool) -> ExprId {
        match self {
            Self::Concrete(value) => pool.word(value),
            Self::Symbolic(id) => id,
        }
    }

    /// `id` as a word, concrete if the constructors folded it to a constant.
    pub(crate) fn from_expr(pool: &ExprPool, id: ExprId) -> Self {
        pool.const_value(id)
            .map_or(Self::Symbolic(id), Self::Concrete)
    }

    /// 1 if `cond` holds, else 0.
    pub(crate) fn from_bool(pool: &mut ExprPool, cond: ExprId) -> Self {
        if let Some(b) = pool.bool_value(cond) {
            return Self::Concrete(U256::from(u8::from(b)));
        }
        let one = pool.word(U256::from(1u8));
        let zero = pool.word(U256::ZERO);
        Self::Symbolic(well_sorted(pool.ite(cond, one, zero)))
    }
}

#[expect(
    clippy::expect_used,
    reason = "the engine builds expressions only from words, bytes and arrays it declared with matching sorts"
)]
pub(crate) fn well_sorted(result: Result<ExprId, SortError>) -> ExprId {
    result.expect("word operands")
}

/// `op` with `a` the top of the stack, as in [`ouroboros_expr::evm::bin`].
pub(crate) fn bin(pool: &mut ExprPool, op: BinOp, a: Word, b: Word) -> Word {
    if let (Word::Concrete(x), Word::Concrete(y)) = (a, b) {
        return Word::Concrete(evm::bin(op, x, y, Width::WORD));
    }
    let (x, y) = (a.expr(pool), b.expr(pool));
    let id = well_sorted(pool.bin(op, x, y));
    Word::from_expr(pool, id)
}

/// `a + b`, or `2^256 - 1` where that overflows, as evm2 credits a transfer's recipient.
pub(crate) fn saturating_add(pool: &mut ExprPool, a: Word, b: Word) -> Word {
    if let (Word::Concrete(x), Word::Concrete(y)) = (a, b) {
        return Word::Concrete(x.saturating_add(y));
    }
    let (x, y, max) = (
        a.expr(pool),
        b.expr(pool),
        Word::Concrete(U256::MAX).expr(pool),
    );
    let sum = well_sorted(pool.bin(BinOp::Add, x, y));
    let wraps = well_sorted(pool.ult(sum, y));
    let id = well_sorted(pool.ite(wraps, max, sum));
    Word::from_expr(pool, id)
}

pub(crate) fn not(pool: &mut ExprPool, a: Word) -> Word {
    if let Word::Concrete(x) = a {
        return Word::Concrete(evm::not(x, Width::WORD));
    }
    let x = a.expr(pool);
    let id = well_sorted(pool.bv_not(x));
    Word::from_expr(pool, id)
}

pub(crate) fn clz(pool: &mut ExprPool, a: Word) -> Word {
    if let Word::Concrete(x) = a {
        return Word::Concrete(evm::clz(x));
    }
    let x = a.expr(pool);
    let id = well_sorted(pool.clz(x));
    Word::from_expr(pool, id)
}

pub(crate) fn addmod(pool: &mut ExprPool, left: Word, right: Word, modulus: Word) -> Word {
    if let (Word::Concrete(left), Word::Concrete(right), Word::Concrete(modulus)) =
        (left, right, modulus)
    {
        return Word::Concrete(evm::addmod(left, right, modulus));
    }
    let (left, right, modulus) = (left.expr(pool), right.expr(pool), modulus.expr(pool));
    let id = well_sorted(pool.addmod(left, right, modulus));
    Word::from_expr(pool, id)
}

pub(crate) fn mulmod(pool: &mut ExprPool, left: Word, right: Word, modulus: Word) -> Word {
    if let (Word::Concrete(left), Word::Concrete(right), Word::Concrete(modulus)) =
        (left, right, modulus)
    {
        return Word::Concrete(evm::mulmod(left, right, modulus));
    }
    let (left, right, modulus) = (left.expr(pool), right.expr(pool), modulus.expr(pool));
    let id = well_sorted(pool.mulmod(left, right, modulus));
    Word::from_expr(pool, id)
}

/// `a < b`, unsigned.
pub(crate) fn lt(pool: &mut ExprPool, a: Word, b: Word) -> Word {
    if let (Word::Concrete(x), Word::Concrete(y)) = (a, b) {
        return Word::Concrete(U256::from(u8::from(evm::ult(x, y))));
    }
    let (x, y) = (a.expr(pool), b.expr(pool));
    let cond = well_sorted(pool.ult(x, y));
    Word::from_bool(pool, cond)
}

/// `a < b`, signed.
pub(crate) fn slt(pool: &mut ExprPool, a: Word, b: Word) -> Word {
    if let (Word::Concrete(x), Word::Concrete(y)) = (a, b) {
        return Word::Concrete(U256::from(u8::from(evm::slt(x, y, Width::WORD))));
    }
    let (x, y) = (a.expr(pool), b.expr(pool));
    let cond = well_sorted(pool.slt(x, y));
    Word::from_bool(pool, cond)
}

/// `a == b`, limb by limb: ruint's `==` compiles to a call to libc's `memcmp`, which took
/// 4.5% of a concrete arithmetic loop with `EQ`, `ISZERO` and `JUMPI` in it.
pub(crate) fn limbs_eq(a: U256, b: U256) -> bool {
    let ([a0, a1, a2, a3], [b0, b1, b2, b3]) = (a.into_limbs(), b.into_limbs());
    ((a0 ^ b0) | (a1 ^ b1) | (a2 ^ b2) | (a3 ^ b3)) == 0
}

pub(crate) fn eq(pool: &mut ExprPool, a: Word, b: Word) -> Word {
    if let (Word::Concrete(x), Word::Concrete(y)) = (a, b) {
        return Word::Concrete(U256::from(u8::from(limbs_eq(x, y))));
    }
    let (x, y) = (a.expr(pool), b.expr(pool));
    let cond = well_sorted(pool.eq_tested(x, y));
    Word::from_bool(pool, cond)
}

/// The hash of block `number` without a fork: Keccak-256 of [`block_hash_preimage`].
pub(crate) fn known_block_hash(pool: &mut ExprPool, number: U256) -> U256 {
    pool.keccak_bytes(block_hash_preimage(number).as_bytes())
}

/// What the hash of block `number` hashes without a fork: the number in decimal, saturated
/// to 64 bits, as revm's empty database does. evm2's `EmptyDB`, which forge 1.10.1 runs
/// without a fork, hashes the whole number, so the two differ past `2^64 - 1`.
pub fn block_hash_preimage(number: U256) -> String {
    number.saturating_to::<u64>().to_string()
}

/// Whether `BLOCKHASH(number)` in block `current` reads a hash: `number` is one of the
/// 256 blocks before `current`. Otherwise it is zero.
pub fn in_block_hash_window(current: U256, number: U256) -> bool {
    number < current && current - number <= U256::from(256u16)
}

/// `BLOCKHASH(number)` in block `current`: zero unless `number` is one of the 256 blocks
/// before it (as hevm does). Within them, a concrete number gets [`known_block_hash`], and a
/// symbolic one `blockhash(number)`, a function nothing interprets: any hash at all, so a
/// counterexample that relies on one fails to replay rather than passing for real.
pub(crate) fn block_hash(pool: &mut ExprPool, current: Word, number: Word) -> Word {
    if let (Word::Concrete(current), Word::Concrete(number)) = (current, number) {
        if in_block_hash_window(current, number) {
            return Word::Concrete(known_block_hash(pool, number));
        }
        return Word::Concrete(U256::ZERO);
    }
    #[expect(
        clippy::expect_used,
        reason = "blockhash is declared only here, always from one word to one word"
    )]
    let fun = pool
        .declare_fun(
            "blockhash",
            vec![Sort::BitVec(Width::WORD)],
            Sort::BitVec(Width::WORD),
        )
        .expect("one blockhash signature");
    let arg = number.expr(pool);
    let hash = well_sorted(pool.apply(fun, &[arg]));
    let (cur, arg) = (current.expr(pool), number.expr(pool));
    let before = well_sorted(pool.ult(arg, cur));
    let back = well_sorted(pool.bin(BinOp::Sub, cur, arg));
    let most = pool.word(U256::from(256u16));
    let too_far = well_sorted(pool.ult(most, back));
    let near = well_sorted(pool.not(too_far));
    let in_range = well_sorted(pool.and(before, near));
    let zero = pool.word(U256::ZERO);
    let id = well_sorted(pool.ite(in_range, hash, zero));
    Word::from_expr(pool, id)
}

/// A symbolic word no other read shares, named `prefix#n` for display.
pub(crate) fn fresh(pool: &mut ExprPool, prefix: &str) -> Word {
    Word::Symbolic(pool.fresh_var(prefix, ouroboros_expr::Sort::BitVec(Width::WORD)))
}

/// A symbolic address no other read shares, as a word whose top 96 bits are zero.
pub(crate) fn fresh_address(pool: &mut ExprPool, prefix: &str) -> Word {
    let address = pool.fresh_var(prefix, ouroboros_expr::Sort::BitVec(Width::ADDRESS));
    Word::Symbolic(well_sorted(pool.zero_extend(96, address)))
}

/// `id`, an 8-bit expression, as a byte, concrete if it folded to a constant.
pub(crate) fn byte_of(pool: &ExprPool, id: ExprId) -> Byte {
    match pool.const_value(id).map(u8::try_from) {
        Some(Ok(byte)) => Byte::Concrete(byte),
        Some(Err(_)) | None => Byte::Symbolic(id),
    }
}

/// The 32 bytes of `word`, most significant first.
pub(crate) fn to_bytes(pool: &mut ExprPool, word: Word) -> Vec<Byte> {
    match word {
        Word::Concrete(value) => value.to_be_bytes::<32>().map(Byte::Concrete).to_vec(),
        Word::Symbolic(id) => {
            let mut bytes = Vec::with_capacity(32);
            for hi in (7..256u16).rev().step_by(8) {
                let byte = well_sorted(pool.extract(hi, hi - 7, id));
                bytes.push(byte_of(pool, byte));
            }
            bytes
        }
    }
}

/// The least significant byte of `word`, as `MSTORE8` stores it.
pub(crate) fn low_byte(pool: &mut ExprPool, word: Word) -> Byte {
    match word {
        Word::Concrete(value) => Byte::Concrete(value.byte(0)),
        Word::Symbolic(id) => {
            let byte = well_sorted(pool.extract(7, 0, id));
            byte_of(pool, byte)
        }
    }
}

/// The word that 32 bytes spell, most significant first.
pub(crate) fn from_bytes(pool: &mut ExprPool, bytes: &[Byte]) -> Word {
    debug_assert_eq!(bytes.len(), 32, "a word is 32 bytes");
    let mut concrete = [0u8; 32];
    let mut all_concrete = true;
    for (slot, byte) in concrete.iter_mut().zip(bytes) {
        match byte {
            Byte::Concrete(byte) => *slot = *byte,
            Byte::Symbolic(_) => all_concrete = false,
        }
    }
    if all_concrete {
        return Word::Concrete(U256::from_be_bytes(concrete));
    }
    let mut word = None;
    for &byte in bytes {
        let byte = match byte {
            Byte::Concrete(byte) => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
            Byte::Symbolic(id) => id,
        };
        word = Some(match word {
            None => byte,
            Some(high) => well_sorted(pool.concat(high, byte)),
        });
    }
    #[expect(
        clippy::expect_used,
        reason = "a byte is symbolic, so there is at least one"
    )]
    let word = word.expect("a symbolic byte");
    Word::from_expr(pool, word)
}

const _: () = assert!(
    size_of::<Word>() == 40,
    "a word is 40 bytes, the unit of the stack"
);
