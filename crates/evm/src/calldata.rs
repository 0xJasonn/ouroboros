//! Calldata during a run: concrete bytes, a symbolic byte array with a symbolic size, the
//! bytes a call passes, or a view of the caller's memory where the call leaves the size
//! symbolic. Either way, bytes past the size read as zero.

use std::rc::Rc;

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};

use crate::alias::Bounds;
use crate::env::Calldata;
use crate::memory::{Byte, Source, View};
use crate::word::{self, Word, well_sorted};

pub(crate) enum CallInput {
    Concrete(Vec<u8>),
    Symbolic {
        /// A `Word -> Byte` array.
        bytes: ExprId,
        /// A word at most the configured maximum, by a path constraint.
        size: ExprId,
    },
    /// What a call passed, some of it symbolic.
    Bytes(Vec<Byte>),
    /// What a call passed where the path leaves its size symbolic: the caller's memory as
    /// it was at the call, read where the callee reads it. No bound on the size is needed,
    /// as nothing is copied up front.
    Passed(Rc<View>),
}

pub(crate) const CALLDATA: Sort = Sort::Array {
    index: Width::WORD,
    value: Width::BYTE,
};

impl CallInput {
    /// The calldata `calldata` describes. A symbolic size adds its bound to `constraints`.
    pub(crate) fn new(
        pool: &mut ExprPool,
        calldata: &Calldata,
        constraints: &mut Vec<ExprId>,
    ) -> Self {
        match calldata {
            Calldata::Concrete(bytes) => Self::Concrete(bytes.clone()),
            Calldata::Bytes(bytes) => Self::from_bytes(bytes.clone()),
            Calldata::Symbolic { max_size } => {
                let bytes = pool.fresh_var("calldata", CALLDATA);
                let size = pool.fresh_var("calldatasize", Sort::BitVec(Width::WORD));
                let above_max = pool.word(U256::from(max_size.get()) + U256::from(1u8));
                constraints.push(well_sorted(pool.ult(size, above_max)));
                Self::Symbolic { bytes, size }
            }
            &Calldata::Given { bytes, size } => Self::Symbolic { bytes, size },
        }
    }

    /// The calldata a call passes, concrete if every byte is.
    pub(crate) fn from_bytes(bytes: Vec<Byte>) -> Self {
        let mut concrete = Vec::with_capacity(bytes.len());
        for byte in &bytes {
            match byte.concrete() {
                Some(byte) => concrete.push(byte),
                None => return Self::Bytes(bytes),
            }
        }
        Self::Concrete(concrete)
    }

    pub(crate) fn size(&self) -> Word {
        match self {
            Self::Concrete(bytes) => Word::Concrete(U256::from(bytes.len())),
            Self::Bytes(bytes) => Word::Concrete(U256::from(bytes.len())),
            Self::Symbolic { bytes: _, size } => Word::Symbolic(*size),
            Self::Passed(input) => Word::Symbolic(input.size()),
        }
    }

    /// The 32 bytes at `offset`, big-endian. `facts` decide what a view of the caller's
    /// memory reads: the path's, so its constraints and shared bounds decide each write's
    /// overlap rather than bounds built afresh for each byte.
    pub(crate) fn load(&self, pool: &mut ExprPool, offset: Word, facts: &mut impl Bounds) -> Word {
        match (self, offset) {
            (Self::Concrete(bytes), Word::Concrete(offset)) => {
                Word::Concrete(U256::from_be_slice(&padded(bytes, offset, 32, 0)))
            }
            (Self::Bytes(bytes), Word::Symbolic(_)) => {
                let (array, size) = byte_array(pool, bytes);
                load_symbolic(pool, array, size, offset)
            }
            (Self::Concrete(bytes), Word::Symbolic(_)) => {
                let (array, size) = as_array(pool, bytes);
                load_symbolic(pool, array, size, offset)
            }
            (
                Self::Symbolic { bytes: _, size: _ } | Self::Bytes(_) | Self::Passed(_),
                Word::Concrete(offset),
            ) => {
                let bytes = self.bytes(pool, offset, 32, facts);
                word::from_bytes(pool, &bytes)
            }
            (Self::Symbolic { bytes, size }, Word::Symbolic(_)) => {
                load_symbolic(pool, *bytes, *size, offset)
            }
            (Self::Passed(input), Word::Symbolic(_)) => load_passed(pool, input, offset, facts),
        }
    }

    /// What a copy of the calldata reads from.
    pub(crate) fn source(&self, pool: &mut ExprPool) -> Source {
        let (array, size) = match self {
            Self::Concrete(bytes) => as_array(pool, bytes),
            Self::Bytes(bytes) => byte_array(pool, bytes),
            Self::Symbolic { bytes, size } => (*bytes, *size),
            Self::Passed(input) => return Source::Passed(Rc::clone(input)),
        };
        Source::Array { array, size }
    }

    /// `size` bytes at `offset`, as `CALLDATACOPY` copies them.
    pub(crate) fn bytes(
        &self,
        pool: &mut ExprPool,
        offset: U256,
        size: usize,
        facts: &mut impl Bounds,
    ) -> Vec<Byte> {
        match self {
            Self::Concrete(bytes) => padded(bytes, offset, size, 0)
                .into_iter()
                .map(Byte::Concrete)
                .collect(),
            Self::Bytes(bytes) => padded(bytes, offset, size, Byte::Concrete(0)),
            Self::Symbolic {
                bytes: array,
                size: len,
            } => {
                let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
                let mut out = Vec::with_capacity(size);
                for i in 0..size {
                    // An index past 2^256 is past any size.
                    let Some(index) = offset.checked_add(U256::from(i)) else {
                        out.push(Byte::Concrete(0));
                        continue;
                    };
                    let index = pool.word(index);
                    let in_range = well_sorted(pool.ult(index, *len));
                    let read = well_sorted(pool.select(*array, index));
                    let byte = well_sorted(pool.ite(in_range, read, zero));
                    out.push(word::byte_of(pool, byte));
                }
                out
            }
            Self::Passed(input) => (0..size)
                .map(|i| match offset.checked_add(U256::from(i)) {
                    Some(index) => {
                        let index = pool.word(index);
                        let byte = input.byte_or_zero(pool, index, facts);
                        word::byte_of(pool, byte)
                    }
                    None => Byte::Concrete(0),
                })
                .collect(),
        }
    }
}

/// `size` bytes of `data` from `offset`, with `zero` past its end.
pub(crate) fn padded<T: Copy>(data: &[T], offset: U256, size: usize, zero: T) -> Vec<T> {
    let mut out = vec![zero; size];
    if let Ok(offset) = usize::try_from(offset) {
        for (slot, &byte) in out.iter_mut().zip(data.iter().skip(offset)) {
            *slot = byte;
        }
    }
    out
}

/// Concrete bytes as an array and a size, for a read at a symbolic offset.
pub(crate) fn as_array(pool: &mut ExprPool, bytes: &[u8]) -> (ExprId, ExprId) {
    let bytes: Vec<Byte> = bytes.iter().copied().map(Byte::Concrete).collect();
    byte_array(pool, &bytes)
}

/// Bytes as an array and a size.
pub(crate) fn byte_array(pool: &mut ExprPool, bytes: &[Byte]) -> (ExprId, ExprId) {
    let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
    let mut array = well_sorted(pool.const_array(Width::WORD, zero));
    for (i, &byte) in bytes.iter().enumerate() {
        let index = pool.word(U256::from(i));
        let value = match byte {
            Byte::Concrete(byte) => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
            Byte::Symbolic(expr) => expr,
        };
        array = well_sorted(pool.store(array, index, value));
    }
    let size = pool.word(U256::from(bytes.len()));
    (array, size)
}

/// Byte `offset + i` is read only if it is below `size`; `offset < size` as well, so an
/// `offset + i` that wraps past 2^256 doesn't count as in range.
fn load_symbolic(pool: &mut ExprPool, array: ExprId, size: ExprId, offset: Word) -> Word {
    let offset = offset.expr(pool);
    let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
    let offset_in_range = well_sorted(pool.ult(offset, size));
    let mut bytes = Vec::with_capacity(32);
    for i in 0..32u8 {
        let delta = pool.word(U256::from(i));
        let index = well_sorted(pool.bin(BinOp::Add, offset, delta));
        let index_in_range = well_sorted(pool.ult(index, size));
        let in_range = well_sorted(pool.and(offset_in_range, index_in_range));
        let read = well_sorted(pool.select(array, index));
        let byte = well_sorted(pool.ite(in_range, read, zero));
        bytes.push(word::byte_of(pool, byte));
    }
    word::from_bytes(pool, &bytes)
}

/// The word at a symbolic `offset` of a call's input of symbolic size, as
/// [`load_symbolic`] reads one from an array: bytes from an `offset` at or past the size,
/// or that wrap past 2^256, read as zero.
fn load_passed(pool: &mut ExprPool, input: &View, offset: Word, facts: &mut impl Bounds) -> Word {
    let offset = offset.expr(pool);
    let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
    let offset_in_range = well_sorted(pool.ult(offset, input.size()));
    let in_range = pool
        .bool_value(offset_in_range)
        .or_else(|| facts.truth(pool, offset_in_range));
    if in_range == Some(false) {
        return Word::Concrete(U256::ZERO);
    }
    let mut bytes = Vec::with_capacity(32);
    for i in 0..32u8 {
        let delta = pool.word(U256::from(i));
        let index = well_sorted(pool.bin(BinOp::Add, offset, delta));
        let read = input.byte_or_zero(pool, index, facts);
        let byte = if in_range == Some(true) {
            read
        } else {
            well_sorted(pool.ite(offset_in_range, read, zero))
        };
        bytes.push(word::byte_of(pool, byte));
    }
    word::from_bytes(pool, &bytes)
}

#[cfg(test)]
mod tests {
    use ouroboros_expr::{ArrayValue, Model, Node, Value, VarId, eval};

    use super::*;
    use crate::alias::{NoFacts, PathFacts};
    use crate::memory::{MemSize, Memory};

    fn var(pool: &ExprPool, id: ExprId) -> VarId {
        let Node::Var(var) = pool.node(id) else {
            panic!("expected a variable");
        };
        *var
    }

    /// Symbolic calldata of at most `max` bytes, its bound, and a model in which it holds
    /// `bytes` and has size `size`.
    fn symbolic(max: usize, bytes: &[u8], size: U256) -> (ExprPool, CallInput, ExprId, Model) {
        let mut pool = ExprPool::new();
        let mut constraints = Vec::new();
        let calldata = Calldata::Symbolic {
            max_size: MemSize::new(max),
        };
        let input = CallInput::new(&mut pool, &calldata, &mut constraints);
        assert_eq!(constraints.len(), 1);
        let CallInput::Symbolic {
            bytes: array,
            size: size_expr,
        } = input
        else {
            panic!("expected symbolic calldata");
        };
        let mut value = ArrayValue::constant(Width::WORD, Width::BYTE, U256::ZERO);
        for (i, &byte) in bytes.iter().enumerate() {
            value.set(U256::from(i), U256::from(byte));
        }
        let mut model = Model::new();
        let array_var = var(&pool, array);
        model.assign(&pool, array_var, Value::Array(value)).unwrap();
        let size_var = var(&pool, size_expr);
        model.assign(&pool, size_var, Value::word(size)).unwrap();
        (pool, input, constraints[0], model)
    }

    fn value_of(pool: &ExprPool, model: &Model, word: Word) -> U256 {
        match word {
            Word::Concrete(value) => value,
            Word::Symbolic(id) => match eval(pool, model, id) {
                Value::Bv { value, width: _ } => value,
                other @ (Value::Bool(_) | Value::Array(_)) => {
                    panic!("expected a word, got {other:?}")
                }
            },
        }
    }

    fn word_of(bytes: &[u8]) -> U256 {
        let mut word = [0u8; 32];
        word[..bytes.len()].copy_from_slice(bytes);
        U256::from_be_bytes(word)
    }

    #[test]
    fn the_size_is_at_most_the_maximum() {
        for (size, holds) in [(0, true), (100, true), (101, false)] {
            let (pool, _, bound, model) = symbolic(100, &[], U256::from(size));
            assert_eq!(
                eval(&pool, &model, bound),
                Value::Bool(holds),
                "size {size}"
            );
        }
        let (pool, _, bound, model) = symbolic(100, &[], U256::MAX);
        assert_eq!(eval(&pool, &model, bound), Value::Bool(false));
    }

    #[test]
    fn bytes_past_the_size_read_as_zero() {
        let bytes: Vec<u8> = (1..=40).collect();
        let (mut pool, input, _, model) = symbolic(100, &bytes, U256::from(3u8));
        assert_eq!(value_of(&pool, &model, input.size()), U256::from(3u8));
        let word = input.load(&mut pool, Word::Concrete(U256::ZERO), &mut NoFacts);
        assert_eq!(value_of(&pool, &model, word), word_of(&[1, 2, 3]));
        let word = input.load(&mut pool, Word::Concrete(U256::from(2u8)), &mut NoFacts);
        assert_eq!(value_of(&pool, &model, word), word_of(&[3]));
        let word = input.load(&mut pool, Word::Concrete(U256::from(3u8)), &mut NoFacts);
        assert_eq!(value_of(&pool, &model, word), U256::ZERO);
    }

    #[test]
    fn a_symbolic_offset_reads_zero_past_the_size() {
        // The array holds bytes past the size too; a load that starts below the size must
        // still read zero for them.
        let bytes: Vec<u8> = (1..=40).collect();
        let (mut pool, input, _, mut model) = symbolic(100, &bytes, U256::from(3u8));
        let offset = pool.fresh_var("offset", Sort::BitVec(Width::WORD));
        let offset_var = var(&pool, offset);
        model
            .assign(&pool, offset_var, Value::word(U256::from(1u8)))
            .unwrap();
        let word = input.load(&mut pool, Word::Symbolic(offset), &mut NoFacts);
        assert_eq!(value_of(&pool, &model, word), word_of(&[2, 3]));
    }

    #[test]
    fn a_read_that_wraps_past_the_top_reads_zero() {
        // offset + i wraps to 0..30, which are below the size; the offset itself isn't.
        let bytes = [0xffu8; 40];
        let (mut pool, input, _, model) = symbolic(100, &bytes, U256::from(40u8));
        let word = input.load(
            &mut pool,
            Word::Concrete(U256::MAX - U256::from(1u8)),
            &mut NoFacts,
        );
        assert_eq!(value_of(&pool, &model, word), U256::ZERO);
    }

    #[test]
    fn concrete_calldata_at_a_symbolic_offset_matches_a_concrete_read() {
        let bytes: Vec<u8> = (1..=40).collect();
        let input = CallInput::Concrete(bytes);
        for offset in [
            U256::ZERO,
            U256::from(9u8),
            U256::from(39u8),
            U256::from(40u8),
            U256::MAX,
        ] {
            let mut pool = ExprPool::new();
            let offset_expr = pool.fresh_var("offset", Sort::BitVec(Width::WORD));
            let mut model = Model::new();
            let offset_var = var(&pool, offset_expr);
            model
                .assign(&pool, offset_var, Value::word(offset))
                .unwrap();
            let symbolic = input.load(&mut pool, Word::Symbolic(offset_expr), &mut NoFacts);
            let concrete = input.load(&mut pool, Word::Concrete(offset), &mut NoFacts);
            assert_eq!(
                value_of(&pool, &model, symbolic),
                value_of(&pool, &model, concrete),
                "offset {offset}"
            );
        }
    }

    /// Memory holding 1 to 64 at offsets 0 to 63, passed from offset 8 with a size that is
    /// a fresh variable, and a model in which the size is `size`.
    fn passed(size: u8) -> (ExprPool, CallInput, Model) {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        memory
            .expand(MemSize::new(0), MemSize::new(64), MemSize::new(1 << 16))
            .unwrap();
        let bytes: Vec<Byte> = (1..=64).map(Byte::Concrete).collect();
        memory.write(MemSize::new(0), &bytes);
        let size_expr = pool.fresh_var("size", Sort::BitVec(Width::WORD));
        let view = memory.view(
            &mut pool,
            Word::Concrete(U256::from(8u8)),
            Word::Symbolic(size_expr),
        );
        let mut model = Model::new();
        let size_var = var(&pool, size_expr);
        model
            .assign(&pool, size_var, Value::word(U256::from(size)))
            .unwrap();
        (pool, CallInput::Passed(Rc::new(view)), model)
    }

    #[test]
    fn a_passed_input_reads_the_callers_memory_then_zero_past_its_size() {
        // Passed from offset 8 with size 40: input byte i is memory byte 8 + i, which holds
        // 9 + i, for i below 40, and zero from 40 on.
        let expected = |offset: usize| {
            let bytes: Vec<u8> = (offset..offset + 32)
                .map(|i| {
                    if i < 40 {
                        u8::try_from(9 + i).unwrap()
                    } else {
                        0
                    }
                })
                .collect();
            U256::from_be_slice(&bytes)
        };
        for offset in [0usize, 8, 20, 39, 40, 100] {
            let (mut pool, input, mut model) = passed(40);
            let concrete = input.load(&mut pool, Word::Concrete(U256::from(offset)), &mut NoFacts);
            assert_eq!(
                value_of(&pool, &model, concrete),
                expected(offset),
                "offset {offset}"
            );
            let offset_expr = pool.fresh_var("offset", Sort::BitVec(Width::WORD));
            let offset_var = var(&pool, offset_expr);
            model
                .assign(&pool, offset_var, Value::word(U256::from(offset)))
                .unwrap();
            let symbolic = input.load(&mut pool, Word::Symbolic(offset_expr), &mut NoFacts);
            assert_eq!(
                value_of(&pool, &model, symbolic),
                expected(offset),
                "offset {offset}"
            );
        }
        // An offset whose bytes wrap past 2^256 reads zero, not the input's start.
        let (mut pool, input, mut model) = passed(40);
        let offset_expr = pool.fresh_var("offset", Sort::BitVec(Width::WORD));
        let offset_var = var(&pool, offset_expr);
        model
            .assign(&pool, offset_var, Value::word(U256::MAX))
            .unwrap();
        let wrapped = input.load(&mut pool, Word::Symbolic(offset_expr), &mut NoFacts);
        assert_eq!(value_of(&pool, &model, wrapped), U256::ZERO);
        // Its size is the variable's value.
        let size = input.size();
        assert_eq!(value_of(&pool, &model, size), U256::from(40u8));
    }

    /// A view of the caller's memory reads with the path's facts: a constraint that the size
    /// is past 31 decides every byte of the first word in range, so the read is the memory's
    /// bytes, with no `ite` on the size; without facts each byte keeps one.
    #[test]
    fn a_passed_input_read_is_decided_by_the_paths_constraints() {
        let expected = U256::from_be_slice(&(9..=40).collect::<Vec<u8>>());
        for offset in [None, Some(U256::ZERO)] {
            let (mut pool, input, _) = passed(40);
            let thirty_one = pool.word(U256::from(31u8));
            let size = input.size().expr(&mut pool);
            let long = well_sorted(pool.ult(thirty_one, size));
            let offset = match offset {
                Some(offset) => Word::Concrete(offset),
                None => Word::Symbolic(pool.word(U256::ZERO)),
            };
            let decided = input.load(&mut pool, offset, &mut PathFacts::new(&[long]));
            assert_eq!(decided, Word::Concrete(expected), "{offset:?}");
            let undecided = input.load(&mut pool, offset, &mut NoFacts);
            assert!(matches!(undecided, Word::Symbolic(_)), "{offset:?}");
        }
    }

    #[test]
    fn concrete_reads_pad_with_zeros() {
        assert_eq!(padded(&[1, 2, 3], U256::from(1u8), 4, 0), vec![2, 3, 0, 0]);
        assert_eq!(padded(&[1, 2, 3], U256::from(3u8), 2, 0), vec![0, 0]);
        assert_eq!(padded(&[1, 2, 3], U256::MAX, 2, 0), vec![0, 0]);
        assert_eq!(padded(&[1, 2, 3], U256::ZERO, 0, 0), Vec::<u8>::new());
    }
}
