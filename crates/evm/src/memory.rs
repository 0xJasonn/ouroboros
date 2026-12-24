//! Memory as a plain byte vector, with an overlay of symbolic bytes at concrete offsets.
//! While nothing symbolic is stored the overlay is empty, and forking a path clones the
//! vector and an empty map. Once an access has a symbolic offset or size, every later
//! write goes in a chain over the vector and overlay, which then stay as they are, and a
//! read becomes an expression over the chain.

use std::rc::Rc;

use alloy_primitives::U256;
use imbl::{OrdMap, Vector};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Width};
use rustc_hash::FxHashMap;

use crate::alias::Bounds;
use crate::word::{self, Word, well_sorted};

/// A concrete memory size or offset in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MemSize(usize);

impl MemSize {
    pub const fn new(bytes: usize) -> Self {
        Self(bytes)
    }

    pub fn get(self) -> usize {
        self.0
    }
}

/// One byte of memory, return data or a copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Byte {
    Concrete(u8),
    /// An 8-bit expression.
    Symbolic(ExprId),
}

impl Byte {
    pub fn concrete(self) -> Option<u8> {
        match self {
            Self::Concrete(byte) => Some(byte),
            Self::Symbolic(_) => None,
        }
    }
}

/// What a frame returned or reverted with.
#[derive(Clone, Debug)]
pub enum ReturnData {
    Bytes(Vec<Byte>),
    /// Data whose size the path leaves symbolic.
    Returned(Rc<View>),
}

impl ReturnData {
    pub const fn empty() -> Self {
        Self::Bytes(Vec::new())
    }

    /// The bytes, if their number is concrete.
    pub fn bytes(&self) -> Option<&[Byte]> {
        match self {
            Self::Bytes(bytes) => Some(bytes),
            Self::Returned(_) => None,
        }
    }

    /// The data as `len` bytes, with the condition that it has that many.
    pub fn with_len(&self, pool: &mut ExprPool, len: usize) -> (ExprId, Vec<Byte>) {
        match self {
            Self::Bytes(bytes) => (pool.bool_const(bytes.len() == len), bytes.clone()),
            Self::Returned(returned) => {
                let wanted = pool.word(U256::from(len));
                let has = well_sorted(pool.eq(returned.size, wanted));
                let bytes = returned.bytes(pool, U256::ZERO, len, &mut crate::alias::NoFacts);
                (has, bytes)
            }
        }
    }

    /// `RETURNDATASIZE`.
    pub(crate) fn size(&self, pool: &ExprPool) -> Word {
        match self {
            Self::Bytes(bytes) => Word::Concrete(U256::from(bytes.len())),
            Self::Returned(returned) => Word::from_expr(pool, returned.size),
        }
    }
}

impl From<Vec<Byte>> for ReturnData {
    fn from(bytes: Vec<Byte>) -> Self {
        Self::Bytes(bytes)
    }
}

/// Data of symbolic size is equal only to itself: two such would take a solver to compare.
impl PartialEq for ReturnData {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bytes(a), Self::Bytes(b)) => a == b,
            (Self::Returned(a), Self::Returned(b)) => Rc::ptr_eq(a, b),
            (Self::Bytes(_), Self::Returned(_)) | (Self::Returned(_), Self::Bytes(_)) => false,
        }
    }
}

impl Eq for ReturnData {}

/// Growing memory past the limit. Without gas, the limit is what stops a path from
/// allocating without bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OverLimit;

/// What a copy in the chain reads from.
#[derive(Clone, Debug)]
pub(crate) enum Source {
    /// A `Word -> Byte` array: bytes at or past `size` read as zero.
    Array { array: ExprId, size: ExprId },
    /// Memory as it was before the copy.
    Memory,
    /// Return data whose size is symbolic. A copy never reads past its end: copies of
    /// return data stop there or halt.
    Returned(Rc<View>),
    /// A call's input whose size is symbolic: calldata, which reads as zero past its end.
    Passed(Rc<View>),
}

/// `size` bytes at `offset` of a frame's memory as it was, where the path leaves `size`
/// symbolic: the data a frame returned or reverted with, or the input a call passed.
/// Shared by every reader, so the data is never read into bytes up front, which a size up
/// to the memory limit would make far too many.
#[derive(Debug)]
pub struct View {
    memory: Memory,
    offset: ExprId,
    size: ExprId,
}

impl View {
    pub(crate) fn size(&self) -> ExprId {
        self.size
    }

    /// Byte `index` of the data, an 8-bit expression.
    pub(crate) fn byte(
        &self,
        pool: &mut ExprPool,
        index: ExprId,
        facts: &mut impl Bounds,
    ) -> ExprId {
        let at = well_sorted(pool.bin(BinOp::Add, self.offset, index));
        self.memory
            .byte_in(pool, self.memory.chain.len(), at, self.memory.array, facts)
    }

    /// Byte `index` of the data as calldata: zero at or past its size.
    pub(crate) fn byte_or_zero(
        &self,
        pool: &mut ExprPool,
        index: ExprId,
        facts: &mut impl Bounds,
    ) -> ExprId {
        let in_range = well_sorted(pool.ult(index, self.size));
        let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
        match pool
            .bool_value(in_range)
            .or_else(|| facts.truth(pool, in_range))
        {
            Some(false) => zero,
            Some(true) => self.byte(pool, index, facts),
            None => {
                let byte = self.byte(pool, index, facts);
                well_sorted(pool.ite(in_range, byte, zero))
            }
        }
    }

    /// `size` bytes from `index`, which the data must hold.
    pub(crate) fn bytes(
        &self,
        pool: &mut ExprPool,
        index: U256,
        size: usize,
        facts: &mut impl Bounds,
    ) -> Vec<Byte> {
        let index = pool.word(index);
        (0..size)
            .map(|i| {
                let delta = pool.word(U256::from(i));
                let at = well_sorted(pool.bin(BinOp::Add, index, delta));
                let byte = self.byte(pool, at, facts);
                word::byte_of(pool, byte)
            })
            .collect()
    }
}

/// A write in the chain. Offsets and sizes are words; values are expressions.
#[derive(Clone, Debug)]
enum Write {
    Word {
        offset: ExprId,
        value: ExprId,
    },
    Byte {
        offset: ExprId,
        value: ExprId,
    },
    Copy {
        dst: ExprId,
        size: ExprId,
        src: ExprId,
        source: Source,
    },
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Memory {
    bytes: Vec<u8>,
    /// The bytes that are symbolic, by offset. Their entries in `bytes` are stale.
    symbolic: OrdMap<usize, ExprId>,
    /// Writes since the first access with a symbolic offset or size, oldest first.
    chain: Vector<Write>,
    /// For each write in the chain, the bytes it covers if its offset and size are
    /// concrete.
    spans: Vector<Option<(usize, usize)>>,
    /// The positions in the chain of writes whose span is symbolic, ascending.
    symbolic_spans: Vector<usize>,
    /// For each byte a write with a concrete span covers, the newest such write. A read
    /// at a concrete index jumps to it, or to a newer write whose span is symbolic,
    /// instead of passing every write in between.
    covering: OrdMap<usize, usize>,
    /// Whether a write in the chain has a symbolic offset or copies memory from one, so
    /// that even a read at a concrete index may read the base at a symbolic one.
    symbolic_reads: bool,
    /// The size once an access with a symbolic end has grown memory.
    size: Option<ExprId>,
    /// `bytes` and `symbolic` as an array, if built since they last changed.
    array: Option<ExprId>,
}

impl Memory {
    /// `MSIZE`.
    pub(crate) fn size(&self, pool: &mut ExprPool) -> Word {
        match self.size {
            None => Word::Concrete(U256::from(self.bytes.len())),
            Some(size) => {
                let len = pool.word(U256::from(self.bytes.len()));
                let size = max(pool, size, len);
                Word::from_expr(pool, size)
            }
        }
    }

    /// Grows memory to cover `size` bytes at `offset`, in whole 32-byte words. An
    /// access of size zero touches nothing, whatever its offset.
    pub(crate) fn expand(
        &mut self,
        offset: MemSize,
        size: MemSize,
        limit: MemSize,
    ) -> Result<(), OverLimit> {
        if size.0 == 0 {
            return Ok(());
        }
        let end = offset.0.checked_add(size.0).ok_or(OverLimit)?;
        let end = end.checked_next_multiple_of(32).ok_or(OverLimit)?;
        if end > limit.0 {
            return Err(OverLimit);
        }
        if end > self.bytes.len() {
            self.bytes.resize(end, 0);
        }
        Ok(())
    }

    /// Grows memory to cover `size` bytes at `offset` where either is symbolic. The
    /// caller has established that the access is within the limit, so nothing wraps.
    pub(crate) fn expand_symbolic(&mut self, pool: &mut ExprPool, offset: Word, size: Word) {
        let (offset, size) = (offset.expr(pool), size.expr(pool));
        let end = well_sorted(pool.bin(BinOp::Add, offset, size));
        let end = round_up(pool, end);
        let current = match self.size {
            Some(size) => size,
            None => pool.word(U256::from(self.bytes.len())),
        };
        let grown = max(pool, current, end);
        let zero = pool.word(U256::ZERO);
        let empty = well_sorted(pool.eq(size, zero));
        self.size = Some(well_sorted(pool.ite(empty, current, grown)));
    }

    /// The `size` bytes at `offset` if none of them is symbolic, which [`Memory::expand`]
    /// must already cover. While nothing symbolic is stored, this is a plain slice.
    pub(crate) fn concrete(&self, offset: MemSize, size: MemSize) -> Option<&[u8]> {
        if !self.chain.is_empty() {
            return None;
        }
        let end = offset.0.checked_add(size.0)?;
        if !self.symbolic.is_empty() && self.symbolic.range(offset.0..end).next().is_some() {
            return None;
        }
        self.bytes.get(offset.0..end)
    }

    /// `size` bytes at `offset`, which an expansion must already cover. Whether a write in
    /// the chain covers a byte is decided with `facts` where the expressions alone don't.
    pub(crate) fn read(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        size: usize,
        facts: &mut impl Bounds,
    ) -> Vec<Byte> {
        if let Some(values) = offsets(pool, offset) {
            // Byte `i` of each value's read, for each `i`.
            let mut columns = vec![Vec::with_capacity(values.len()); size];
            for &value in &values {
                let read = self.read_at(pool, value, size, facts);
                for (column, byte) in columns.iter_mut().zip(read) {
                    column.push(byte_expr(pool, byte));
                }
            }
            return columns
                .iter()
                .map(|bytes| {
                    let byte = choose(pool, offset, &values, bytes);
                    word::byte_of(pool, byte)
                })
                .collect();
        }
        if let (true, Word::Concrete(offset)) = (self.chain.is_empty(), offset)
            && let Ok(offset) = usize::try_from(offset)
        {
            return self.read_base(offset, size);
        }
        let offset = offset.expr(pool);
        let mut out = Vec::with_capacity(size);
        for i in 0..size {
            let delta = pool.word(U256::from(i));
            let index = well_sorted(pool.bin(BinOp::Add, offset, delta));
            let byte = self.byte_at(pool, index, facts);
            out.push(word::byte_of(pool, byte));
        }
        out
    }

    /// The word at `offset`, which an expansion must already cover. At an offset with a
    /// few values this is a choice between whole words, which the branch checker decides
    /// as it does any other `ite`, where bytes chosen one at a time would each need it.
    /// At any other symbolic offset it is one walk of the chain for the whole word.
    pub(crate) fn read_word(
        &mut self,
        pool: &mut ExprPool,
        offset: Word,
        facts: &mut impl Bounds,
    ) -> Word {
        let Some(values) = offsets(pool, offset) else {
            if let Word::Symbolic(at) = offset {
                let base = self.array(pool);
                let read = self.word_in(pool, at, base, facts);
                return Word::from_expr(pool, read);
            }
            let bytes = self.read(pool, offset, 32, facts);
            return word::from_bytes(pool, &bytes);
        };
        let words: Vec<ExprId> = values
            .iter()
            .map(|&value| {
                let bytes = self.read_at(pool, value, 32, facts);
                word::from_bytes(pool, &bytes).expr(pool)
            })
            .collect();
        let word = choose(pool, offset, &values, &words);
        Word::from_expr(pool, word)
    }

    /// `size` bytes at the concrete `offset`. Past the bytes held, memory reads as zero:
    /// only an offset the read can't take gets there, as expansion covers the others.
    fn read_at(
        &mut self,
        pool: &mut ExprPool,
        offset: U256,
        size: usize,
        facts: &mut impl Bounds,
    ) -> Vec<Byte> {
        let mut bytes = self.read(pool, Word::Concrete(offset), size, facts);
        bytes.resize(size, Byte::Concrete(0));
        bytes
    }

    fn read_base(&self, offset: usize, size: usize) -> Vec<Byte> {
        let mut out = Vec::with_capacity(size);
        for (index, &byte) in self.bytes.iter().enumerate().skip(offset).take(size) {
            out.push(match self.symbolic.get(&index) {
                Some(&expr) => Byte::Symbolic(expr),
                None => Byte::Concrete(byte),
            });
        }
        out
    }

    /// Stores `value` at `offset`, which an expansion must already cover.
    pub(crate) fn store_word(&mut self, pool: &mut ExprPool, offset: Word, value: Word) {
        match (self.chain.is_empty(), offset, value) {
            (true, Word::Concrete(at), Word::Concrete(value)) => {
                if let Ok(at) = usize::try_from(at) {
                    self.write_concrete(MemSize(at), &value.to_be_bytes::<32>());
                }
            }
            (true, Word::Concrete(at), Word::Symbolic(_)) => {
                if let Ok(at) = usize::try_from(at) {
                    let bytes = word::to_bytes(pool, value);
                    self.write(MemSize(at), &bytes);
                }
            }
            (true | false, Word::Concrete(_) | Word::Symbolic(_), _) => {
                let (offset, value) = (offset.expr(pool), value.expr(pool));
                self.push(pool, Write::Word { offset, value });
            }
        }
    }

    /// Stores one byte at `offset`, which an expansion must already cover.
    pub(crate) fn store_byte(&mut self, pool: &mut ExprPool, offset: Word, value: Byte) {
        if let (true, Word::Concrete(at)) = (self.chain.is_empty(), offset)
            && let Ok(at) = usize::try_from(at)
        {
            match value {
                Byte::Concrete(byte) => self.write_concrete(MemSize(at), &[byte]),
                Byte::Symbolic(_) => self.write(MemSize(at), &[value]),
            }
            return;
        }
        let offset = offset.expr(pool);
        let value = match value {
            Byte::Concrete(byte) => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
            Byte::Symbolic(expr) => expr,
        };
        self.push(pool, Write::Byte { offset, value });
    }

    /// Writes `data` at `offset`, which an expansion must already cover.
    pub(crate) fn write_bytes(&mut self, pool: &mut ExprPool, offset: Word, data: &[Byte]) {
        if let (true, Word::Concrete(at)) = (self.chain.is_empty(), offset)
            && let Ok(at) = usize::try_from(at)
        {
            self.write(MemSize(at), data);
            return;
        }
        for (i, &byte) in data.iter().enumerate() {
            let at = word::bin(pool, BinOp::Add, offset, Word::Concrete(U256::from(i)));
            self.store_byte(pool, at, byte);
        }
    }

    /// Whether writes must go in the chain, so a copy can't write bytes directly.
    pub(crate) fn chained(&self) -> bool {
        !self.chain.is_empty()
    }

    /// Copies `size` bytes from `source` at `src` to `dst`, as one write in the chain,
    /// which an expansion must already cover. Starts the chain if it hasn't started.
    pub(crate) fn copy_chained(
        &mut self,
        pool: &mut ExprPool,
        dst: Word,
        size: Word,
        src: Word,
        source: Source,
    ) {
        let (dst, size, src) = (dst.expr(pool), size.expr(pool), src.expr(pool));
        self.push(
            pool,
            Write::Copy {
                dst,
                size,
                src,
                source,
            },
        );
    }

    fn push(&mut self, pool: &ExprPool, write: Write) {
        let position = self.chain.len();
        let concrete = |id: ExprId| pool.const_value(id).and_then(|v| usize::try_from(v).ok());
        let (offset, size) = match &write {
            Write::Word { offset, value: _ } => (concrete(*offset), Some(32)),
            Write::Byte { offset, value: _ } => (concrete(*offset), Some(1)),
            Write::Copy {
                dst,
                size,
                src,
                source,
            } => {
                if matches!(source, Source::Memory) && pool.const_value(*src).is_none() {
                    self.symbolic_reads = true;
                }
                (concrete(*dst), concrete(*size))
            }
        };
        if offset.is_none() {
            self.symbolic_reads = true;
        }
        // Within the limit, so the end can't overflow.
        let span = offset
            .zip(size)
            .map(|(offset, size)| (offset, offset + size));
        match span {
            Some((start, end)) => {
                for index in start..end {
                    self.covering.insert(index, position);
                }
            }
            None => self.symbolic_spans.push_back(position),
        }
        self.spans.push_back(span);
        self.chain.push_back(write);
    }

    /// The newest write before `len` that a read at `index` must look at: every write
    /// between it and `len` has a concrete span that misses a concrete `index`.
    fn next_write(&self, pool: &ExprPool, len: usize, index: ExprId) -> Option<usize> {
        let newest = len.checked_sub(1)?;
        let Some(at) = pool
            .const_value(index)
            .and_then(|at| usize::try_from(at).ok())
        else {
            return Some(newest);
        };
        let below = self
            .symbolic_spans
            .binary_search(&len)
            .unwrap_or_else(|i| i);
        let symbolic = below
            .checked_sub(1)
            .and_then(|i| self.symbolic_spans.get(i))
            .copied();
        match self.covering.get(&at) {
            Some(&covers) if covers < len => Some(symbolic.map_or(covers, |s| s.max(covers))),
            // Nothing ever covered `at`, so only a symbolic span can.
            None => symbolic,
            // The newest write covering `at` is past `len`: look for an older one.
            Some(_) => {
                let floor = symbolic.map_or(0, |s| s + 1);
                (floor..len)
                    .rev()
                    .find(|&p| {
                        self.spans
                            .get(p)
                            .copied()
                            .flatten()
                            .is_some_and(|(start, end)| start <= at && at < end)
                    })
                    .or(symbolic)
            }
        }
    }

    /// Writes concrete `data` at `offset`, which [`Memory::expand`] must already cover and
    /// the chain must not have started.
    pub(crate) fn write_concrete(&mut self, offset: MemSize, data: &[u8]) {
        self.array = None;
        let end = offset.0.saturating_add(data.len());
        if let Some(slots) = self.bytes.get_mut(offset.0..end) {
            slots.copy_from_slice(data);
        }
        if self.symbolic.is_empty() {
            return;
        }
        let covered: Vec<usize> = self
            .symbolic
            .range(offset.0..end)
            .map(|(&index, _)| index)
            .collect();
        for index in covered {
            self.symbolic.remove(&index);
        }
    }

    /// Writes `data` at `offset`, which [`Memory::expand`] must already cover and the
    /// chain must not have started.
    pub(crate) fn write(&mut self, offset: MemSize, data: &[Byte]) {
        self.array = None;
        for (index, &byte) in (offset.0..).zip(data) {
            let Some(slot) = self.bytes.get_mut(index) else {
                break;
            };
            match byte {
                Byte::Concrete(byte) => {
                    *slot = byte;
                    if !self.symbolic.is_empty() {
                        self.symbolic.remove(&index);
                    }
                }
                Byte::Symbolic(expr) => {
                    self.symbolic.insert(index, expr);
                }
            }
        }
    }

    /// Copies `size` bytes from `src` to `dst`; the ranges may overlap. Both must be
    /// covered and the chain must not have started.
    pub(crate) fn copy(&mut self, dst: MemSize, src: MemSize, size: MemSize) {
        let data = self.read_base(src.0, size.0);
        self.write(dst, &data);
    }

    /// The `size` bytes at `offset`, as they are now, for reads of them once the frame has
    /// returned or while a call it made runs. Expanding memory to cover them is the
    /// caller's.
    pub(crate) fn view(&self, pool: &mut ExprPool, offset: Word, size: Word) -> View {
        let mut memory = self.clone();
        // Built now, so that reads through the shared data need no change to it.
        memory.array(pool);
        View {
            memory,
            offset: offset.expr(pool),
            size: size.expr(pool),
        }
    }

    /// The byte at `index`, a word, as an 8-bit expression.
    fn byte_at(&mut self, pool: &mut ExprPool, index: ExprId, facts: &mut impl Bounds) -> ExprId {
        let base = self.base_array(pool, index);
        self.byte_in(pool, self.chain.len(), index, base, facts)
    }

    /// The byte at `index` in the state of the first `top` writes, with `base` the base as
    /// an array if the read needs it. Walks the chain from the newest of them with an
    /// explicit stack: a copy from memory reads an older state at another index, and a
    /// memo keeps shared reads from being built twice.
    fn byte_in(
        &self,
        pool: &mut ExprPool,
        top: usize,
        index: ExprId,
        base: Option<ExprId>,
        facts: &mut impl Bounds,
    ) -> ExprId {
        let mut memo: FxHashMap<(usize, ExprId), ExprId> = FxHashMap::default();
        let mut stack = vec![(top, index)];
        while let Some(&(len, index)) = stack.last() {
            if memo.contains_key(&(len, index)) {
                stack.pop();
                continue;
            }
            let Some((older, write)) = self
                .next_write(pool, len, index)
                .and_then(|position| Some((position, self.chain.get(position)?.clone())))
            else {
                let byte = base_byte(pool, &self.bytes, &self.symbolic, base, index);
                memo.insert((len, index), byte);
                stack.pop();
                continue;
            };
            let (in_range, inside) = match write {
                Write::Word { offset, value } => {
                    let (in_range, k) = offset_in(pool, index, offset, Size::Word);
                    let picked = well_sorted(pool.bin(BinOp::Byte, k, value));
                    (
                        in_range,
                        Inside::Byte(well_sorted(pool.extract(7, 0, picked))),
                    )
                }
                Write::Byte { offset, value } => {
                    let (in_range, _) = offset_in(pool, index, offset, Size::One);
                    (in_range, Inside::Byte(value))
                }
                Write::Copy {
                    dst,
                    size,
                    src,
                    source,
                } => {
                    let (in_range, k) = offset_in(pool, index, dst, Size::Expr(size));
                    let from = well_sorted(pool.bin(BinOp::Add, src, k));
                    match source {
                        Source::Array { array, size } => (
                            in_range,
                            Inside::Byte(array_byte(pool, array, size, src, from)),
                        ),
                        Source::Memory => (in_range, Inside::Memory(from)),
                        Source::Returned(returned) => {
                            (in_range, Inside::Byte(returned.byte(pool, from, facts)))
                        }
                        Source::Passed(input) => (
                            in_range,
                            Inside::Byte(input.byte_or_zero(pool, from, facts)),
                        ),
                    }
                }
            };
            let in_range_value = pool
                .bool_value(in_range)
                .or_else(|| facts.truth(pool, in_range));
            // A condition the path decides but that isn't constant leaves the `ite` below
            // unfolded, so a byte the write can't cover never looks at the write.
            let inside = match inside {
                Inside::Byte(_) | Inside::Memory(_) if in_range_value == Some(false) => None,
                Inside::Byte(byte) => Some(byte),
                Inside::Memory(from) => {
                    if let Some(&byte) = memo.get(&(older, from)) {
                        Some(byte)
                    } else {
                        stack.push((older, from));
                        continue;
                    }
                }
            };
            let outside = if in_range_value == Some(true) {
                None
            } else if let Some(&byte) = memo.get(&(older, index)) {
                Some(byte)
            } else {
                stack.push((older, index));
                continue;
            };
            let byte = match (inside, outside) {
                (Some(inside), Some(outside)) => well_sorted(pool.ite(in_range, inside, outside)),
                (Some(byte), None) | (None, Some(byte)) => byte,
                (None, None) => unreachable!("a condition can't fold both ways"),
            };
            memo.insert((len, index), byte);
            stack.pop();
        }
        #[expect(
            clippy::expect_used,
            reason = "the loop ends only once the first read is memoized"
        )]
        let byte = *memo.get(&(top, index)).expect("the requested byte");
        byte
    }

    /// The word at the symbolic `offset`, in one walk of the chain from the newest write
    /// where a read of 32 bytes would walk it 32 times. A write the path keeps clear of
    /// the word is passed; one it places exactly over the word ends the walk; any other
    /// becomes one word-level merge over what lies below it. Only a copy that may cover
    /// part of the word falls back to bytes, and only for the writes from it down.
    fn word_in(
        &self,
        pool: &mut ExprPool,
        offset: ExprId,
        base: ExprId,
        facts: &mut impl Bounds,
    ) -> ExprId {
        let mut layers = Vec::new();
        let mut offset = offset;
        let mut len = self.chain.len();
        let below = loop {
            let Some((position, write)) = len
                .checked_sub(1)
                .and_then(|position| Some((position, self.chain.get(position)?.clone())))
            else {
                break self.bytes_from(pool, 0, offset, base, facts);
            };
            len = position;
            match write {
                Write::Word { offset: at, value } => {
                    let same = well_sorted(pool.eq(offset, at));
                    if decide(pool, facts, same) == Some(true) {
                        break value;
                    }
                    let past = well_sorted(pool.bin(BinOp::Sub, offset, at));
                    // Within the memory limit nothing wraps, so the words share a byte
                    // exactly when `offset - at` is in (-32, 32).
                    let shifted = word_const(pool, 31);
                    let shifted = well_sorted(pool.bin(BinOp::Add, past, shifted));
                    let span = word_const(pool, 63);
                    let overlap = well_sorted(pool.ult(shifted, span));
                    if decide(pool, facts, overlap) == Some(false) {
                        continue;
                    }
                    layers.push(Layer::Word { past, value });
                }
                Write::Byte { offset: at, value } => {
                    let ahead = well_sorted(pool.bin(BinOp::Sub, at, offset));
                    let thirty_two = word_const(pool, 32);
                    let inside = well_sorted(pool.ult(ahead, thirty_two));
                    if decide(pool, facts, inside) == Some(false) {
                        continue;
                    }
                    layers.push(Layer::Byte { ahead, value });
                }
                Write::Copy {
                    dst,
                    size,
                    src,
                    source,
                } => {
                    let into = well_sorted(pool.bin(BinOp::Sub, offset, dst));
                    let thirty_two = word_const(pool, 32);
                    let end = well_sorted(pool.bin(BinOp::Add, into, thirty_two));
                    let past_size = well_sorted(pool.ult(size, end));
                    let starts_in = well_sorted(pool.ult(into, size));
                    let not_past = well_sorted(pool.not(past_size));
                    let covers = well_sorted(pool.and(starts_in, not_past));
                    if decide(pool, facts, covers) == Some(true) {
                        let from = well_sorted(pool.bin(BinOp::Add, src, into));
                        match source {
                            Source::Memory => {
                                offset = from;
                                continue;
                            }
                            Source::Array { array, size } => {
                                break word_from(pool, from, |pool, at| {
                                    array_byte(pool, array, size, src, at)
                                });
                            }
                            Source::Returned(returned) => {
                                break word_from(pool, from, |pool, at| {
                                    returned.byte(pool, at, facts)
                                });
                            }
                            Source::Passed(input) => {
                                break word_from(pool, from, |pool, at| {
                                    input.byte_or_zero(pool, at, facts)
                                });
                            }
                        }
                    }
                    let ahead = well_sorted(pool.bin(BinOp::Sub, dst, offset));
                    let starts_ahead = well_sorted(pool.ult(ahead, thirty_two));
                    let overlap = well_sorted(pool.or(starts_in, starts_ahead));
                    if decide(pool, facts, overlap) == Some(false) {
                        continue;
                    }
                    break self.bytes_from(pool, position + 1, offset, base, facts);
                }
            }
        };
        let mut word = below;
        for layer in layers.into_iter().rev() {
            word = layer.over(pool, word);
        }
        word
    }

    /// The 32 bytes at `offset` in the state of the first `top` writes, as a word.
    fn bytes_from(
        &self,
        pool: &mut ExprPool,
        top: usize,
        offset: ExprId,
        base: ExprId,
        facts: &mut impl Bounds,
    ) -> ExprId {
        word_from(pool, offset, |pool, at| {
            self.byte_in(pool, top, at, Some(base), facts)
        })
    }

    /// The base as an array, if a read at `index` needs one: only a symbolic index does.
    fn base_array(&mut self, pool: &mut ExprPool, index: ExprId) -> Option<ExprId> {
        if pool.const_value(index).is_some() && !self.symbolic_reads {
            return None;
        }
        Some(self.array(pool))
    }

    /// The base as an array, built once until it changes.
    fn array(&mut self, pool: &mut ExprPool) -> ExprId {
        if let Some(array) = self.array {
            return array;
        }
        let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
        let mut array = well_sorted(pool.const_array(Width::WORD, zero));
        for (i, &byte) in self.bytes.iter().enumerate() {
            let value = match self.symbolic.get(&i) {
                Some(&expr) => expr,
                None if byte == 0 => continue,
                None => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
            };
            let at = pool.word(U256::from(i));
            array = well_sorted(pool.store(array, at, value));
        }
        self.array = Some(array);
        array
    }
}

/// A write a word read can't place clear of the word or exactly over it, kept to merge
/// over the word below it.
enum Layer {
    /// A word stored `past` bytes before the read's offset, in (-32, 32) where it overlaps.
    Word { past: ExprId, value: ExprId },
    /// A byte stored `ahead` bytes after the read's offset, below 32 where it is inside.
    Byte { ahead: ExprId, value: ExprId },
}

impl Layer {
    /// The word read through this write, over `below`, the word read without it.
    fn over(&self, pool: &mut ExprPool, below: ExprId) -> ExprId {
        let thirty_two = word_const(pool, 32);
        match *self {
            Layer::Word { past, value } => {
                // Offsets the path keeps 32-aligned overlap only where they are equal.
                if pool.known_zero(past, 4, 0) {
                    let zero = word_const(pool, 0);
                    let same = well_sorted(pool.eq(past, zero));
                    return well_sorted(pool.ite(same, value, below));
                }
                // The read starts `past` bytes into the stored word: its first bytes are
                // the stored word's last, its last `past` bytes are below's.
                let later = merge(pool, BinOp::Shl, past, value, below);
                let zero = word_const(pool, 0);
                let ahead = well_sorted(pool.bin(BinOp::Sub, zero, past));
                // The stored word starts `ahead` bytes into the read.
                let earlier = merge(pool, BinOp::Shr, ahead, value, below);
                let is_later = well_sorted(pool.ult(past, thirty_two));
                let is_earlier = well_sorted(pool.ult(ahead, thirty_two));
                let either = well_sorted(pool.ite(is_earlier, earlier, below));
                well_sorted(pool.ite(is_later, later, either))
            }
            Layer::Byte { ahead, value } => {
                let thirty_one = word_const(pool, 31);
                let from_low = well_sorted(pool.bin(BinOp::Sub, thirty_one, ahead));
                let byte = well_sorted(pool.zero_extend(248, value));
                let ff = word_const(pool, 0xff);
                let three = word_const(pool, 3);
                let bits = well_sorted(pool.bin(BinOp::Shl, three, from_low));
                let placed = well_sorted(pool.bin(BinOp::Shl, bits, byte));
                let slot = well_sorted(pool.bin(BinOp::Shl, bits, ff));
                let cleared = well_sorted(pool.bv_not(slot));
                let kept = well_sorted(pool.bin(BinOp::And, below, cleared));
                let merged = well_sorted(pool.bin(BinOp::Or, kept, placed));
                let inside = well_sorted(pool.ult(ahead, thirty_two));
                well_sorted(pool.ite(inside, merged, below))
            }
        }
    }
}

/// `value` moved `bytes` bytes by `shift`, with `below`'s bytes where it moved out of
/// the word; `bytes` is below 32 wherever the result is used.
fn merge(pool: &mut ExprPool, shift: BinOp, bytes: ExprId, value: ExprId, below: ExprId) -> ExprId {
    let three = word_const(pool, 3);
    let bits = well_sorted(pool.bin(BinOp::Shl, three, bytes));
    let moved = well_sorted(pool.bin(shift, bits, value));
    let all = pool.word(U256::MAX);
    let mask = well_sorted(pool.bin(shift, bits, all));
    let cleared = well_sorted(pool.bv_not(mask));
    let kept = well_sorted(pool.bin(BinOp::And, below, cleared));
    well_sorted(pool.bin(BinOp::Or, moved, kept))
}

/// The word of the 32 bytes `byte` gives at `offset` and after, first byte highest.
fn word_from(
    pool: &mut ExprPool,
    offset: ExprId,
    mut byte: impl FnMut(&mut ExprPool, ExprId) -> ExprId,
) -> ExprId {
    let bytes: Vec<Byte> = (0..32u8)
        .map(|i| {
            let delta = word_const(pool, i.into());
            let at = well_sorted(pool.bin(BinOp::Add, offset, delta));
            let read = byte(pool, at);
            word::byte_of(pool, read)
        })
        .collect();
    word::from_bytes(pool, &bytes).expr(pool)
}

/// `cond`'s value if it folds or the path decides it.
fn decide(pool: &ExprPool, facts: &mut impl Bounds, cond: ExprId) -> Option<bool> {
    pool.bool_value(cond).or_else(|| facts.truth(pool, cond))
}

fn word_const(pool: &mut ExprPool, value: u64) -> ExprId {
    pool.word(U256::from(value))
}

/// What a write holds at an index it covers.
enum Inside {
    Byte(ExprId),
    /// Older memory at this index.
    Memory(ExprId),
}

#[derive(Clone, Copy)]
enum Size {
    One,
    Word,
    Expr(ExprId),
}

/// Whether `index` falls in the `size` bytes at `offset`, and its distance from
/// `offset`. Offsets and sizes are within the memory limit, so `index - offset` is below
/// `size` exactly when the index is in range.
fn offset_in(pool: &mut ExprPool, index: ExprId, offset: ExprId, size: Size) -> (ExprId, ExprId) {
    let k = well_sorted(pool.bin(BinOp::Sub, index, offset));
    let size = match size {
        Size::One => pool.word(U256::from(1u8)),
        Size::Word => pool.word(U256::from(32u8)),
        Size::Expr(size) => size,
    };
    (well_sorted(pool.ult(k, size)), k)
}

/// Byte `from` of `array`, zero at or past `size` and where `from` wrapped below `src`.
fn array_byte(
    pool: &mut ExprPool,
    array: ExprId,
    size: ExprId,
    src: ExprId,
    from: ExprId,
) -> ExprId {
    let zero = well_sorted(pool.bv_const(U256::ZERO, Width::BYTE));
    let below_size = well_sorted(pool.ult(from, size));
    let wrapped = well_sorted(pool.ult(from, src));
    let not_wrapped = well_sorted(pool.not(wrapped));
    let in_range = well_sorted(pool.and(below_size, not_wrapped));
    let read = well_sorted(pool.select(array, from));
    well_sorted(pool.ite(in_range, read, zero))
}

/// The base's byte at `index`: from the vector and overlay if the index is concrete,
/// else from their array.
fn base_byte(
    pool: &mut ExprPool,
    bytes: &[u8],
    symbolic: &OrdMap<usize, ExprId>,
    array: Option<ExprId>,
    index: ExprId,
) -> ExprId {
    if let Some(at) = pool.const_value(index) {
        let at = usize::try_from(at).ok();
        if let Some(&expr) = at.and_then(|at| symbolic.get(&at)) {
            return expr;
        }
        let byte = at.and_then(|at| bytes.get(at)).copied().unwrap_or(0);
        return well_sorted(pool.bv_const(U256::from(byte), Width::BYTE));
    }
    #[expect(
        clippy::expect_used,
        reason = "base_array builds the array for every symbolic index"
    )]
    let array = array.expect("an array for a symbolic index");
    well_sorted(pool.select(array, index))
}

/// How many values a symbolic offset may take for a read to be the choice between the
/// reads at each, as for `actors[entropy % actors.length]`: within it, every value is
/// covered exactly and the read needs no array. A cheat's argument splits the path into as many.
pub(crate) const ENUMERATED_OFFSETS: usize = 16;

/// The values a symbolic `offset` can take, if there are a few.
fn offsets(pool: &ExprPool, offset: Word) -> Option<Vec<U256>> {
    let Word::Symbolic(id) = offset else {
        return None;
    };
    pool.values(id, ENUMERATED_OFFSETS)
}

/// The one of `reads` at the position of `offset`'s value in `values`. The last read
/// needs no condition, as `offset` takes no value outside them.
fn choose(pool: &mut ExprPool, offset: Word, values: &[U256], reads: &[ExprId]) -> ExprId {
    let offset = offset.expr(pool);
    #[expect(
        clippy::expect_used,
        reason = "a set of values has at least one, and each has a read"
    )]
    let (&last, rest) = reads.split_last().expect("a read for each value");
    rest.iter()
        .zip(values)
        .rev()
        .fold(last, |other, (&read, &value)| {
            let at = pool.word(value);
            let here = well_sorted(pool.eq(offset, at));
            well_sorted(pool.ite(here, read, other))
        })
}

fn byte_expr(pool: &mut ExprPool, byte: Byte) -> ExprId {
    match byte {
        Byte::Concrete(byte) => well_sorted(pool.bv_const(U256::from(byte), Width::BYTE)),
        Byte::Symbolic(expr) => expr,
    }
}

fn max(pool: &mut ExprPool, a: ExprId, b: ExprId) -> ExprId {
    let less = well_sorted(pool.ult(a, b));
    well_sorted(pool.ite(less, b, a))
}

/// `x` rounded up to a multiple of 32; `x` is within the memory limit, so it can't wrap.
fn round_up(pool: &mut ExprPool, x: ExprId) -> ExprId {
    let thirty_one = pool.word(U256::from(31u8));
    let bumped = well_sorted(pool.bin(BinOp::Add, x, thirty_one));
    let mask = pool.word(!U256::from(31u8));
    well_sorted(pool.bin(BinOp::And, bumped, mask))
}

/// That `size` bytes at `offset` end within `limit`, in whole words, as a Bool. An
/// access of size zero touches nothing, so it is within the limit at any offset.
pub(crate) fn in_bounds(pool: &mut ExprPool, offset: Word, size: Word, limit: MemSize) -> ExprId {
    let (offset, size) = (offset.expr(pool), size.expr(pool));
    let limit = pool.word(U256::from(limit.0));
    // Each bound comes first, so the sum below can't wrap.
    let offset_fits = at_most(pool, offset, limit);
    let size_fits = at_most(pool, size, limit);
    let end = well_sorted(pool.bin(BinOp::Add, offset, size));
    let end = round_up(pool, end);
    let end_fits = at_most(pool, end, limit);
    let both = well_sorted(pool.and(offset_fits, size_fits));
    let fits = well_sorted(pool.and(both, end_fits));
    let zero = pool.word(U256::ZERO);
    let empty = well_sorted(pool.eq(size, zero));
    well_sorted(pool.or(empty, fits))
}

fn at_most(pool: &mut ExprPool, a: ExprId, b: ExprId) -> ExprId {
    let above = well_sorted(pool.ult(b, a));
    well_sorted(pool.not(above))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::alias::{NoFacts, PathFacts};
    use ouroboros_expr::{Evaluator, Model, Sort, Value};
    use proptest::prelude::*;

    fn word(value: u64) -> Word {
        Word::Concrete(U256::from(value))
    }

    /// One store at a symbolic offset, then `n` concrete stores elsewhere: a read at a
    /// concrete index that none of them covers must not pass each of them.
    fn after_unrelated_stores(pool: &mut ExprPool, n: u64) -> Memory {
        let mut memory = Memory::default();
        let offset =
            Word::Symbolic(pool.fresh_var("offset", ouroboros_expr::Sort::BitVec(Width::WORD)));
        let seven = word(7);
        memory.store_word(pool, offset, seven);
        for i in 0..n {
            let (at, value) = (word(32 * i), word(i));
            memory.store_word(pool, at, value);
        }
        memory
    }

    #[test]
    fn a_concrete_read_jumps_to_the_writes_that_can_cover_it() {
        let mut pool = ExprPool::new();
        let memory = after_unrelated_stores(&mut pool, 100);
        let top = memory.chain.len();
        let uncovered = pool.word(U256::from(0x1000u16));
        assert_eq!(
            memory.next_write(&pool, top, uncovered),
            Some(0),
            "the symbolic store"
        );
        let covered = pool.word(U256::from(32 * 40 + 5));
        assert_eq!(
            memory.next_write(&pool, top, covered),
            Some(41),
            "the store at 32 * 40"
        );
        // In the state before that store, the newest one covering byte 1285 is older.
        assert_eq!(memory.next_write(&pool, 41, covered), Some(0));
        // Long before that store, the newest one covering it is older still.
        assert_eq!(memory.next_write(&pool, 30, covered), Some(0));
        // Byte 32 is just past the store at 0: before the store at 32, nothing covers it.
        let at_end = pool.word(U256::from(32u8));
        assert_eq!(memory.next_write(&pool, 2, at_end), Some(0));
        let symbolic = pool.fresh_var("index", ouroboros_expr::Sort::BitVec(Width::WORD));
        assert_eq!(memory.next_write(&pool, top, symbolic), Some(top - 1));
        assert_eq!(memory.next_write(&pool, 0, uncovered), None);
    }

    #[test]
    fn a_symbolic_index_reads_concrete_bytes_from_before_the_chain() {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        memory
            .expand(MemSize(0), MemSize(64), MemSize(1 << 10))
            .unwrap();
        memory.write_concrete(MemSize(5), &[0xab, 0]);
        let offset = pool.fresh_var("offset", Sort::BitVec(Width::WORD));
        memory.store_word(&mut pool, Word::Symbolic(offset), word(0x77));
        let index = pool.fresh_var("index", Sort::BitVec(Width::WORD));
        let Byte::Symbolic(read) =
            memory.read(&mut pool, Word::Symbolic(index), 1, &mut NoFacts)[0]
        else {
            panic!("a read at a symbolic index is symbolic");
        };
        let var = |id| pool.free_vars(id).into_iter().next().unwrap();
        for (at, expected) in [(5u8, 0xabu8), (6, 0), (7, 0), (40, 0x77)] {
            let mut model = Model::new();
            let word = |value: u8| Value::word(U256::from(value));
            model.assign(&pool, var(offset), word(9)).unwrap();
            model.assign(&pool, var(index), word(at)).unwrap();
            let value = Evaluator::new(&pool, &model).eval(read);
            let byte = Value::Bv {
                value: U256::from(expected),
                width: Width::BYTE,
            };
            assert_eq!(value, byte, "byte {at}");
        }
    }

    /// The free memory pointer's word at 0x40 under a store at a symbolic offset the path
    /// keeps above it, as after an allocation of symbolic size: with the path's facts it
    /// reads back as stored, where alone the expressions leave a choice.
    #[test]
    fn a_read_below_a_symbolic_store_the_path_keeps_above_it_is_exact() {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        memory
            .expand(MemSize(0), MemSize(0x200), MemSize(1 << 10))
            .unwrap();
        memory.store_word(&mut pool, word(0x40), word(0x1234));
        let pointer = pool.fresh_var("pointer", Sort::BitVec(Width::WORD));
        memory.store_word(&mut pool, Word::Symbolic(pointer), word(0x77));
        let floor = pool.word(U256::from(0x80));
        let below = pool.ult(pointer, floor).unwrap();
        let above_floor = pool.not(below).unwrap();
        let ceiling = pool.word(U256::from(0x100));
        let above = pool.ult(ceiling, pointer).unwrap();
        let below_ceiling = pool.not(above).unwrap();
        let path = [above_floor, below_ceiling];
        let read = memory.read_word(&mut pool, word(0x40), &mut PathFacts::new(&path));
        assert_eq!(read, word(0x1234));
        let alone = memory.read_word(&mut pool, word(0x40), &mut NoFacts);
        assert!(alone.concrete().is_none());
    }

    /// Four words at 160, 192, 224 and 256, as `_getActors()` leaves them, and the
    /// offset `actors[x % 4]` reads them at.
    fn actors(pool: &mut ExprPool, memory: &mut Memory) -> (ExprId, Word) {
        memory
            .expand(MemSize(0), MemSize(288), MemSize(1 << 10))
            .unwrap();
        for i in 0..4 {
            memory.store_word(pool, word(160 + 32 * i), word(0xa0 + i));
        }
        let x = pool.fresh_var("x", Sort::BitVec(Width::WORD));
        let four = pool.word(U256::from(4u8));
        let pick = well_sorted(pool.bin(BinOp::Mod, x, four));
        let thirty_two = pool.word(U256::from(32u8));
        let scaled = well_sorted(pool.bin(BinOp::Mul, thirty_two, pick));
        let base = pool.word(U256::from(160u8));
        let offset = well_sorted(pool.bin(BinOp::Add, base, scaled));
        (x, Word::Symbolic(offset))
    }

    fn eval_word(pool: &ExprPool, read: Word, assign: &[(ExprId, u64)]) -> U256 {
        let Word::Symbolic(read) = read else {
            panic!("a read at a symbolic offset is symbolic");
        };
        let mut model = Model::new();
        for &(var, value) in assign {
            let var = pool.free_vars(var).into_iter().next().unwrap();
            model
                .assign(pool, var, Value::word(U256::from(value)))
                .unwrap();
        }
        let Value::Bv { value, width: _ } = Evaluator::new(pool, &model).eval(read) else {
            panic!("a word evaluates to a bitvector");
        };
        value
    }

    /// A read at an offset with a few values is the choice between the words at each,
    /// with no array for the solvers.
    #[test]
    fn a_read_at_a_few_offsets_chooses_between_their_words() {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        let (x, offset) = actors(&mut pool, &mut memory);
        let read = memory.read_word(&mut pool, offset, &mut NoFacts);
        let Word::Symbolic(id) = read else {
            panic!("the read depends on x");
        };
        assert!(
            matches!(pool.node(id), ouroboros_expr::Node::Ite(_, _, _)),
            "{:?}",
            pool.node(id)
        );
        assert!(memory.array.is_none(), "no array was built");
        for value in 0..8 {
            assert_eq!(
                eval_word(&pool, read, &[(x, value)]),
                U256::from(0xa0 + value % 4)
            );
        }
        let bytes = memory.read(&mut pool, offset, 32, &mut NoFacts);
        let by_bytes = word::from_bytes(&mut pool, &bytes);
        for value in 0..4 {
            assert_eq!(
                eval_word(&pool, by_bytes, &[(x, value)]),
                U256::from(0xa0 + value),
                "bytes at x {value}"
            );
        }
    }

    /// After a store at a symbolic offset starts the chain, a read at a few offsets
    /// still sees that store wherever it lands.
    #[test]
    fn a_read_at_a_few_offsets_sees_a_later_symbolic_store() {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        let (x, offset) = actors(&mut pool, &mut memory);
        let at = pool.fresh_var("at", Sort::BitVec(Width::WORD));
        memory.store_word(&mut pool, Word::Symbolic(at), word(0x77));
        let read = memory.read_word(&mut pool, offset, &mut NoFacts);
        for (value, at_value, expected) in
            [(1, 192, 0x77), (1, 224, 0xa1), (2, 224, 0x77), (3, 0, 0xa3)]
        {
            assert_eq!(
                eval_word(&pool, read, &[(x, value), (at, at_value)]),
                U256::from(expected),
                "x {value}, store at {at_value}"
            );
        }
    }

    #[test]
    fn a_later_store_over_the_same_bytes_takes_over() {
        let mut pool = ExprPool::new();
        let mut memory = after_unrelated_stores(&mut pool, 3);
        let (at, value) = (word(40), word(9));
        memory.store_word(&mut pool, at, value);
        let top = memory.chain.len();
        let index = pool.word(U256::from(45u8));
        assert_eq!(memory.next_write(&pool, top, index), Some(top - 1));
        assert_eq!(memory.next_write(&pool, top - 1, index), Some(2));
    }

    /// Two words stored at symbolic offsets the path keeps in ranges apart: a read at
    /// either is the word stored there, with no choice, though the offsets alone can't
    /// tell the writes apart.
    #[test]
    fn a_read_at_a_symbolic_offset_the_path_separates_is_exact() {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        memory
            .expand(MemSize(0), MemSize(0x400), MemSize(1 << 12))
            .unwrap();
        let x = pool.fresh_var("x", Sort::BitVec(Width::WORD));
        let y = pool.fresh_var("y", Sort::BitVec(Width::WORD));
        memory.store_word(&mut pool, Word::Symbolic(x), word(7));
        memory.store_word(&mut pool, Word::Symbolic(y), word(9));
        let below = |pool: &mut ExprPool, a: ExprId, b: u64| {
            let b = pool.word(U256::from(b));
            pool.ult(a, b).unwrap()
        };
        let x_low = below(&mut pool, x, 0x100);
        let y_low = below(&mut pool, y, 0x120);
        let y_high = pool.not(y_low).unwrap();
        let y_top = below(&mut pool, y, 0x200);
        let path = [x_low, y_high, y_top];
        let at_x = memory.read_word(&mut pool, Word::Symbolic(x), &mut PathFacts::new(&path));
        assert_eq!(at_x, word(7));
        let at_y = memory.read_word(&mut pool, Word::Symbolic(y), &mut PathFacts::new(&path));
        assert_eq!(at_y, word(9));
        let alone = memory.read_word(&mut pool, Word::Symbolic(x), &mut NoFacts);
        assert!(
            alone.concrete().is_none(),
            "without the path, y may overlap x"
        );
    }

    #[test]
    fn a_symbolic_word_read_back_where_it_was_written_is_itself() {
        let mut pool = ExprPool::new();
        let mut memory = Memory::default();
        memory
            .expand(MemSize(0), MemSize(0x400), MemSize(1 << 12))
            .unwrap();
        let x = pool.fresh_var("x", Sort::BitVec(Width::WORD));
        let v = pool.fresh_var("v", Sort::BitVec(Width::WORD));
        memory.store_word(&mut pool, Word::Symbolic(x), Word::Symbolic(v));
        let read = memory.read_word(&mut pool, Word::Symbolic(x), &mut NoFacts);
        assert_eq!(read, Word::Symbolic(v), "not 32 bytes of v joined again");
    }

    /// Where a write or read lands: a constant, or `x` or `y` plus a constant.
    #[derive(Clone, Copy, Debug)]
    enum At {
        Fixed(u8),
        X(u8),
        Y(u8),
    }

    /// One write of a random chain.
    #[derive(Clone, Debug)]
    enum Op {
        Word(At, Option<u64>),
        Byte(At, Option<u8>),
        /// A copy within memory: to, from, and a size that is `s` if `None`.
        Copy(At, At, Option<u8>),
    }

    fn at() -> impl Strategy<Value = At> {
        prop_oneof![
            (0u8..96).prop_map(At::Fixed),
            (0u8..64).prop_map(At::X),
            (0u8..64).prop_map(At::Y),
        ]
    }

    fn op() -> impl Strategy<Value = Op> {
        prop_oneof![
            3 => (at(), prop::option::of(any::<u64>())).prop_map(|(a, v)| Op::Word(a, v)),
            1 => (at(), prop::option::of(any::<u8>())).prop_map(|(a, v)| Op::Byte(a, v)),
            1 => (at(), at(), prop::option::of(0u8..64)).prop_map(|(d, s, n)| Op::Copy(d, s, n)),
        ]
    }

    /// The variables a random chain reads: `x`, `y`, a copy size `s`, and one value
    /// per symbolic write.
    struct Vars {
        x: ExprId,
        y: ExprId,
        s: ExprId,
        values: Vec<ExprId>,
    }

    fn place(pool: &mut ExprPool, vars: &Vars, at: At) -> Word {
        let (base, k) = match at {
            At::Fixed(k) => return word(k.into()),
            At::X(k) => (vars.x, k),
            At::Y(k) => (vars.y, k),
        };
        let k = pool.word(U256::from(k));
        Word::Symbolic(well_sorted(pool.bin(BinOp::Add, base, k)))
    }

    /// Memory after `ops`, every write going in the chain.
    fn chain_of(pool: &mut ExprPool, ops: &[Op]) -> (Memory, Vars) {
        let mut memory = Memory::default();
        memory
            .expand(MemSize(0), MemSize(512), MemSize(1 << 12))
            .unwrap();
        memory.write_concrete(
            MemSize(0),
            &(0..=255u8).cycle().take(512).collect::<Vec<_>>(),
        );
        let mut vars = Vars {
            x: pool.fresh_var("x", Sort::BitVec(Width::WORD)),
            y: pool.fresh_var("y", Sort::BitVec(Width::WORD)),
            s: pool.fresh_var("s", Sort::BitVec(Width::WORD)),
            values: Vec::new(),
        };
        // Starts the chain, so every write below is in it.
        let start = Word::Symbolic(vars.x);
        let zero = word(0);
        memory.copy_chained(pool, start, zero, zero, Source::Memory);
        for op in ops {
            match *op {
                Op::Word(at, value) => {
                    let at = place(pool, &vars, at);
                    let value = if let Some(v) = value {
                        word(v)
                    } else {
                        let v = pool.fresh_var("v", Sort::BitVec(Width::WORD));
                        vars.values.push(v);
                        Word::Symbolic(v)
                    };
                    memory.store_word(pool, at, value);
                }
                Op::Byte(at, value) => {
                    let at = place(pool, &vars, at);
                    let value = if let Some(v) = value {
                        Byte::Concrete(v)
                    } else {
                        let v = pool.fresh_var("b", Sort::BitVec(Width::BYTE));
                        vars.values.push(v);
                        Byte::Symbolic(v)
                    };
                    memory.store_byte(pool, at, value);
                }
                Op::Copy(dst, src, size) => {
                    let (dst, src) = (place(pool, &vars, dst), place(pool, &vars, src));
                    let size = size.map_or(Word::Symbolic(vars.s), |n| word(n.into()));
                    memory.copy_chained(pool, dst, size, src, Source::Memory);
                }
            }
        }
        (memory, vars)
    }

    fn eval(pool: &ExprPool, model: &Model, id: ExprId) -> U256 {
        let Value::Bv { value, width: _ } = Evaluator::new(pool, model).eval(id) else {
            panic!("a word evaluates to a bitvector");
        };
        value
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(512))]

        /// The one-walk word read is the 32 bytes read one at a time, whatever the chain
        /// and wherever the variables put its writes.
        #[test]
        fn a_word_read_in_one_walk_is_its_bytes(
            ops in prop::collection::vec(op(), 0..8),
            read in at(),
            values in prop::collection::vec((0u64..128, 0u64..128, 0u64..64), 4),
            words in prop::collection::vec(any::<u64>(), 8),
        ) {
            let mut pool = ExprPool::new();
            let (mut memory, vars) = chain_of(&mut pool, &ops);
            let offset = match read {
                At::Fixed(k) => {
                    let x = pool.word(U256::from(k));
                    Word::Symbolic(well_sorted(pool.bin(BinOp::Add, vars.y, x)))
                }
                At::X(_) | At::Y(_) => place(&mut pool, &vars, read),
            };
            let one_walk = memory.read_word(&mut pool, offset, &mut NoFacts).expr(&mut pool);
            let bytes = memory.read(&mut pool, offset, 32, &mut NoFacts);
            let by_bytes = word::from_bytes(&mut pool, &bytes).expr(&mut pool);
            for &(x, y, s) in &values {
                let mut model = Model::new();
                let var = |id| pool.free_vars(id).into_iter().next().unwrap();
                model.assign(&pool, var(vars.x), Value::word(U256::from(x))).unwrap();
                model.assign(&pool, var(vars.y), Value::word(U256::from(y))).unwrap();
                model.assign(&pool, var(vars.s), Value::word(U256::from(s))).unwrap();
                for (&v, &w) in vars.values.iter().zip(words.iter().cycle()) {
                    let value = if pool.sort(v) == Sort::BitVec(Width::BYTE) {
                        Value::Bv {
                            value: U256::from(w & 0xff),
                            width: Width::BYTE,
                        }
                    } else {
                        Value::word(U256::from(w) << 100usize | U256::from(w))
                    };
                    model.assign(&pool, var(v), value).unwrap();
                }
                prop_assert_eq!(
                    eval(&pool, &model, one_walk),
                    eval(&pool, &model, by_bytes),
                    "x {} y {} s {}", x, y, s
                );
            }
        }
    }
}
