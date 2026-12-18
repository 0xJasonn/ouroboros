use crate::Width;

/// Handle to an expression in an [`ExprPool`](crate::ExprPool). Children always have
/// smaller IDs than their parents, so ascending ID order is a topological order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub(crate) u32);

impl ExprId {
    /// The ID at `index`, which an ID of the pool gave.
    pub(crate) fn at(index: usize) -> Self {
        #[expect(
            clippy::expect_used,
            reason = "the index came from an ID, and IDs are u32"
        )]
        Self(u32::try_from(index).expect("a node's index fits in u32"))
    }

    pub fn index(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.0).expect("u32 fits in usize")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub(crate) u32);

impl VarId {
    pub fn index(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.0).expect("u32 fits in usize")
    }
}

/// An uninterpreted function, e.g. keccak or the result of a call to unknown code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FunId(pub(crate) u32);

impl FunId {
    pub fn index(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.0).expect("u32 fits in usize")
    }
}

/// A constant's value in its pool's table of constants, which holds each value once, so
/// equal values have equal IDs and a node stays small.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ConstId(pub(crate) u32);

impl ConstId {
    pub(crate) fn index(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.0).expect("u32 fits in usize")
    }
}

/// An application's arguments: a run in its pool's table of argument lists, which holds
/// each list once, so equal lists have equal handles and a node needs no allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Args {
    pub(crate) start: u32,
    pub(crate) len: u32,
}

impl Args {
    pub(crate) fn start(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.start).expect("u32 fits in usize")
    }

    pub fn len(self) -> usize {
        #[expect(
            clippy::expect_used,
            reason = "usize is at least 32 bits on every supported target"
        )]
        usize::try_from(self.len).expect("u32 fits in usize")
    }

    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/// Binary bitvector operators with EVM semantics (see [`crate::evm`]). Operands are in
/// EVM stack order: `Shl(shift, value)`, `Byte(i, x)`, `SignExtend(b, x)`, `Exp(base, exponent)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Div,
    SDiv,
    Mod,
    SMod,
    Exp,
    Shl,
    Shr,
    Sar,
    Byte,
    SignExtend,
}

impl BinOp {
    pub fn is_commutative(self) -> bool {
        match self {
            Self::Add | Self::Mul | Self::And | Self::Or | Self::Xor => true,
            Self::Sub
            | Self::Div
            | Self::SDiv
            | Self::Mod
            | Self::SMod
            | Self::Exp
            | Self::Shl
            | Self::Shr
            | Self::Sar
            | Self::Byte
            | Self::SignExtend => false,
        }
    }

    /// Operators whose semantics only exist for 256-bit words (signed division, shifts
    /// by up to 256, byte indexing). The rest work at any width, modulo 2^width.
    pub fn is_word_only(self) -> bool {
        match self {
            Self::Add | Self::Sub | Self::Mul | Self::And | Self::Or | Self::Xor => false,
            Self::Div
            | Self::SDiv
            | Self::Mod
            | Self::SMod
            | Self::Exp
            | Self::Shl
            | Self::Shr
            | Self::Sar
            | Self::Byte
            | Self::SignExtend => true,
        }
    }
}

/// One expression, with its children as IDs. Values too large to keep inline (constants,
/// argument lists) live in pool tables, so a node is 16 bytes and `Copy`: traversals touch
/// a dense array, and interning a node never allocates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Bool(bool),
    /// See [`ExprPool::constant`](crate::ExprPool::constant).
    Const {
        value: ConstId,
        width: Width,
    },
    Var(VarId),
    Not(ExprId),
    And(ExprId, ExprId),
    Or(ExprId, ExprId),
    /// `Ite(cond, then, else)`, over any sort.
    Ite(ExprId, ExprId, ExprId),
    Eq(ExprId, ExprId),
    Ult(ExprId, ExprId),
    Slt(ExprId, ExprId),
    BvNot(ExprId),
    /// `CLZ` (EIP-7939, Osaka): leading zero bits of a word; 256 for zero.
    Clz(ExprId),
    Bin(BinOp, ExprId, ExprId),
    AddMod(ExprId, ExprId, ExprId),
    MulMod(ExprId, ExprId, ExprId),
    /// `MulHigh(a, b)`: the high word of the 512-bit product, `a * b / 2^256`.
    MulHigh(ExprId, ExprId),
    /// `MulDiv(a, b, d)`: the 512-bit product divided by `d`, modulo `2^256`; 0 for `d = 0`,
    /// as `DIV` gives.
    MulDiv(ExprId, ExprId, ExprId),
    /// `Concat(hi, lo)`.
    Concat(ExprId, ExprId),
    /// Bits `hi` down to `lo` of `arg`, inclusive.
    Extract {
        hi: u16,
        lo: u16,
        arg: ExprId,
    },
    ZeroExtend {
        by: u16,
        arg: ExprId,
    },
    /// The array mapping every `index`-wide key to `value`.
    ConstArray {
        index: Width,
        value: ExprId,
    },
    Select {
        array: ExprId,
        index: ExprId,
    },
    Store {
        array: ExprId,
        index: ExprId,
        value: ExprId,
    },
    /// See [`ExprPool::args`](crate::ExprPool::args).
    Apply {
        fun: FunId,
        args: Args,
    },
}

const _: () = assert!(
    size_of::<Node>() == 16,
    "a node is 16 bytes; see Node's docs"
);
