use std::fmt;

use alloy_primitives::U256;

/// Bit width of a bitvector, from 1 to 256, so every constant fits in a [`U256`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Width(u16);

impl Width {
    pub const BYTE: Self = Self(8);
    pub const ADDRESS: Self = Self(160);
    pub const WORD: Self = Self(256);

    pub const fn new(bits: u16) -> Option<Self> {
        if bits >= 1 && bits <= 256 {
            Some(Self(bits))
        } else {
            None
        }
    }

    pub const fn bits(self) -> u16 {
        self.0
    }

    /// The largest value of this width: all `bits` low bits set.
    pub fn mask(self) -> U256 {
        U256::MAX >> (256 - usize::from(self.0))
    }

    /// The two's-complement sign bit of this width.
    pub fn sign_bit(self) -> U256 {
        U256::from(1u8) << (usize::from(self.0) - 1)
    }
}

impl fmt::Display for Width {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Sort {
    Bool,
    BitVec(Width),
    /// Total map from `index`-wide bitvectors to `value`-wide bitvectors: memory is
    /// 256 → 8, storage is 256 → 256.
    Array {
        index: Width,
        value: Width,
    },
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool => write!(f, "Bool"),
            Self::BitVec(w) => write!(f, "BitVec({w})"),
            Self::Array { index, value } => write!(f, "Array({index} -> {value})"),
        }
    }
}
