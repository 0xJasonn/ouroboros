use std::ops::{Add, Sub};

use crate::Rat;

/// `real + delta·δ` for a positive infinitesimal δ, ordered lexicographically. A strict bound
/// `x < c` is the bound `x ≤ c − δ`, so the simplex handles strict and non-strict bounds alike.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Delta {
    pub real: Rat,
    pub delta: Rat,
}

impl Delta {
    pub fn exact(real: Rat) -> Delta {
        Delta {
            real,
            delta: Rat::ZERO,
        }
    }

    /// `c − δ`, the bound for `x < c`.
    pub fn below(c: Rat) -> Delta {
        Delta {
            real: c,
            delta: -&Rat::ONE,
        }
    }

    /// `c + δ`, the bound for `x > c`.
    pub fn above(c: Rat) -> Delta {
        Delta {
            real: c,
            delta: Rat::ONE,
        }
    }

    pub fn scale(&self, k: &Rat) -> Delta {
        Delta {
            real: &self.real * k,
            delta: &self.delta * k,
        }
    }

    /// The value at a concrete `δ`.
    pub fn at(&self, delta: &Rat) -> Rat {
        &self.real + &(&self.delta * delta)
    }
}

impl Add for &Delta {
    type Output = Delta;
    fn add(self, other: &Delta) -> Delta {
        Delta {
            real: &self.real + &other.real,
            delta: &self.delta + &other.delta,
        }
    }
}

impl Sub for &Delta {
    type Output = Delta;
    fn sub(self, other: &Delta) -> Delta {
        Delta {
            real: &self.real - &other.real,
            delta: &self.delta - &other.delta,
        }
    }
}

const _: () = assert!(
    size_of::<Delta>() == 48,
    "a delta-rational is 48 bytes, two rationals"
);
