//! Which storage a path read and wrote, which way its `JUMPI`s went and how far its
//! comparisons were from going the other way, for ordering an invariant search by data
//! flow: a write in one call that a later call reads links the two.
//!
//! The lists are shared between the paths a fork makes, so forking costs no copy. They are
//! kept only when [`crate::Config::access`] asks for it, and their keys are expressions in
//! the pool that explored the path.

use alloy_primitives::{Address, U256};
use imbl::Vector;
use ouroboros_expr::{BinOp, ExprId};

use crate::program::Pc;
use crate::word::Word;

/// A storage slot: the account whose storage it is, and the key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub account: Address,
    pub key: Word,
}

/// One `JUMPI` a path ran: the account whose storage its frame uses (the caller's in a
/// `DELEGATECALL`), as [`crate::Exploration::forks`] names it, the account whose code it
/// is, its pc, and whether it jumped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Branch {
    pub account: Address,
    pub code: Address,
    pub pc: Pc,
    pub jumped: bool,
}

/// One comparison of concrete words a path ran (`LT`, `GT`, `SLT`, `SGT`, `EQ` or
/// `ISZERO`): where, how it came out, and how far its operands were from the other
/// outcome, as fuzzers measure branch distance. The distance is at least 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Comparison {
    pub account: Address,
    pub pc: Pc,
    pub held: bool,
    pub distance: U256,
}

/// What a comparison asks of its operands, in the order it takes them.
#[derive(Clone, Copy, Debug)]
pub enum Relation {
    /// Unsigned less than.
    Lt,
    /// Signed less than.
    Slt,
    Eq,
}

impl Relation {
    /// Whether `a` and `b` are related, and how far they are from the other answer: how
    /// much one operand must move for it to flip.
    pub fn distance(self, a: U256, b: U256) -> (bool, U256) {
        // Flipping the sign bit orders two's complement words as unsigned ones.
        let signed = |word: U256| word ^ (U256::from(1u8) << 255);
        let less = |a: U256, b: U256| {
            if a < b {
                (true, b - a)
            } else {
                (false, (a - b).saturating_add(U256::from(1u8)))
            }
        };
        match self {
            Self::Lt => less(a, b),
            Self::Slt => less(signed(a), signed(b)),
            Self::Eq if a == b => (true, U256::from(1u8)),
            // An operand moves by wrapping steps, so the shorter way round the word.
            Self::Eq => (false, a.wrapping_sub(b).min(b.wrapping_sub(a))),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Access {
    /// Each `SLOAD`, in order, also in calls that failed: what they read still decided what
    /// they did.
    pub reads: Vector<Slot>,
    /// Each `SSTORE` that changed what its slot reads, in order. A failed call's are
    /// dropped with the writes it made, and a failed transaction keeps none, as its state
    /// keeps none.
    pub writes: Vector<Slot>,
    /// Each `JUMPI`, in order: those with a concrete condition, and each side of a fork.
    pub branches: Vector<Branch>,
    /// Each comparison of two concrete words, in order, also in calls that failed.
    pub comparisons: Vector<Comparison>,
}

/// Which wraps [`crate::Config::wraps`] records: past `2^256` or below zero as unsigned
/// words, or out of the signed range as two's-complement ones. Bytecode doesn't say which a
/// word is, so the reader of a contract chooses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Wraps {
    Unsigned,
    Signed,
}

/// An arithmetic instruction that may wrap ([`crate::Path::wraps`]): the code and `pc` it
/// is at, the operation, the
/// condition on the path's inputs under which it wraps as [`Wraps`] chose, and the one under
/// which it wraps as the other kind of word. A path that rules the other out checked the
/// operation as that kind: its words aren't the kind chosen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wrap {
    pub code: Address,
    pub pc: Pc,
    pub op: BinOp,
    pub cond: ExprId,
    pub other: ExprId,
}
