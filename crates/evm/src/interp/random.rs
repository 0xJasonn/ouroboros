//! forge's `vm.random*` cheats, and `vm.unixTime`, which reads the clock. Each call returns
//! a fresh symbolic value of its type, which covers every value forge's random number
//! generator can draw, or every time in milliseconds forge can return (below 2^128). So a PASS
//! holds whatever forge's seed gives, and a FAIL means that some value the generator could
//! return fails the test: forge, drawing one value from its fixed seed, may pass the same test.
//! The path records each value ([`Created::Random`]), so counterexamples name it and the replay
//! returns it.

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};

use super::cheat::{Ret, arg, cheatcode_error, concrete_arg, encode_bytes};
use super::{Config, Created, Exit, Halt, Machine, Next, StuckReason};
use crate::calldata::CALLDATA;
use crate::memory::Byte;
use crate::word::{self, Word, well_sorted};

/// A `vm.random*` overload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Random {
    /// `randomUint()`.
    Uint,
    /// `randomUint(min, max)`.
    UintRange,
    /// `randomUint(bits)`.
    UintBits,
    /// `randomInt()`.
    Int,
    /// `randomInt(bits)`.
    IntBits,
    Address,
    Bool,
    /// `randomBytes(len)`.
    Bytes,
    Bytes4,
    Bytes8,
    UnixTime,
}

impl Random {
    /// The cheat's name, as forge puts it before its errors.
    pub fn name(self) -> &'static str {
        match self {
            Self::Uint | Self::UintRange | Self::UintBits => "randomUint",
            Self::Int | Self::IntBits => "randomInt",
            Self::Address => "randomAddress",
            Self::Bool => "randomBool",
            Self::Bytes => "randomBytes",
            Self::Bytes4 => "randomBytes4",
            Self::Bytes8 => "randomBytes8",
            Self::UnixTime => "unixTime",
        }
    }
}

/// What a `random` cheat does with concrete arguments, for a replay that takes the value the
/// path drew.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Draw {
    /// It reverts with forge's error.
    Refused(&'static str),
    /// A zero-bit number: 0, with nothing drawn.
    Zero,
    /// It returns the word drawn, which must be one of these.
    Word(Fits),
    /// `randomBytes(len)`: the bytes drawn.
    Bytes(U256),
}

/// The words a `random` cheat can return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fits {
    Any,
    /// Below `2^bits`.
    Unsigned(u16),
    /// A `bits`-bit signed number, sign-extended.
    Signed(u16),
    /// In `[min, max]`.
    Range(U256, U256),
    /// A `bytesN` of `bits` bits, left-aligned in the word.
    Aligned(u16),
}

impl Fits {
    pub fn holds(self, value: U256) -> bool {
        match self {
            Self::Any => true,
            Self::Unsigned(bits) => value >> usize::from(bits) == U256::ZERO,
            Self::Signed(bits) => {
                let shift = 256 - usize::from(bits);
                (value << shift).arithmetic_shr(shift) == value
            }
            Self::Range(min, max) => min <= value && value <= max,
            Self::Aligned(bits) => value << usize::from(bits) == U256::ZERO,
        }
    }

    /// One of the words, picked by `random`: each is as likely as another when it is any word.
    pub fn pick(self, random: U256) -> U256 {
        match self {
            Self::Any => random,
            Self::Unsigned(bits) => random >> (256 - usize::from(bits)),
            Self::Signed(bits) => random.arithmetic_shr(256 - usize::from(bits)),
            Self::Range(min, max) => {
                let size = (max - min).wrapping_add(U256::ONE);
                if size.is_zero() {
                    random
                } else {
                    min + random % size
                }
            }
            Self::Aligned(bits) => {
                let shift = 256 - usize::from(bits);
                random >> shift << shift
            }
        }
    }
}

impl Random {
    /// What the cheat does with the arguments `word(0)` and `word(1)`, as forge 1.9.0 and
    /// `Machine::random_cheat` check them.
    pub fn draw(self, word: impl Fn(usize) -> U256) -> Draw {
        let bits = || u16::try_from(word(0)).ok().filter(|&bits| bits <= 256);
        match self {
            Self::Uint | Self::Int => Draw::Word(Fits::Any),
            Self::UintBits | Self::IntBits => match bits() {
                None => Draw::Refused("number of bits cannot exceed 256"),
                Some(0) => Draw::Zero,
                Some(bits) if self == Self::UintBits => Draw::Word(Fits::Unsigned(bits)),
                Some(bits) => Draw::Word(Fits::Signed(bits)),
            },
            Self::UintRange if word(1) < word(0) => {
                Draw::Refused("min must be less than or equal to max")
            }
            Self::UintRange => Draw::Word(Fits::Range(word(0), word(1))),
            Self::Address => Draw::Word(Fits::Unsigned(160)),
            Self::Bool => Draw::Word(Fits::Unsigned(1)),
            Self::Bytes => Draw::Bytes(word(0)),
            Self::Bytes4 => Draw::Word(Fits::Aligned(32)),
            Self::Bytes8 => Draw::Word(Fits::Aligned(64)),
            Self::UnixTime => Draw::Word(Fits::Unsigned(128)),
        }
    }
}

/// When `randomUint(min, max)` reverts, for its `args`: `max < min`.
pub(super) fn reversed_range(pool: &mut ExprPool, args: &[Byte]) -> ExprId {
    let min = arg(pool, args, 0).expr(pool);
    let max = arg(pool, args, 1).expr(pool);
    well_sorted(pool.ult(max, min))
}

impl Machine {
    /// `random` with `args`: a fresh value, or forge's error for arguments it rejects. For
    /// `randomUint(min, max)`, [`Self::validity_split`] decided already whether the range is
    /// empty.
    pub(super) fn random_cheat(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        random: Random,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let revert = |message: &str| cheatcode_error(&format!("vm.{}: {message}", random.name()));
        let (value, len) = match random {
            Random::Uint | Random::Int => (pool.fresh_var(random.name(), word_sort()), None),
            Random::UintBits | Random::IntBits => {
                let bits = concrete_arg(pool, args, 0)?;
                let Some(bits) = u16::try_from(bits).ok().filter(|&bits| bits <= 256) else {
                    let data = revert("number of bits cannot exceed 256");
                    return self.cheat_return(pool, ret, data, false);
                };
                // A zero-bit number is 0, with nothing to choose.
                let Some(width) = Width::new(bits) else {
                    let data = U256::ZERO.to_be_bytes::<32>().map(Byte::Concrete).to_vec();
                    return self.cheat_return(pool, ret, data, true);
                };
                let var = pool.fresh_var(random.name(), Sort::BitVec(width));
                let wide = well_sorted(pool.zero_extend(256 - bits, var));
                let mut value = Word::from_expr(pool, wide);
                if random == Random::IntBits && width != Width::WORD {
                    // Up to the top bits and back, copying the sign bit.
                    let shift = Word::Concrete(U256::from(256 - bits));
                    value = word::bin(pool, BinOp::Shl, shift, value);
                    value = word::bin(pool, BinOp::Sar, shift, value);
                }
                (value.expr(pool), None)
            }
            Random::UintRange => {
                let reversed = reversed_range(pool, args);
                match self.decided(pool, reversed) {
                    Some(true) => {
                        let data = revert("min must be less than or equal to max");
                        return self.cheat_return(pool, ret, data, false);
                    }
                    Some(false) => {}
                    // The call split on it already.
                    None => return Err(Exit::Stuck(StuckReason::SymbolicCheatArgument)),
                }
                let min = arg(pool, args, 0).expr(pool);
                let max = arg(pool, args, 1).expr(pool);
                let value = pool.fresh_var(random.name(), word_sort());
                self.created.push_back(Created::Random {
                    cheat: random.name(),
                    value,
                    len: None,
                });
                let below = well_sorted(pool.ult(value, min));
                let above = well_sorted(pool.ult(max, value));
                let outside = well_sorted(pool.or(below, above));
                let within = well_sorted(pool.not(outside));
                let data = word::to_bytes(pool, Word::from_expr(pool, value));
                self.cheat_return(pool, ret, data, true)?;
                // Satisfiable once the range isn't empty, so not one of the test's own
                // assumptions.
                return Ok(Next::Assume {
                    cond: within,
                    own: false,
                });
            }
            Random::Address => (fresh_random(pool, random, Width::ADDRESS), None),
            Random::Bool => (fresh_random(pool, random, bool_width()), None),
            Random::UnixTime => (fresh_random(pool, random, bits_width(128)), None),
            Random::Bytes4 | Random::Bytes8 => {
                // Left-aligned, as a `bytesN` is in a word.
                let bits = if random == Random::Bytes4 { 32 } else { 64 };
                let var = pool.fresh_var(random.name(), Sort::BitVec(bits_width(bits)));
                let zeros = well_sorted(pool.bv_const(U256::ZERO, bits_width(256 - bits)));
                (well_sorted(pool.concat(var, zeros)), None)
            }
            Random::Bytes => {
                let len = concrete_arg(pool, args, 0)?;
                // Past the memory cap, the bytes couldn't be copied anywhere.
                let len = usize::try_from(len)
                    .ok()
                    .filter(|&len| len <= config.memory_limit.get())
                    .ok_or(Exit::Halt(Halt::MemoryLimit))?;
                (pool.fresh_var(random.name(), CALLDATA), Some(len))
            }
        };
        self.created.push_back(Created::Random {
            cheat: random.name(),
            value,
            len,
        });
        let data = match len {
            Some(len) => {
                let mut bytes = Vec::with_capacity(len);
                for index in 0..len {
                    let index = pool.word(U256::from(index));
                    let byte = well_sorted(pool.select(value, index));
                    bytes.push(word::byte_of(pool, byte));
                }
                encode_bytes(&bytes)
            }
            None => word::to_bytes(pool, Word::from_expr(pool, value)),
        };
        self.cheat_return(pool, ret, data, true)
    }
}

/// A fresh `width`-bit value, zero-extended to a word.
fn fresh_random(pool: &mut ExprPool, random: Random, width: Width) -> ExprId {
    let var = pool.fresh_var(random.name(), Sort::BitVec(width));
    well_sorted(pool.zero_extend(256 - width.bits(), var))
}

fn word_sort() -> Sort {
    Sort::BitVec(Width::WORD)
}

fn bool_width() -> Width {
    bits_width(1)
}

#[expect(
    clippy::expect_used,
    reason = "called only with constant widths within 1..=256"
)]
fn bits_width(bits: u16) -> Width {
    Width::new(bits).expect("a width within 1..=256")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_picked_word_is_one_of_the_words() {
        let words = [
            U256::ZERO,
            U256::ONE,
            U256::MAX,
            U256::MAX >> 1,
            U256::MAX << 200,
        ];
        let n = |value: u64| U256::from(value);
        for fits in [
            Fits::Any,
            Fits::Unsigned(1),
            Fits::Unsigned(160),
            Fits::Unsigned(256),
            Fits::Signed(1),
            Fits::Signed(8),
            Fits::Signed(256),
            Fits::Range(n(5), n(5)),
            Fits::Range(n(5), n(9)),
            Fits::Range(U256::ZERO, U256::MAX),
            Fits::Range(U256::MAX - n(1), U256::MAX),
            Fits::Aligned(32),
        ] {
            for word in words {
                assert!(fits.holds(fits.pick(word)), "{fits:?} {word}");
            }
        }
        assert_eq!(Fits::Range(n(5), n(9)).pick(n(7)), n(7));
        assert_eq!(Fits::Any.pick(n(7)), n(7));
    }
}
