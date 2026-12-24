//! Words made by signed operations, held as their two's-complement values.
//!
//! As unsigned words, a negative factor brings a carry of up to `2^w − 1` multiples of `2^w`
//! into every product, and each signed operation splits on its operands' signs even where the
//! path fixes them. Either hid `(t / s − 1)·s ≤ t` for `t < 0` (Uniswap V3's tick `compress`)
//! and `1 / (1 / x) = x` for small `x` (ABDK's 64.64 numbers) from every racer of
//! [`crate::nia`]. Held as the values themselves, with a range that the path's comparisons
//! narrow, they are plain integer arithmetic, and an operand of known sign needs no case. The
//! unsigned word is made only where something reads it.

use std::rc::Rc;

use alloy_primitives::U256;
use ouroboros_arith::{Lit, Rat, Rel};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Node};
use rustc_hash::FxHashMap;

use super::{Backend, Lifter, Lin, Term, pow2, rat, width_of};

/// A word's two's-complement value.
#[derive(Clone, Debug)]
pub(super) struct Signed {
    value: Rc<Lin>,
    range: Range,
    /// Made by a signed operation, or by arithmetic on one, not read back from a word. A
    /// difference of unsigned words isn't: it could be read as signed, but its product by
    /// magnitudes hid Uniswap V2's rounding loss from every racer.
    native: bool,
}

impl Signed {
    /// The largest value, if none is negative.
    pub(super) fn upper(&self) -> Option<&Rat> {
        (!self.range.lo.is_negative()).then_some(&self.range.hi)
    }

    /// The `bits`-wide word this is under the back end's `values`.
    pub(super) fn word(&self, bits: u32, values: &[Rat]) -> Option<Rat> {
        let value = self.value.value(values)?;
        Some(if value.is_negative() {
            &value + &pow2(bits)
        } else {
            value
        })
    }
}

/// Every value from `lo` to `hi`.
#[derive(Clone, Debug)]
pub(super) struct Range {
    lo: Rat,
    hi: Rat,
}

impl Range {
    /// What `bits` bits hold.
    fn of_width(bits: u32) -> Range {
        let half = pow2(bits - 1);
        Range {
            lo: -&half,
            hi: &half - &Rat::ONE,
        }
    }

    /// From `−max` to `max`, or its half on one side of 0 for a known sign.
    fn of_magnitude(max: &Rat, sign: Sign) -> Range {
        Range {
            lo: if matches!(sign, Sign::Known(false)) {
                Rat::ZERO
            } else {
                -max
            },
            hi: if matches!(sign, Sign::Known(true)) {
                Rat::ZERO
            } else {
                max.clone()
            },
        }
    }

    /// From the smallest of `ends` to the largest.
    fn over(ends: impl IntoIterator<Item = Rat> + Clone) -> Range {
        Range {
            lo: ends.clone().into_iter().min().unwrap_or(Rat::ZERO),
            hi: ends.into_iter().max().unwrap_or(Rat::ZERO),
        }
    }

    fn meet(&self, other: &Range) -> Range {
        Range {
            lo: self.lo.clone().max(other.lo.clone()),
            hi: self.hi.clone().min(other.hi.clone()),
        }
    }

    fn contains(&self, other: &Range) -> bool {
        self.lo <= other.lo && other.hi <= self.hi
    }

    /// The largest magnitude.
    fn magnitude(&self) -> Rat {
        self.lo.abs().max(self.hi.abs())
    }
}

/// Whether a value is negated: where its range tells, and by the literal elsewhere.
#[derive(Clone, Copy, Debug)]
pub(super) enum Sign {
    Known(bool),
    Lit(Lit),
}

/// `value` as a two's-complement constant of `bits` bits.
fn signed_constant(value: U256, bits: u32) -> Rat {
    if value.bit(bits as usize - 1) {
        &rat(value) - &pow2(bits)
    } else {
        rat(value)
    }
}

/// The ranges that `conjuncts` give words by comparing them as signed with constants.
pub(super) fn compared(pool: &ExprPool, conjuncts: &[ExprId]) -> FxHashMap<ExprId, Range> {
    let mut ranges: FxHashMap<ExprId, Range> = FxHashMap::default();
    let mut open: Vec<(ExprId, bool)> = conjuncts.iter().map(|&c| (c, true)).collect();
    while let Some((id, holds)) = open.pop() {
        let node = *pool.node(id);
        if let Node::Not(a) = node {
            open.push((a, !holds));
        } else if let Node::And(a, b) = node
            && holds
        {
            open.extend([(a, true), (b, true)]);
        } else if let Node::Or(a, b) = node
            && !holds
        {
            open.extend([(a, false), (b, false)]);
        } else if let Node::Slt(a, b) = node {
            // `below + gap ≤ above`.
            let (below, above, gap) = if holds {
                (a, b, Rat::ONE)
            } else {
                (b, a, Rat::ZERO)
            };
            let bits = width_of(pool, a);
            let full = Range::of_width(bits);
            if let Some(least) = pool.const_value(below) {
                let lo = &signed_constant(least, bits) + &gap;
                let range = ranges.entry(above).or_insert_with(|| full.clone());
                range.lo = range.lo.clone().max(lo);
            }
            if let Some(most) = pool.const_value(above) {
                let hi = &signed_constant(most, bits) - &gap;
                let range = ranges.entry(below).or_insert(full);
                range.hi = range.hi.clone().min(hi);
            }
        }
    }
    ranges
}

impl<B: Backend> Lifter<'_, B> {
    fn is_native(&self, id: ExprId) -> bool {
        self.signed.get(&id).is_some_and(|signed| signed.native)
    }

    /// What the path and the bounds say of `id` as a signed value.
    fn known_range(&mut self, id: ExprId) -> Range {
        let bits = width_of(self.pool, id);
        let (half, modulus) = (pow2(bits - 1), pow2(bits));
        let upper = rat(self.upper(id));
        let lower = self.bounds.lower(self.pool, id).map_or(Rat::ZERO, rat);
        let range = if upper < half {
            Range {
                lo: lower,
                hi: upper,
            }
        } else if lower >= half {
            Range {
                lo: &lower - &modulus,
                hi: &upper - &modulus,
            }
        } else {
            Range::of_width(bits)
        };
        match self.compared.get(&id) {
            Some(compared) => range.meet(compared),
            None => range,
        }
    }

    fn range(&mut self, id: ExprId) -> Range {
        match self.signed.get(&id) {
            Some(signed) => signed.range.clone(),
            None => self.known_range(id),
        }
    }

    /// `id`'s signed value, read back from its word if no signed operation made it.
    pub(super) fn signed(&mut self, id: ExprId) -> Option<Signed> {
        if let Some(signed) = self.signed.get(&id) {
            return Some(signed.clone());
        }
        let word = self.int(id)?;
        let bits = width_of(self.pool, id);
        let (half, modulus) = (pow2(bits - 1), pow2(bits));
        let (value, range) = if let Some(value) = self.pool.const_value(id) {
            let value = signed_constant(value, bits);
            (Rc::new(Lin::constant(value.clone())), Range::over([value]))
        } else {
            let range = self.known_range(id);
            let edge = Lin::constant(half.clone());
            // The word's side of the sign is stated, since the comparison that gives it reads
            // the signed value, which from here on is that side.
            let value = if !range.lo.is_negative() {
                self.assert(&word.minus(&edge), Rel::Lt);
                word
            } else if range.hi.is_negative() {
                self.assert(&word.minus(&edge), Rel::Ge);
                Rc::new(word.minus(&Lin::constant(modulus)))
            } else {
                // `word − 2^w·t` with `t ∈ {0, 1}`, which the range fixes.
                let s = self.var(&-&half, &(&half - &Rat::ONE));
                let t = self.var(&Rat::ZERO, &Rat::ONE);
                self.assert_eq(&s, &word.minus(&t.scaled(&modulus)));
                Rc::new(s)
            };
            (value, range)
        };
        let signed = Signed {
            value,
            range,
            native: false,
        };
        self.signed.insert(id, signed.clone());
        Some(signed)
    }

    /// The unsigned word of a value a signed operation made.
    pub(super) fn word_of(&mut self, id: ExprId) -> Option<Rc<Lin>> {
        let Signed { value, range, .. } = self.signed.get(&id)?.clone();
        let bits = width_of(self.pool, id);
        let modulus = pow2(bits);
        let word = if !range.lo.is_negative() {
            value
        } else if range.hi.is_negative() {
            Rc::new(value.plus(&Lin::constant(modulus)))
        } else {
            let word = self.word(bits);
            let t = self.var(&Rat::ZERO, &Rat::ONE);
            self.assert_eq(&word, &value.plus(&t.scaled(&modulus)));
            Rc::new(word)
        };
        self.terms.insert(id, Term::Int(Rc::clone(&word)));
        Some(word)
    }

    /// `a < b` as signed words.
    pub(super) fn signed_less(&mut self, a: ExprId, b: ExprId) -> Option<Lit> {
        let (a, b) = (self.signed(a)?, self.signed(b)?);
        Some(self.atom(&a.value, Rel::Lt, &b.value))
    }

    /// `a == b` for two words, by their signed values if a signed operation made one.
    pub(super) fn same_word(&mut self, a: ExprId, b: ExprId) -> Option<Lit> {
        let (a, b) = if self.is_native(a) || self.is_native(b) {
            (self.signed(a)?.value, self.signed(b)?.value)
        } else {
            (self.int(a)?, self.int(b)?)
        };
        Some(self.eq(&a, &b))
    }

    /// The magnitude of `signed` and its sign. `−x` has `x`'s magnitude, so their products by
    /// one factor share a variable.
    fn magnitude(&mut self, signed: &Signed) -> (Lin, Sign) {
        let negated = signed.value.scaled(&-&Rat::ONE);
        if !signed.range.lo.is_negative() {
            return (Lin::clone(&signed.value), Sign::Known(false));
        }
        if !signed.range.hi.is_positive() {
            return (negated, Sign::Known(true));
        }
        let key = signed.value.canonical();
        if let Some((magnitude, negative)) = self.magnitudes.get(&key) {
            return (magnitude.clone(), Sign::Lit(*negative));
        }
        let negative = self.atom(&signed.value, Rel::Lt, &Lin::constant(Rat::ZERO));
        let known = self.magnitudes.get(&negated.canonical());
        let magnitude = if let Some((magnitude, _)) = known {
            magnitude.clone()
        } else {
            let magnitude = self.var(&Rat::ZERO, &signed.range.magnitude());
            self.eq_when(negative, &magnitude, &negated);
            self.eq_when(!negative, &magnitude, &signed.value);
            magnitude
        };
        self.magnitudes.insert(key, (magnitude.clone(), negative));
        (magnitude, Sign::Lit(negative))
    }

    /// Whether exactly one of two values is negated.
    fn differ(&mut self, a: Sign, b: Sign) -> Sign {
        match (a, b) {
            (Sign::Known(a), Sign::Known(b)) => Sign::Known(a != b),
            (Sign::Known(known), Sign::Lit(lit)) | (Sign::Lit(lit), Sign::Known(known)) => {
                Sign::Lit(if known { !lit } else { lit })
            }
            (Sign::Lit(a), Sign::Lit(b)) => Sign::Lit(self.ite_lit(a, !b, b)),
        }
    }

    /// `magnitude`, at most `max`, negated as `sign` says.
    fn negated(&mut self, magnitude: Lin, sign: Sign, max: &Rat) -> Lin {
        match sign {
            Sign::Known(false) => magnitude,
            Sign::Known(true) => magnitude.scaled(&-&Rat::ONE),
            Sign::Lit(negative) => {
                let value = self.var(&-max, max);
                self.eq_when(negative, &value, &magnitude.scaled(&-&Rat::ONE));
                self.eq_when(!negative, &value, &magnitude);
                self.magnitudes
                    .insert(value.canonical(), (magnitude, negative));
                value
            }
        }
    }

    /// The `bits`-wide word of `magnitude`, at most `2^(bits−1)`, negated as `sign` says.
    fn with_sign(&mut self, magnitude: &Lin, sign: Sign, bits: u32) -> Lin {
        let negative = match sign {
            Sign::Lit(negative) => negative,
            Sign::Known(negative) => {
                let zero = Lin::constant(Rat::ZERO);
                let holds = self.atom(&zero, Rel::Le, &zero);
                if negative { holds } else { !holds }
            }
        };
        // Negated, r = 2^w·k − m: k is 0 when m is 0 and 1 otherwise, as r is a word.
        let r = self.word(bits);
        let k = self.var(&Rat::ZERO, &Rat::ONE);
        self.eq_when(!negative, &r, magnitude);
        self.eq_when(negative, &r, &k.scaled(&pow2(bits)).minus(magnitude));
        r
    }

    /// `|a| / |b|` or `|a| mod |b|`, 0 for `b = 0`, with the sign `SDIV` or `SMOD` gives it.
    fn signed_division(&mut self, op: BinOp, a: ExprId, b: ExprId) -> Option<(Lin, Sign, Rat)> {
        let known = self.pool.const_value(b);
        let zero = Lin::constant(Rat::ZERO);
        if known.is_some_and(|d| d.is_zero()) {
            return Some((zero, Sign::Known(false), Rat::ZERO));
        }
        let (a, b) = (self.signed(a)?, self.signed(b)?);
        let (most, by) = (a.range.magnitude(), b.range.magnitude());
        let ((top, top_sign), (bottom, bottom_sign)) = (self.magnitude(&a), self.magnitude(&b));
        if op == BinOp::SDiv {
            let least = if b.range.lo.is_positive() {
                b.range.lo
            } else if b.range.hi.is_negative() {
                -&b.range.hi
            } else {
                Rat::ONE
            };
            let quotient = if known.is_some() {
                self.divmod(&top, &by, &most).0
            } else {
                self.quotient(&top, &bottom, &most)
            };
            return Some((
                quotient,
                self.differ(top_sign, bottom_sign),
                most.div_floor(&least),
            ));
        }
        // The remainder is what the quotient leaves, so `t % s == 0` says `t / s · s` is `t`.
        let rest = if known.is_some() {
            self.divmod(&top, &by, &most).1
        } else {
            let quotient = self.quotient(&top, &bottom, &most);
            let product = self.product(&bottom, &quotient, &most);
            let rest = self.var(&Rat::ZERO, &most);
            let by_zero = self.atom(&bottom, Rel::Le, &zero);
            self.eq_when(by_zero, &rest, &zero);
            self.eq_when(!by_zero, &rest, &top.minus(&product));
            rest
        };
        Some((rest, top_sign, most))
    }

    /// `SDIV` or `SMOD` as a word, for a dividend that may be the least one: its quotient by
    /// −1, `2^(w−1)`, needs no case, as it negates to itself mod `2^w`.
    pub(super) fn division_word(
        &mut self,
        op: BinOp,
        a: ExprId,
        b: ExprId,
        bits: u32,
    ) -> Option<Lin> {
        let (magnitude, sign, _) = self.signed_division(op, a, b)?;
        Some(self.with_sign(&magnitude, sign, bits))
    }

    /// `id` as a signed value, if it is a signed operation or arithmetic on one, and no
    /// operation in it can overflow.
    pub(super) fn native(&mut self, id: ExprId) -> Option<Signed> {
        let bits = width_of(self.pool, id);
        let (value, range) = match *self.pool.node(id) {
            Node::Bin(op, a, b) => self.native_bin(id, op, a, b, bits)?,
            Node::Ite(c, a, b) if self.is_native(a) || self.is_native(b) => {
                let c = self.lit(c)?;
                let (a, b) = (self.signed(a)?, self.signed(b)?);
                let range = Range::over([a.range.lo, a.range.hi, b.range.lo, b.range.hi]);
                let value = self.var(&range.lo, &range.hi);
                self.eq_when(c, &value, &a.value);
                self.eq_when(!c, &value, &b.value);
                (value, range)
            }
            Node::Ite(..)
            | Node::Bool(_)
            | Node::Const { .. }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Eq(..)
            | Node::Ult(..)
            | Node::Slt(..)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::AddMod(..)
            | Node::MulMod(..)
            | Node::MulHigh(..)
            | Node::MulDiv(..)
            | Node::Concat(..)
            | Node::Extract { .. }
            | Node::ZeroExtend { .. }
            | Node::ConstArray { .. }
            | Node::Select { .. }
            | Node::Store { .. }
            | Node::Apply { .. } => return None,
        };
        // What the path says beyond the operands' ranges is stated, since what reads the range
        // takes it for granted.
        let narrowed = range.meet(&self.known_range(id));
        if narrowed.lo > range.lo {
            self.assert(&value.minus(&Lin::constant(narrowed.lo.clone())), Rel::Ge);
        }
        if narrowed.hi < range.hi {
            self.assert(&value.minus(&Lin::constant(narrowed.hi.clone())), Rel::Le);
        }
        Some(Signed {
            value: Rc::new(value),
            range: narrowed,
            native: true,
        })
    }

    fn native_bin(
        &mut self,
        id: ExprId,
        op: BinOp,
        a: ExprId,
        b: ExprId,
        bits: u32,
    ) -> Option<(Lin, Range)> {
        let full = Range::of_width(bits);
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul if self.is_native(a) || self.is_native(b) => {
                let (x, y) = (self.range(a), self.range(b));
                let range = if op == BinOp::Add {
                    Range::over([&x.lo + &y.lo, &x.hi + &y.hi])
                } else if op == BinOp::Sub {
                    Range::over([&x.lo - &y.hi, &x.hi - &y.lo])
                } else {
                    Range::over([&x.lo * &y.lo, &x.lo * &y.hi, &x.hi * &y.lo, &x.hi * &y.hi])
                };
                if !full.contains(&range) {
                    return None;
                }
                let value = if op == BinOp::Mul {
                    self.native_product(id, a, b, bits)?
                } else {
                    let (x, y) = (self.signed(a)?.value, self.signed(b)?.value);
                    if op == BinOp::Add {
                        x.plus(&y)
                    } else {
                        x.minus(&y)
                    }
                };
                Some((value, range))
            }
            BinOp::SDiv | BinOp::SMod if self.range(a).magnitude() < pow2(bits - 1) => {
                let (magnitude, sign, max) = self.signed_division(op, a, b)?;
                let value = self.negated(magnitude, sign, &max);
                Some((value, Range::of_magnitude(&max, sign)))
            }
            BinOp::SignExtend => {
                // The pool folds a byte of 31 or more to the word itself.
                let kept = u32::try_from(self.pool.const_value(a)?)
                    .ok()
                    .filter(|&byte| byte < bits / 8 - 1)
                    .map(|byte| 8 * (byte + 1))?;
                let narrow = Range::of_width(kept);
                let own = self.range(b);
                if narrow.contains(&own) {
                    return Some((Lin::clone(&*self.signed(b)?.value), own));
                }
                let (word, upper) = (self.int(b)?, rat(self.upper(b)));
                let (_, low) = self.divmod(&word, &pow2(kept), &upper);
                let known = narrow.meet(&self.known_range(id));
                let edge = Lin::constant(pow2(kept - 1));
                let modulus = pow2(kept);
                let value = if !known.lo.is_negative() {
                    self.assert(&low.minus(&edge), Rel::Lt);
                    low
                } else if known.hi.is_negative() {
                    self.assert(&low.minus(&edge), Rel::Ge);
                    low.minus(&Lin::constant(modulus))
                } else {
                    let (top, _) = self.divmod(&low, &pow2(kept - 1), &(&pow2(kept) - &Rat::ONE));
                    low.minus(&top.scaled(&modulus))
                };
                Some((value, narrow))
            }
            BinOp::Sar => {
                // A shift by the width or more leaves the sign, as one by `w − 1` does.
                let amount = self.pool.const_value(a)?;
                let amount = u32::try_from(amount).map_or(bits - 1, |amount| amount.min(bits - 1));
                let d = pow2(amount);
                let signed = self.signed(b)?;
                let range = Range {
                    lo: signed.range.lo.div_floor(&d),
                    hi: signed.range.hi.div_floor(&d),
                };
                // Rounded down, so a negative value's magnitude is rounded up: the shifts of
                // `x·y` and `x·−y` share one quotient.
                let (m, sign) = self.magnitude(&signed);
                let (down, rest) = self.divmod(&m, &d, &signed.range.magnitude());
                if matches!(sign, Sign::Known(false)) {
                    return Some((down, range));
                }
                let round = self.var(&Rat::ZERO, &Rat::ONE);
                self.assert(&rest.minus(&round), Rel::Ge);
                self.assert(&rest.minus(&round.scaled(&(&d - &Rat::ONE))), Rel::Le);
                let up = down.plus(&round).scaled(&-&Rat::ONE);
                let value = if let Sign::Lit(negative) = sign {
                    let value = self.var(&range.lo, &range.hi);
                    self.eq_when(negative, &value, &up);
                    self.eq_when(!negative, &value, &down);
                    value
                } else {
                    up
                };
                Some((value, range))
            }
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::SDiv
            | BinOp::SMod
            | BinOp::Div
            | BinOp::Mod
            | BinOp::Exp
            | BinOp::And
            | BinOp::Or
            | BinOp::Xor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Byte => None,
        }
    }

    /// `a·b` from the factors' magnitudes, for a product that can't overflow.
    fn native_product(&mut self, id: ExprId, a: ExprId, b: ExprId, bits: u32) -> Option<Lin> {
        let (x, y) = (self.signed(a)?, self.signed(b)?);
        if let Some(c) = self.pool.const_value(a) {
            return Some(y.value.scaled(&signed_constant(c, bits)));
        }
        if let Some(c) = self.pool.const_value(b) {
            return Some(x.value.scaled(&signed_constant(c, bits)));
        }
        if let Some(same) = self.same_product(id, a, b, bits) {
            return Some(Lin::clone(&*self.signed(same)?.value));
        }
        let max = &x.range.magnitude() * &y.range.magnitude();
        let ((left, left_sign), (right, right_sign)) = (self.magnitude(&x), self.magnitude(&y));
        let product = self.product(&left, &right, &max);
        if a == b {
            self.square_parity(&left, &x.range.magnitude(), &product, &max);
        }
        let sign = if a == b {
            Sign::Known(false)
        } else {
            self.differ(left_sign, right_sign)
        };
        Some(self.negated(product, sign, &max))
    }
}
