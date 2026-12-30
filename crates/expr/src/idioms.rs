//! Exact laws that turn optimized word arithmetic back into the operations it computes, for
//! final queries. Libraries compute a 512-bit product's high word, a full-precision
//! `a * b / d` and overflow checks with word arithmetic that neither bit-blasting nor integer
//! arithmetic sees through: OpenZeppelin's `mulDiv`, Uniswap's `FullMath`, Solady's
//! `fullMulDiv` and Solidity's checked multiplication.
//!
//! The laws match the normal form of `normal.rs`, not a tree's shape: a law names the terms
//! an idiom contributes to a sum, builds them through the same normal form, and finds them
//! among the sum's terms, so operand order, grouping and the side of `==` a term sits on
//! don't matter. Each law is an identity over every input, so a query and its rewrite have
//! the same models.

use alloy_primitives::U256;
use rustc_hash::FxHashMap;

use crate::normal::{Normal, Poly, inverse};
use crate::{BinOp, ExprId, ExprPool, Node, SortError};

/// Newton steps `inv * (2 - d * inv)` from the `(3 * d) ^ 2` seed: exact modulo `2^4` for an
/// odd `d`, each step doubles the bits, so six reach `2^256`.
const NEWTON_STEPS: usize = 6;

impl ExprPool {
    /// `root` in normal form, with the idioms in it replaced by what they compute:
    ///
    /// - the high word of `a * b`, `mulmod(a, b, MAX) - a * b - lt(mulmod(a, b, MAX), a * b)`,
    ///   by `mul_high(a, b)` ([`Node::MulHigh`]);
    /// - the same word computed from the operands' 128-bit halves, `x1 * y1` and the carries of
    ///   the other three products, by `mul_high(a, b)`;
    /// - Euclid's `x % d + d * (x / d)` by `x`, and a quotient times its divisor,
    ///   `d * mul_div(a, b, d)`, by `a * b - mulmod(a, b, d)`, both 0 for `d = 0`, and its high
    ///   word by `mul_high(a, b) % d - lt(a * b, mulmod(a, b, d))`;
    /// - a product's quotient by a factor, `a * d / d`, by `d != 0 && mul_high(a, d) == 0 ? a :
    ///   a * d / d`;
    /// - the overflow checks `a * b / a == b` by `mul_high(a, b) == 0 && (a != 0 || b == 0)`,
    ///   its signed form `sdiv(a * b, a) == b` by the signed product fitting a word (through
    ///   the magnitudes' `mul_high`) or being `-1 * MIN`, and `MAX / b < a` by `b == 0 ? a != 0
    ///   : mul_high(a, b) != 0`;
    /// - a quotient held against a constant, or a quotient by a constant against a short word,
    ///   by comparisons without the division;
    /// - the full-precision quotient (Remco Bloemen's `mulDiv`: the 512-bit product less
    ///   `mulmod(a, b, d)`, divided by `d`'s lowest set bit, times `d`'s odd part's inverse
    ///   by Newton's method) by `d == 0 ? q[d := 0] : mul_div(a, b, d)` ([`Node::MulDiv`]).
    pub fn unoptimize(&mut self, root: ExprId) -> Result<ExprId, SortError> {
        Normal::new(self).run(root)
    }
}

impl Normal<'_> {
    /// `poly` with every law applied until none does.
    pub(crate) fn laws(&mut self, poly: Poly) -> Result<Poly, SortError> {
        let mut poly = poly;
        loop {
            let next = match self.high_word(&poly)? {
                Some(next) => Some(next),
                None => match self.split_high_word(&poly)? {
                    Some(next) => Some(next),
                    None => match self.quotient_product(&poly)? {
                        Some(next) => Some(next),
                        None => match self.euclid(&poly)? {
                            Some(next) => Some(next),
                            None => self.full_quotient(&poly)?,
                        },
                    },
                },
            };
            let Some(next) = next else {
                return Ok(poly);
            };
            poly = next;
        }
    }

    /// The laws on a node that isn't a sum or an equation between words, over children in
    /// normal form: the quotient bound `MAX / b < a`, an order between a quotient and a constant
    /// or a short word, the high word of a quotient times its divisor, and a product's quotient
    /// by one of its factors.
    pub(crate) fn atom_laws(&mut self, id: ExprId) -> Result<ExprId, SortError> {
        match *self.pool.node(id) {
            Node::Bin(BinOp::Div, n, d) => {
                let Some(a) = self.cofactor(n, d) else {
                    return Ok(id);
                };
                let choice = self.exact_quotient(a, d, id)?;
                // The quotient stands for itself in the branch that keeps it.
                self.set_normal(id, id);
                self.run(choice)
            }
            Node::MulHigh(x, y) => {
                // `a·b = d·Q + r` with `Q` the exact quotient, whose part past the word is
                // `hi / d`, so `d·q = 2^256·(hi % d) + lo - r` for `q = Q mod 2^256`; both sides
                // are 0 for `d = 0`.
                for (d, q) in [(x, y), (y, x)] {
                    let Some((a, b)) = self.quotient_of(q, d)? else {
                        continue;
                    };
                    let high = self.pool.mul_high(a, b)?;
                    let rem = self.pool.bin(BinOp::Mod, high, d)?;
                    let low = self.pool.bin(BinOp::Mul, a, b)?;
                    let remainder = self.pool.mulmod(a, b, d)?;
                    let borrow = self.flag_of_ult(low, remainder)?;
                    let word = self.pool.bin(BinOp::Sub, rem, borrow)?;
                    return self.run(word);
                }
                Ok(id)
            }
            Node::Ult(quotient, a) => {
                let max_quotient = if let &Node::Bin(BinOp::Div, max, b) = self.pool.node(quotient)
                    && self.pool.const_value(max) == Some(U256::MAX)
                {
                    Some(b)
                } else {
                    None
                };
                let Some(b) = max_quotient else {
                    let order = match self.ratio_order(quotient, a)? {
                        Some(order) => Some(order),
                        None => self.bounded_ratio_order(quotient, a)?,
                    };
                    return match order {
                        Some(order) => self.run(order),
                        None => Ok(id),
                    };
                };
                let high = self.pool.mul_high(a, b)?;
                let zero = self.pool.word(U256::ZERO);
                let fits = self.pool.eq(high, zero)?;
                let overflows = self.pool.not(fits)?;
                let a_zero = self.pool.eq(a, zero)?;
                let a_nonzero = self.pool.not(a_zero)?;
                let b_zero = self.pool.eq(b, zero)?;
                let check = self.pool.ite(b_zero, a_nonzero, overflows)?;
                self.run(check)
            }
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ZeroExtend { by: _, arg: _ }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => Ok(id),
        }
    }

    /// The factor `a` with `dividend = a * divisor` modulo `2^256`, both single terms and the
    /// divisor's coefficient odd: the dividend's monomial less the divisor's, its coefficient
    /// times the inverse of the divisor's, so `a * divisor` gives back both.
    fn cofactor(&mut self, dividend: ExprId, divisor: ExprId) -> Option<ExprId> {
        let (dividend_poly, divisor_poly) = (self.poly(dividend), self.poly(divisor));
        let ((dividend_monomial, scale), (divisor_monomial, odd)) =
            (dividend_poly.single()?, divisor_poly.single()?);
        if !odd.bit(0) {
            return None;
        }
        let monomial = dividend_monomial.without(&divisor_monomial)?;
        let factor = Poly::term(monomial, scale.wrapping_mul(inverse(odd)));
        Some(self.build(&factor))
    }

    /// `lhs < rhs` where one side is a constant `c` and the other `d + x / b` or `d - x / b`
    /// for a constant `d`, as a comparison without the division. A quotient by 0 is 0 and by
    /// 1 is `x`; past those it is at most `MAX / 2`, and the comparison becomes thresholds on
    /// the quotient itself.
    pub(crate) fn ratio_order(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Result<Option<ExprId>, SortError> {
        let (side, bound, below) = match (self.pool.const_value(lhs), self.pool.const_value(rhs)) {
            (None, Some(bound)) => (lhs, bound, true),
            (Some(bound), None) => (rhs, bound, false),
            (Some(_), Some(_)) | (None, None) => return Ok(None),
        };
        let poly = self.poly(side);
        let shift = poly.constant;
        let &[(ref monomial, coefficient)] = poly.terms() else {
            return Ok(None);
        };
        let Some(quotient) = monomial.single() else {
            return Ok(None);
        };
        let &Node::Bin(BinOp::Div, x, b) = self.pool.node(quotient) else {
            return Ok(None);
        };
        // Adding up to `2^255` to a quotient of at most `MAX / 2` doesn't wrap; subtracting
        // it is handled with its wrap.
        let negated = match coefficient {
            U256::MAX => true,
            one if one == U256::from(1u8) && shift <= U256::from(1u8) << 255usize => false,
            _ => return Ok(None),
        };
        let compare = |pool: &mut ExprPool, word: ExprId| -> Result<ExprId, SortError> {
            let (offset, limit) = (pool.word(shift), pool.word(bound));
            let op = if negated { BinOp::Sub } else { BinOp::Add };
            let shifted = pool.bin(op, offset, word)?;
            if below {
                pool.ult(shifted, limit)
            } else {
                pool.ult(limit, shifted)
            }
        };
        let zero = self.pool.word(U256::ZERO);
        let one = self.pool.word(U256::from(1u8));
        let by_zero = compare(self.pool, zero)?;
        let by_one = compare(self.pool, x)?;
        // `c < v` is not `v < c + 1`.
        let past_one = if below {
            self.shifted_below(x, b, shift, negated, bound)?
        } else {
            match bound.checked_add(U256::from(1u8)) {
                Some(next) => {
                    let under = self.shifted_below(x, b, shift, negated, next)?;
                    self.pool.not(under)?
                }
                None => self.pool.bool_const(false),
            }
        };
        let b_zero = self.pool.eq(b, zero)?;
        let b_one = self.pool.eq(b, one)?;
        let rest = self.pool.ite(b_one, by_one, past_one)?;
        Ok(Some(self.pool.ite(b_zero, by_zero, rest)?))
    }

    /// `lhs < rhs` where one side is `x / k` for a constant `k >= 2` and the other a word
    /// `t` short enough, by its structure, that `(t + 1) * k` can't wrap: `x / k < t` is
    /// `x < t * k` and `t < x / k` is `(t + 1) * k <= x`. A gain checked against an amount
    /// (`seized < gain / 1e18`) then needs no division circuit.
    fn bounded_ratio_order(
        &mut self,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Result<Option<ExprId>, SortError> {
        let (quotient, t, below) = if let &Node::Bin(BinOp::Div, _, _) = self.pool.node(lhs) {
            (lhs, rhs, true)
        } else {
            (rhs, lhs, false)
        };
        let &Node::Bin(BinOp::Div, x, k) = self.pool.node(quotient) else {
            return Ok(None);
        };
        let Some(scale) = self.pool.const_value(k) else {
            return Ok(None);
        };
        if scale < U256::from(2u8)
            || self.pool.const_value(t).is_some()
            || usize::from(self.pool.length_bound(t)) + scale.bit_len() > 256
        {
            return Ok(None);
        }
        let threshold = if below {
            t
        } else {
            let one = self.pool.word(U256::from(1u8));
            self.pool.bin(BinOp::Add, t, one)?
        };
        let product = self.pool.bin(BinOp::Mul, threshold, k)?;
        let under = self.pool.ult(x, product)?;
        Ok(Some(if below { under } else { self.pool.not(under)? }))
    }

    /// `d + q < c`, or `d - q < c` when `negated`, for the quotient `q = x / b` of a divisor
    /// `b >= 2`, so `q <= MAX / 2`, as thresholds on `q`. The sum doesn't wrap for `d` up to
    /// `2^255`; the difference is `d - q` while `q <= d` and `2^256 + d - q` past it.
    fn shifted_below(
        &mut self,
        x: ExprId,
        b: ExprId,
        shift: U256,
        negated: bool,
        bound: U256,
    ) -> Result<ExprId, SortError> {
        if !negated {
            return match bound.checked_sub(shift) {
                Some(t) => self.quotient_below(x, b, t),
                None => Ok(self.pool.bool_const(false)),
            };
        }
        let within = match shift.checked_add(U256::from(1u8)) {
            Some(next) => self.quotient_below(x, b, next)?,
            None => self.pool.bool_const(true),
        };
        // `d - q < c` is `d - c < q` while `c <= d`; for a larger `c` it holds unwrapped and
        // needs `d - c + 2^256 < q` wrapped.
        let t = shift.wrapping_sub(bound);
        let past = self.quotient_above(x, b, t)?;
        let (unwrapped, wrapped) = if bound <= shift {
            (past, self.pool.bool_const(false))
        } else {
            (self.pool.bool_const(true), past)
        };
        self.pool.ite(within, unwrapped, wrapped)
    }

    /// `t < x / b` for `b >= 1`: not `x / b < t + 1`, and false for `t = MAX`.
    fn quotient_above(&mut self, x: ExprId, b: ExprId, t: U256) -> Result<ExprId, SortError> {
        match t.checked_add(U256::from(1u8)) {
            Some(next) => {
                let under = self.quotient_below(x, b, next)?;
                self.pool.not(under)
            }
            None => Ok(self.pool.bool_const(false)),
        }
    }

    /// `x / b < t` for `b >= 1`: `x < t·b` over the integers, which is true when `t·b` passes
    /// the word. When `x` is `k·a` without wrapping and `t` is `m·k`, it is `a < m·b`: the
    /// factor a ratio's scale shares with its threshold cancels, which a solver can't see
    /// through a division.
    fn quotient_below(&mut self, x: ExprId, b: ExprId, t: U256) -> Result<ExprId, SortError> {
        let zero = self.pool.word(U256::ZERO);
        let threshold = self.pool.word(t);
        let high = self.pool.mul_high(threshold, b)?;
        let fits = self.pool.eq(high, zero)?;
        let overflows = self.pool.not(fits)?;
        let product = self.pool.bin(BinOp::Mul, threshold, b)?;
        let mut under = self.pool.ult(x, product)?;
        if let Some((monomial, k)) = self.poly(x).single()
            && k > U256::from(1u8)
            && (t % k).is_zero()
        {
            let a = self.build(&Poly::term(monomial, U256::from(1u8)));
            let (scale, multiple) = (self.pool.word(k), self.pool.word(t / k));
            let a_high = self.pool.mul_high(scale, a)?;
            let exact = self.pool.eq(a_high, zero)?;
            let scaled = self.pool.bin(BinOp::Mul, multiple, b)?;
            let cancelled = self.pool.ult(a, scaled)?;
            under = self.pool.ite(exact, cancelled, under)?;
        }
        self.pool.or(overflows, under)
    }

    /// `a * d / d` as `d != 0 && mul_high(a, d) == 0 ? a : quotient`: without a zero divisor
    /// or a wrapped product, the dividend is `a * d` exactly.
    fn exact_quotient(
        &mut self,
        a: ExprId,
        d: ExprId,
        quotient: ExprId,
    ) -> Result<ExprId, SortError> {
        let zero = self.pool.word(U256::ZERO);
        let high = self.pool.mul_high(a, d)?;
        let fits = self.pool.eq(high, zero)?;
        let d_zero = self.pool.eq(d, zero)?;
        let nonzero = self.pool.not(d_zero)?;
        let exact = self.pool.and(nonzero, fits)?;
        self.pool.ite(exact, a, quotient)
    }

    /// The overflow check `a * b / a == b`, as the equation `difference == 0` with
    /// `difference` = `±(a * b / a - b)`: `mul_high(a, b) == 0 && (a != 0 || b == 0)`. With
    /// `SDIV`, as solmate's and Solar's checked signed products test it, the product must fit
    /// a signed word instead, or be `-1 * MIN`.
    pub(crate) fn product_check(&mut self, difference: &Poly) -> Result<Option<ExprId>, SortError> {
        let &[first, second] = difference.terms() else {
            return Ok(None);
        };
        if !difference.constant.is_zero() {
            return Ok(None);
        }
        for ((quotient, sign), (other, coefficient)) in [(first, second), (second, first)] {
            let Some(quotient) = quotient.single() else {
                continue;
            };
            let Some(quotient) = self.unchosen(quotient)? else {
                continue;
            };
            let &Node::Bin(op @ (BinOp::Div | BinOp::SDiv), product, a) = self.pool.node(quotient)
            else {
                continue;
            };
            if coefficient != sign.wrapping_neg() || !(sign == U256::from(1u8) || sign == U256::MAX)
            {
                continue;
            }
            let b = Poly::term(other, U256::from(1u8));
            let a_poly = self.poly(a);
            let expected = self.times(&a_poly, &b);
            if self.build(&expected) != product {
                continue;
            }
            let b = self.build(&b);
            let zero = self.pool.word(U256::ZERO);
            let fits = if op == BinOp::SDiv {
                self.signed_product_fits(a, b)?
            } else {
                let high = self.pool.mul_high(a, b)?;
                self.pool.eq(high, zero)?
            };
            let a_zero = self.pool.eq(a, zero)?;
            let a_nonzero = self.pool.not(a_zero)?;
            let b_zero = self.pool.eq(b, zero)?;
            let either = self.pool.or(a_nonzero, b_zero)?;
            let check = self.pool.and(fits, either)?;
            return self.run(check).map(Some);
        }
        Ok(None)
    }

    /// Whether `sdiv(a * b, a)` gives `b` back for `a != 0`: the signed product fits a word,
    /// its magnitude below `2^255` or, negative, equal to it; or it is `-1 * MIN`, which wraps
    /// to `MIN`, and `sdiv(MIN, -1)` is `MIN` again. A wrapped product is off from the true
    /// one by a multiple of `2^256`, more than truncation can take back.
    fn signed_product_fits(&mut self, a: ExprId, b: ExprId) -> Result<ExprId, SortError> {
        let zero = self.pool.word(U256::ZERO);
        let min = self.pool.word(U256::from(1u8) << 255usize);
        let (a_negative, a_magnitude) = self.magnitude(a)?;
        let (b_negative, b_magnitude) = self.magnitude(b)?;
        let high = self.pool.mul_high(a_magnitude, b_magnitude)?;
        let no_high = self.pool.eq(high, zero)?;
        let low = self.pool.bin(BinOp::Mul, a_magnitude, b_magnitude)?;
        let below = self.pool.ult(low, min)?;
        let at = self.pool.eq(low, min)?;
        let same_sign = self.pool.eq(a_negative, b_negative)?;
        let negative = self.pool.not(same_sign)?;
        let at_negative = self.pool.and(negative, at)?;
        let low_fits = self.pool.or(below, at_negative)?;
        let fits = self.pool.and(no_high, low_fits)?;
        let minus_one = self.pool.word(U256::MAX);
        let a_minus_one = self.pool.eq(a, minus_one)?;
        let b_min = self.pool.eq(b, min)?;
        let wraps_back = self.pool.and(a_minus_one, b_min)?;
        self.pool.or(fits, wraps_back)
    }

    /// Whether the signed word `x` is negative, and its magnitude, `2^255` for `MIN`.
    fn magnitude(&mut self, x: ExprId) -> Result<(ExprId, ExprId), SortError> {
        let zero = self.pool.word(U256::ZERO);
        let negative = self.pool.slt(x, zero)?;
        let negated = self.pool.bin(BinOp::Sub, zero, x)?;
        Ok((negative, self.pool.ite(negative, negated, x)?))
    }

    /// The quotient `id` stands for: itself, or the quotient in the other branch of the
    /// choice the exact-quotient law made of it. Another `ite` over a quotient has its own
    /// value, so it stands for none. (The law rewrites every such quotient before an `ite`
    /// over it is built, except past the revisit depth, so only the comparison rules that out.)
    fn unchosen(&mut self, id: ExprId) -> Result<Option<ExprId>, SortError> {
        let &Node::Ite(_, _, quotient) = self.pool.node(id) else {
            return Ok(Some(id));
        };
        let &Node::Bin(BinOp::Div, n, d) = self.pool.node(quotient) else {
            return Ok(None);
        };
        let Some(a) = self.cofactor(n, d) else {
            return Ok(None);
        };
        let choice = self.exact_quotient(a, d, quotient)?;
        Ok((self.run(choice)? == id).then_some(quotient))
    }

    /// The CRT law: `k * (mulmod(a, b, MAX) - a * b - lt(mulmod(a, b, MAX), a * b))` among
    /// `poly`'s terms is `k * mul_high(a, b)`. The 512-bit product is `hi * 2^256 + lo`, and
    /// `2^256` is 1 modulo `2^256 - 1`, so `mulmod(a, b, MAX)` is `hi + lo` less `MAX` when
    /// that wraps, which the comparison detects.
    fn high_word(&mut self, poly: &Poly) -> Result<Option<Poly>, SortError> {
        for &(monomial, k) in poly.terms() {
            let Some(remainder) = monomial.single() else {
                continue;
            };
            let &Node::MulMod(a, b, n) = self.pool.node(remainder) else {
                continue;
            };
            if self.pool.const_value(n) != Some(U256::MAX) {
                continue;
            }
            let (a_poly, b_poly) = (self.poly(a), self.poly(b));
            // The low word as the sum's terms hold it: a quotient times its divisor has
            // become the product less the remainder there.
            let low = self.times(&a_poly, &b_poly);
            let low = self.laws(low)?;
            let low_word = self.build(&low);
            let borrow = self.flag_of_ult(remainder, low_word)?;
            let part = Poly::atom(remainder)
                .minus(&low)
                .minus(&Poly::atom(borrow))
                .scaled(k);
            if poly.contains(&part) {
                let high = self.pool.mul_high(a, b)?;
                let high = self.run(high)?;
                return Ok(Some(poly.minus(&part).plus(&Poly::atom(high).scaled(k))));
            }
        }
        Ok(None)
    }

    /// The schoolbook law: for `a = x1 * 2^128 + x0` and `b = y1 * 2^128 + y0`, the high word of
    /// `a * b` is `x1 * y1` plus what the middle products `x1 * y0` and `x0 * y1` and the low
    /// one `x0 * y0` carry past `2^256`. Among `poly`'s terms, scaled by `k`, that is
    /// `k * mul_high(a, b)`. Every partial sum is at most the high word or below `2^256`, so
    /// nothing wraps and the identity holds for every `a` and `b`.
    fn split_high_word(&mut self, poly: &Poly) -> Result<Option<Poly>, SortError> {
        // The shortest form has three summands. `x1 * y1` alone is one of them, and building
        // them for it would come back here for it.
        if poly.terms().len() < 3 {
            return Ok(None);
        }
        for &(monomial, k) in poly.terms() {
            let mut atoms = monomial.atoms();
            let (Some(first), Some(second), None) = (atoms.next(), atoms.next(), atoms.next())
            else {
                continue;
            };
            let (Some(a), Some(b)) = (self.halved(first), self.halved(second)) else {
                continue;
            };
            for part in self.split_products(a, b)? {
                let part = part.scaled(k);
                if poly.contains(&part) {
                    let high = self.pool.mul_high(a, b)?;
                    let high = self.run(high)?;
                    return Ok(Some(poly.minus(&part).plus(&Poly::atom(high).scaled(k))));
                }
            }
        }
        Ok(None)
    }

    /// `x` when `id` is `x >> 128`.
    fn halved(&self, id: ExprId) -> Option<ExprId> {
        // The shift amount comes first.
        let &Node::Bin(BinOp::Shr, by, x) = self.pool.node(id) else {
            return None;
        };
        (self.pool.const_value(by) == Some(U256::from(128u8))).then_some(x)
    }

    /// The high word of `a * b` as libraries write it from halves: the carries of both middle
    /// products added at once (OpenZeppelin's tests), or one middle product after the other, in
    /// either order (Hacker's Delight's `mulhu`). Each summand is put in normal form alone: the
    /// whole sum's is `mul_high(a, b)`, by the law these are built for.
    fn split_products(&mut self, a: ExprId, b: ExprId) -> Result<[Poly; 3], SortError> {
        let (x1, x0) = (self.high_half(a)?, self.low_half(a)?);
        let (y1, y0) = (self.high_half(b)?, self.low_half(b)?);
        let top = self.pool.bin(BinOp::Mul, x1, y1)?;
        let left = self.pool.bin(BinOp::Mul, x1, y0)?;
        let right = self.pool.bin(BinOp::Mul, x0, y1)?;
        let bottom = self.pool.bin(BinOp::Mul, x0, y0)?;
        let bottom = self.high_half(bottom)?;
        let together = {
            let (left_low, right_low) = (self.low_half(left)?, self.low_half(right)?);
            let carry = self.pool.bin(BinOp::Add, left_low, right_low)?;
            let carry = self.pool.bin(BinOp::Add, carry, bottom)?;
            [
                top,
                self.high_half(left)?,
                self.high_half(right)?,
                self.high_half(carry)?,
            ]
        };
        let mut in_turn = |first: ExprId, second: ExprId| -> Result<[ExprId; 3], SortError> {
            let first = self.pool.bin(BinOp::Add, first, bottom)?;
            let rest = self.low_half(first)?;
            let second = self.pool.bin(BinOp::Add, rest, second)?;
            Ok([top, self.high_half(first)?, self.high_half(second)?])
        };
        let (left_first, right_first) = (in_turn(left, right)?, in_turn(right, left)?);
        Ok([
            self.sum(&together)?,
            self.sum(&left_first)?,
            self.sum(&right_first)?,
        ])
    }

    /// The sum of `words`, each in normal form.
    fn sum(&mut self, words: &[ExprId]) -> Result<Poly, SortError> {
        let mut sum = Poly::default();
        for &word in words {
            let word = self.run(word)?;
            sum = sum.plus(&self.poly(word));
        }
        Ok(sum)
    }

    /// `x >> 128`.
    fn high_half(&mut self, x: ExprId) -> Result<ExprId, SortError> {
        let half = self.pool.word(U256::from(128u8));
        self.pool.bin(BinOp::Shr, half, x)
    }

    /// `x % 2^128`, as a mask.
    fn low_half(&mut self, x: ExprId) -> Result<ExprId, SortError> {
        let mask = self.pool.word(U256::MAX >> 128usize);
        self.pool.bin(BinOp::And, x, mask)
    }

    /// Euclid's law: `k * (x % d + d * (x / d))` among `poly`'s terms is `k * x`, or 0 for
    /// `d = 0`, where EVM division gives 0 for both. The identity holds exactly, so it holds
    /// modulo `2^256`. (`mulmod(a, b, d) + d * mul_div(a, b, d)` needs no case of its own: the
    /// quotient's product with `d` becomes the product less that remainder.)
    fn euclid(&mut self, poly: &Poly) -> Result<Option<Poly>, SortError> {
        for &(monomial, k) in poly.terms() {
            let Some(remainder) = monomial.single() else {
                continue;
            };
            let &Node::Bin(BinOp::Mod, x, d) = self.pool.node(remainder) else {
                continue;
            };
            let quotient = self.pool.bin(BinOp::Div, x, d)?;
            let quotient = self.run(quotient)?;
            let dividend = self.poly(x);
            let d_poly = self.poly(d);
            let back = self.times(&d_poly, &Poly::atom(quotient));
            let part = Poly::atom(remainder).plus(&back).scaled(k);
            if !poly.contains(&part) {
                continue;
            }
            let Some(whole) = self.unless_zero(dividend, d)? else {
                continue;
            };
            return Ok(Some(poly.minus(&part).plus(&whole.scaled(k))));
        }
        Ok(None)
    }

    /// `dividend`, or 0 for `d = 0`: itself for a nonzero constant `d`, `None` for a zero one.
    fn unless_zero(&mut self, dividend: Poly, d: ExprId) -> Result<Option<Poly>, SortError> {
        Ok(match self.pool.const_value(d) {
            Some(divisor) if divisor.is_zero() => None,
            Some(_) => Some(dividend),
            None => {
                let zero = self.pool.word(U256::ZERO);
                let d_zero = self.pool.eq(d, zero)?;
                let dividend = self.build(&dividend);
                let whole = self.pool.ite(d_zero, zero, dividend)?;
                // Read back as a sum where the choice folds to one: as an atom, normalizing
                // again would flatten it into the terms around it.
                let whole = self.run(whole)?;
                Some(self.poly(whole))
            }
        })
    }

    /// The quotient's product with its divisor: `k * d * q` among `poly`'s terms, with `q`
    /// `mul_div(a, b, d)` (or `d == 0 ? _ : mul_div(a, b, d)`), is `k * (a * b - mulmod(a, b,
    /// d))`, or `-k * mulmod(a, b, d)`, that is 0, for `d = 0`: `a * b = d * Q + r` exactly, and
    /// `q` is `Q` modulo `2^256`, so the low words agree.
    fn quotient_product(&mut self, poly: &Poly) -> Result<Option<Poly>, SortError> {
        for &(monomial, k) in poly.terms() {
            let mut atoms = monomial.atoms();
            let (Some(first), Some(second), None) = (atoms.next(), atoms.next(), atoms.next())
            else {
                continue;
            };
            for (d, q) in [(first, second), (second, first)] {
                let Some((a, b)) = self.quotient_of(q, d)? else {
                    continue;
                };
                let (a_poly, b_poly) = (self.poly(a), self.poly(b));
                let dividend = self.times(&a_poly, &b_poly);
                let Some(whole) = self.unless_zero(dividend, d)? else {
                    continue;
                };
                let remainder = self.pool.mulmod(a, b, d)?;
                let remainder = self.run(remainder)?;
                let product = whole.minus(&Poly::atom(remainder)).scaled(k);
                let part = Poly::term(monomial, k);
                return Ok(Some(poly.minus(&part).plus(&product)));
            }
        }
        Ok(None)
    }

    /// The full-precision quotient among `poly`'s terms, `k * joined * inverse` (see
    /// [`ExprPool::unoptimize`]), is `k * (d == 0 ? q[d := 0] : mul_div(a, b, d))`.
    ///
    /// For `d != 0`, `a * b - mulmod(a, b, d)` is `d * q` exactly, with `q = a * b / d`; its
    /// words, shifted right by `t`, the power of two in `d`, and joined, are the low word of
    /// `(d / t) * q`, and the inverse of the odd `d / t` turns that into `q` modulo `2^256`.
    fn full_quotient(&mut self, poly: &Poly) -> Result<Option<Poly>, SortError> {
        for &(monomial, k) in poly.terms() {
            let mut atoms = monomial.atoms();
            let (Some(first), Some(second), None) = (atoms.next(), atoms.next(), atoms.next())
            else {
                continue;
            };
            for (joined, inverse) in [(first, second), (second, first)] {
                let Some((left, right, divisor)) = self.quotient_parts(joined, inverse)? else {
                    continue;
                };
                let product = self.build(&Poly::term(monomial, U256::from(1u8)));
                let zero = self.pool.word(U256::ZERO);
                let at_zero = self
                    .pool
                    .replace(&[product], &FxHashMap::from_iter([(divisor, zero)]))?;
                let at_zero = at_zero.get(&product).copied().unwrap_or(product);
                let quotient = self.pool.mul_div(left, right, divisor)?;
                let d_zero = self.pool.eq(divisor, zero)?;
                let choice = self.pool.ite(d_zero, at_zero, quotient)?;
                let choice = self.run(choice)?;
                let part = Poly::term(monomial, k);
                return Ok(Some(poly.minus(&part).plus(&Poly::atom(choice).scaled(k))));
            }
        }
        Ok(None)
    }

    /// `(a, b, d)` when `joined * inverse` is the full-precision quotient of `a * b` by `d`.
    fn quotient_parts(
        &mut self,
        joined: ExprId,
        inverse: ExprId,
    ) -> Result<Option<(ExprId, ExprId, ExprId)>, SortError> {
        let Some(odd) = self.newton_inverse(inverse) else {
            return Ok(None);
        };
        let &Node::Bin(BinOp::Div, divisor, twos) = self.pool.node(odd) else {
            return Ok(None);
        };
        if !self.is_lowest_bit(twos, divisor) {
            return Ok(None);
        }
        let &Node::Bin(BinOp::Or, first, second) = self.pool.node(joined) else {
            return Ok(None);
        };
        for low in [first, second] {
            let &Node::Bin(BinOp::Div, difference, shift) = self.pool.node(low) else {
                continue;
            };
            if shift != twos {
                continue;
            }
            let difference = self.poly(difference);
            // The rebuilt words hold `mulmod(left, right, divisor)` with coefficient -1, so
            // comparing them with `joined` checks the modulus and the sign.
            for &(monomial, _) in difference.terms() {
                let Some(remainder) = monomial.single() else {
                    continue;
                };
                let &Node::MulMod(left, right, _) = self.pool.node(remainder) else {
                    continue;
                };
                if self.joined_words(left, right, divisor, twos)? == joined {
                    return Ok(Some((left, right, divisor)));
                }
            }
        }
        Ok(None)
    }

    /// The low and high words of `a * b - mulmod(a, b, d)` shifted right by `twos` and joined,
    /// in normal form: `(lo - r) / twos | (hi - lt(lo, r)) * ((0 - twos) / twos + 1)`.
    fn joined_words(
        &mut self,
        a: ExprId,
        b: ExprId,
        d: ExprId,
        twos: ExprId,
    ) -> Result<ExprId, SortError> {
        let low = self.pool.bin(BinOp::Mul, a, b)?;
        let remainder = self.pool.mulmod(a, b, d)?;
        let difference = self.pool.bin(BinOp::Sub, low, remainder)?;
        let shifted_low = self.pool.bin(BinOp::Div, difference, twos)?;
        let high = self.pool.mul_high(a, b)?;
        let borrow = self.flag_of_ult(low, remainder)?;
        let high = self.pool.bin(BinOp::Sub, high, borrow)?;
        let zero = self.pool.word(U256::ZERO);
        let one = self.pool.word(U256::from(1u8));
        let negated = self.pool.bin(BinOp::Sub, zero, twos)?;
        let quotient = self.pool.bin(BinOp::Div, negated, twos)?;
        let flip = self.pool.bin(BinOp::Add, quotient, one)?;
        let shifted_high = self.pool.bin(BinOp::Mul, high, flip)?;
        let joined = self.pool.bin(BinOp::Or, shifted_low, shifted_high)?;
        self.run(joined)
    }

    /// `odd` when `id` is at least [`NEWTON_STEPS`] steps `inv * (2 - odd * inv)` from the seed
    /// `(3 * odd) ^ 2`.
    fn newton_inverse(&self, id: ExprId) -> Option<ExprId> {
        let mut current = id;
        let mut odd = None;
        let mut steps = 0;
        while let Some((previous, factor)) = self.newton_step(current, odd) {
            odd = Some(factor);
            current = previous;
            steps += 1;
        }
        let odd = odd?;
        let &Node::Bin(BinOp::Xor, p, q) = self.pool.node(current) else {
            return None;
        };
        let seeded = [(p, q), (q, p)].into_iter().any(|(tripled, two)| {
            self.pool.const_value(two) == Some(U256::from(2u8))
                && self
                    .poly(tripled)
                    .single()
                    .is_some_and(|(monomial, three)| {
                        monomial.single() == Some(odd) && three == U256::from(3u8)
                    })
        });
        (seeded && steps >= NEWTON_STEPS).then_some(odd)
    }

    /// `(inv, odd)` when `id` is the Newton step `inv * (2 - odd * inv)`, for `odd` the given
    /// one if any.
    fn newton_step(&self, id: ExprId, odd: Option<ExprId>) -> Option<(ExprId, ExprId)> {
        let &Node::Bin(BinOp::Mul, x, y) = self.pool.node(id) else {
            return None;
        };
        [(x, y), (y, x)]
            .into_iter()
            .find_map(|(previous, correction)| {
                let correction = self.poly(correction);
                if correction.constant != U256::from(2u8) {
                    return None;
                }
                let &[(monomial, minus_one)] = correction.terms() else {
                    return None;
                };
                let factor = monomial.other(previous)?;
                (minus_one == U256::MAX && odd.is_none_or(|odd| odd == factor))
                    .then_some((previous, factor))
            })
    }

    /// Whether `id` is `d & -d`, `d`'s lowest set bit.
    fn is_lowest_bit(&mut self, id: ExprId, d: ExprId) -> bool {
        let &Node::Bin(BinOp::And, x, y) = self.pool.node(id) else {
            return false;
        };
        let negated = self.poly(d).scaled(U256::MAX);
        let negated = self.build(&negated);
        (x, y) == (d, negated) || (x, y) == (negated, d)
    }

    /// `(a, b)` when `candidate` is `mul_div(a, b, divisor)` or
    /// `divisor == 0 ? _ : mul_div(a, b, divisor)`.
    fn quotient_of(
        &mut self,
        candidate: ExprId,
        divisor: ExprId,
    ) -> Result<Option<(ExprId, ExprId)>, SortError> {
        let quotient = if let &Node::Ite(condition, _, otherwise) = self.pool.node(candidate) {
            let zero = self.pool.word(U256::ZERO);
            let d_zero = self.pool.eq(divisor, zero)?;
            if self.run(d_zero)? != condition {
                return Ok(None);
            }
            otherwise
        } else {
            candidate
        };
        if let &Node::MulDiv(a, b, by) = self.pool.node(quotient)
            && by == divisor
        {
            return Ok(Some((a, b)));
        }
        Ok(None)
    }

    /// The flag `x < y ? 1 : 0`, as EVM `LT` gives it, in normal form.
    fn flag_of_ult(&mut self, x: ExprId, y: ExprId) -> Result<ExprId, SortError> {
        let below = self.pool.ult(x, y)?;
        let one = self.pool.word(U256::from(1u8));
        let zero = self.pool.word(U256::ZERO);
        let flag = self.pool.ite(below, one, zero)?;
        self.run(flag)
    }
}
