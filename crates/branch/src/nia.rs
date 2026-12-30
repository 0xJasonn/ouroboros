//! Final queries in `crate::ints`'s integer translation, solved by Z3's nonlinear integer
//! arithmetic: for queries Bitwuzla leaves `unknown`, such as overflow checks over products of
//! two words, which bit-blasting can't settle and integers can.
//!
//! The translation is solved by three racers at once, each in a Z3 context and thread of its own:
//! two stages of Z3's own `QF_NIA` tactic, each behind that tactic's preamble (nlsat and the SMT
//! core), and Z3's default solver. `QF_NIA`'s third stage, bit-blasting with every variable bounded
//! to 64 bits, is left out: on words with carries past `2^256` it has nothing to bound, ran out of
//! memory on `x·y = 391`, and answered none of the overflow queries it was tried on. No stage wins on every
//! query: on Truebit's overflow nlsat answered in 0.07 s where the SMT core took 7 s, and on a
//! `c9_k` power the SMT core answered where nlsat didn't. `QF_NIA` runs them one after another
//! under 2 and 3 s wall-clock limits; here each runs on a work budget instead, so whether a
//! racer answers doesn't depend on load. Every answer is sound: `Unsat` holds for the real query,
//! and a model counts only once the words satisfy every conjunct by evaluation.

use std::sync::{Mutex, PoisonError};
use std::thread;

use ::z3::ast::{Bool, Int};
use ::z3::{Config, Model as Z3Model, Params, SatResult, Solver, Tactic, with_z3_config};
use ouroboros_arith::{BoolVar, Constraint, Lit, Rat, Rel};
use ouroboros_expr::{ExprId, ExprPool, Model};

use crate::Bounds;
use crate::cuts::{Stop, checked, leave_sigint};
use crate::ints::{Backend, Lifter, Term};

/// Each racer's work budget, in `rlimit` units. Every answer on overflow-bench took at most 2.1
/// million (z3's default solver on Truebit's fixed version), so this is about twice that. Z3 counts
/// these units at very different rates by racer and query: on a Solady square-root query none of
/// the racers answered, and 30 million took nlsat 12 s, the default solver 74 s and the SMT core
/// 109 s, past Bitwuzla's own 60 s. At this budget the race ends within about 15 s there.
const RLIMIT: u32 = 4_000_000;

/// The racers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Racer {
    /// `QF_NIA`'s preamble, then nlsat.
    Nlsat,
    /// `QF_NIA`'s preamble, then the SMT core on sums of monomials.
    Smt,
    /// Z3's default solver, which picks its own strategy.
    Default,
}

impl Racer {
    /// The racer as a query's log line names what decided it.
    pub fn name(self) -> &'static str {
        match self {
            Self::Nlsat => "z3-nlsat",
            Self::Smt => "z3-smt",
            Self::Default => "z3-default",
        }
    }
}

pub const RACERS: [Racer; 3] = [Racer::Nlsat, Racer::Smt, Racer::Default];

/// What the race made of a query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    /// Values under which every conjunct evaluates to true, and the racer that found them.
    Sat(Model, Racer),
    Unsat(Racer),
    /// No racer answered within its budget, or every model failed the query.
    Unknown,
}

/// The race on `conjuncts`. Once `stop` is stopped, racers still running give up; the first
/// racer to answer stops it too, which ends the others, and the race stops it when it returns,
/// so a caller waiting on `stop` is woken.
pub fn check(pool: &ExprPool, conjuncts: &[ExprId], stop: &Stop) -> Answer {
    leave_sigint();
    let answer = Mutex::new(None);
    thread::scope(|scope| {
        for racer in RACERS {
            let answer = &answer;
            scope.spawn(move || {
                let Some(found) = race(pool, conjuncts, racer, stop) else {
                    return;
                };
                let mut answer = answer.lock().unwrap_or_else(PoisonError::into_inner);
                if answer.is_none() {
                    *answer = Some(found);
                    stop.stop();
                }
            });
        }
    });
    stop.stop();
    answer
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner)
        .unwrap_or(Answer::Unknown)
}

/// One racer's answer, if it has one, as the race runs it.
pub fn race(pool: &ExprPool, conjuncts: &[ExprId], racer: Racer, stop: &Stop) -> Option<Answer> {
    with_z3_config(&Config::new(), || {
        let mut lifter = Lifter::new(pool, Bounds::new(pool, conjuncts), Ints::default(), false);
        lifter.encode(conjuncts);
        for &c in conjuncts {
            if let Some(Term::Bool(lit)) = lifter.terms.get(&c) {
                lifter.backend.add_clause(&[*lit]);
            }
        }
        let solver = solver(racer).ok()?;
        let mut params = Params::new();
        params.set_u32("rlimit", RLIMIT);
        // nlsat names its seed differently, and a solver rejects every parameter it doesn't take.
        let seed = match racer {
            Racer::Nlsat => "seed",
            Racer::Smt | Racer::Default => "random_seed",
        };
        params.set_u32(seed, 0);
        solver.set_params(&params).ok()?;
        for assertion in &lifter.backend.assertions {
            solver.assert(assertion);
        }
        match checked(&solver, stop) {
            SatResult::Unsat => Some(Answer::Unsat(racer)),
            SatResult::Unknown => None,
            SatResult::Sat => {
                let values = lifter.backend.read(&solver.get_model()?)?;
                lifter
                    .model(conjuncts, &values)
                    .map(|model| Answer::Sat(model, racer))
            }
        }
    })
}

/// The racer's solver.
fn solver(racer: Racer) -> Result<Solver, ::z3::Error> {
    let tactic = match racer {
        Racer::Default => return Ok(Solver::new()),
        Racer::Nlsat => {
            let som = params(&[("som", true)], &[]);
            let unfactored = params(&[("factor", false)], &[]);
            chain([
                preamble()?,
                Tactic::new("simplify").with(&som)?,
                Tactic::new("qfnra-nlsat").with(&unfactored)?,
            ])
        }
        Racer::Smt => {
            let som = params(&[("som", true)], &[]);
            chain([
                preamble()?,
                Tactic::new("simplify").with(&som)?,
                Tactic::new("smt"),
            ])
        }
    };
    Ok(tactic.solver())
}

/// `QF_NIA`'s preamble: simplification, value propagation and equation solving, with the
/// throttles Z3 gives it. Two of its steps take their throttles in their constructors, which the
/// C API doesn't reach (`with` rejects them): `lia2card` throttled to ranges of 1 only turns 0-1
/// variables into cardinalities, which the translation has none of, so it and `card2bv` are left
/// out, and `cofactor-term-ite` runs without its 20 MB memory cap.
fn preamble() -> Result<Tactic, ::z3::Error> {
    let ctx = params(&[], &[("max_depth", 30), ("max_steps", 5_000_000)]);
    let pull = params(
        &[("pull_cheap_ite", true), ("local_ctx", true)],
        &[("local_ctx_limit", 10_000_000)],
    );
    let cofactor = Tactic::new("cofactor-term-ite").or_else(&Tactic::create_skip());
    Ok(chain([
        Tactic::new("simplify"),
        Tactic::new("propagate-values"),
        Tactic::new("solve-eqs"),
        Tactic::new("ctx-simplify").with(&ctx)?,
        Tactic::new("simplify").with(&pull)?,
        Tactic::new("elim-uncnstr"),
        cofactor,
    ]))
}

/// The tactics one after another.
fn chain<const N: usize>(tactics: [Tactic; N]) -> Tactic {
    tactics
        .into_iter()
        .reduce(|first, then| first.and_then(&then))
        .unwrap_or_else(Tactic::create_skip)
}

fn params(bools: &[(&str, bool)], numbers: &[(&str, u32)]) -> Params {
    let mut params = Params::new();
    for &(name, value) in bools {
        params.set_bool(name, value);
    }
    for &(name, value) in numbers {
        params.set_u32(name, value);
    }
    params
}

/// The translation as Z3 terms: every product the lifter registers (the first
/// [`Backend::PRODUCTS`]) exact, every axiom and identity asserted, since they hold whenever the
/// products are right.
#[derive(Default)]
struct Ints {
    vars: Vec<Int>,
    bools: Vec<Bool>,
    assertions: Vec<Bool>,
    /// Each literal variable's value in the last model read.
    values: Vec<Option<bool>>,
}

impl Ints {
    fn lit(&self, lit: Lit) -> Bool {
        let var: usize = lit.var().into();
        let b = self
            .bools
            .get(var)
            .cloned()
            .unwrap_or_else(|| Bool::from_bool(false));
        if lit.sign() { b } else { b.not() }
    }

    fn sum(&self, terms: &[(usize, Rat)], scale: &Rat) -> Int {
        let parts: Vec<Int> = terms
            .iter()
            .filter_map(|(x, c)| Some(self.vars.get(*x)? * &numeral(&(c * scale))))
            .collect();
        if parts.is_empty() {
            Int::from_u64(0)
        } else {
            Int::add(&parts)
        }
    }

    fn constraint(&self, c: &Constraint) -> Bool {
        let scale = c
            .terms
            .iter()
            .map(|(_, a)| a)
            .chain([&c.constant])
            .fold(Rat::ONE, |l, a| lcm(&l, &denominator(a)));
        let lhs = self.sum(&c.terms, &scale);
        let rhs = numeral(&(&c.constant * &scale));
        match c.rel {
            Rel::Le => lhs.le(&rhs),
            Rel::Lt => lhs.lt(&rhs),
            Rel::Ge => lhs.ge(&rhs),
            Rel::Gt => lhs.gt(&rhs),
        }
    }

    /// The model's value for every integer variable, and its literals' values kept for
    /// [`Backend::value`].
    fn read(&mut self, model: &Z3Model) -> Option<Vec<Rat>> {
        self.values = self
            .bools
            .iter()
            .map(|b| model.eval(b, true).and_then(|v| v.as_bool()))
            .collect();
        self.vars
            .iter()
            .map(|x| parse(&model.eval(x, true)?.to_string()))
            .collect()
    }
}

impl Backend for Ints {
    /// As many as the in-house solver: Z3 spends work it doesn't count on many (see `cuts`).
    const PRODUCTS: usize = 64;
    const LAZY_AXIOMS: bool = false;

    fn new_var(&mut self, _integer: bool) -> usize {
        let x = self.vars.len();
        self.vars.push(Int::new_const(format!("x{x}")));
        x
    }

    fn new_lit(&mut self) -> Lit {
        let v = self.bools.len();
        self.bools.push(Bool::new_const(format!("b{v}")));
        Lit::new(BoolVar::from(v), true)
    }

    fn atom(&mut self, c: &Constraint) -> Lit {
        let lit = self.new_lit();
        let constraint = self.constraint(c);
        self.assertions.push(self.lit(lit).eq(&constraint));
        lit
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        let lits: Vec<Bool> = lits.iter().map(|&l| self.lit(l)).collect();
        self.assertions.push(Bool::or(&lits));
    }

    fn product(&mut self, p: usize, x: usize, y: usize) {
        if let (Some(p), Some(x), Some(y)) = (self.vars.get(p), self.vars.get(x), self.vars.get(y))
        {
            self.assertions.push(p.eq(&(x * y)));
        }
    }

    fn axiom(&mut self, clause: Vec<Constraint>) {
        let clause: Vec<Bool> = clause.iter().map(|c| self.constraint(c)).collect();
        self.assertions.push(Bool::or(&clause));
    }

    fn identity(&mut self, terms: Vec<(usize, Rat)>, constant: Rat) {
        let c = Constraint {
            terms,
            rel: Rel::Le,
            constant: -&constant,
        };
        let le = self.constraint(&c);
        let ge = self.constraint(&Constraint { rel: Rel::Ge, ..c });
        self.assertions.push(Bool::and(&[le, ge]));
    }

    fn value(&self, lit: Lit) -> Option<bool> {
        let var: usize = lit.var().into();
        let value = (*self.values.get(var)?)?;
        Some(value == lit.sign())
    }
}

/// An integer `Rat` as a Z3 numeral.
fn numeral(value: &Rat) -> Int {
    #[expect(
        clippy::expect_used,
        reason = "an integer's decimal numeral always parses"
    )]
    value.to_string().parse().expect("a numeral")
}

fn denominator(value: &Rat) -> Rat {
    let (_, bytes) = value.to_big_rational().denom().to_bytes_be();
    Rat::from_be_bytes(&bytes)
}

fn lcm(a: &Rat, b: &Rat) -> Rat {
    &(a * b) / &a.gcd(b)
}

/// A Z3 integer numeral, `123` or `(- 123)`, as a `Rat`.
fn parse(text: &str) -> Option<Rat> {
    let (negative, digits) = match text.strip_prefix("(- ").and_then(|t| t.strip_suffix(')')) {
        Some(digits) => (true, digits),
        None => (false, text),
    };
    let ten = Rat::int(10);
    let value = digits.bytes().try_fold(Rat::ZERO, |sum, digit| {
        digit
            .is_ascii_digit()
            .then(|| &(&sum * &ten) + &Rat::int(i64::from(digit - b'0')))
    })?;
    Some(if negative { -&value } else { value })
}

#[cfg(test)]
mod tests {
    use ::z3::ast::Ast;
    use alloy_primitives::U256;
    use ouroboros_expr::{BinOp, Evaluator, Sort, Value, Width, evm};

    use super::*;

    /// A tactic parameter Z3 rejects leaves its racer out of every race, silently.
    #[test]
    fn every_racer_builds() {
        with_z3_config(&Config::new(), || {
            for racer in RACERS {
                if let Err(error) = solver(racer) {
                    panic!("{racer:?}: {error:?}");
                }
            }
        });
    }

    #[test]
    fn numerals_parse_both_signs_and_reject_the_rest() {
        assert_eq!(parse("1234"), Some(Rat::int(1234)));
        assert_eq!(parse("(- 7)"), Some(Rat::int(-7)));
        assert_eq!(parse("0"), Some(Rat::ZERO));
        assert_eq!(parse("x1"), None);
        assert_eq!(parse("1/2"), None);
    }

    /// `x·y < x` with `x, y < 2^100` and `y ≥ 1`: the product can't wrap, so it is at least `x`.
    #[test]
    fn a_product_bound_is_refuted() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let small = pool.word(U256::from(1u8) << 100usize);
        let zero = pool.word(U256::ZERO);
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let conjuncts = [
            pool.ult(x, small).unwrap(),
            pool.ult(y, small).unwrap(),
            pool.ult(product, x).unwrap(),
            pool.ult(zero, y).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// `x·x = 2` has no integer root: refuted only with the product exact, since every bound
    /// and order axiom on it holds at a real root.
    #[test]
    fn a_square_with_no_integer_root_is_refuted() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let small = pool.word(U256::from(1u8) << 100usize);
        let two = pool.word(U256::from(2u8));
        let square = pool.bin(BinOp::Mul, x, x).unwrap();
        let conjuncts = [pool.ult(x, small).unwrap(), pool.eq(square, two).unwrap()];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// `mulDiv`'s high half: with both factors below 2^128 the product can't reach `2^256 − 1`,
    /// so `mulmod(x, y, not(0))` is the wrapped product itself. Refuted only with `MULMOD` exact.
    #[test]
    fn a_mulmod_by_the_largest_word_is_the_product_below_it() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let small = pool.word(U256::from(1u8) << 128usize);
        let all = pool.word(U256::MAX);
        let high = pool.mulmod(x, y, all).unwrap();
        let low = pool.bin(BinOp::Mul, x, y).unwrap();
        let same = pool.eq(high, low).unwrap();
        let conjuncts = [
            pool.ult(x, small).unwrap(),
            pool.ult(y, small).unwrap(),
            pool.not(same).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// `ADDMOD` by a modulus that is 0 is 0, as the EVM has it.
    #[test]
    fn an_addmod_by_zero_is_zero() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let n = pool.var("n", Sort::BitVec(Width::WORD)).unwrap();
        let zero = pool.word(U256::ZERO);
        let sum = pool.addmod(x, y, n).unwrap();
        let nonzero = pool.eq(sum, zero).unwrap();
        let conjuncts = [pool.eq(n, zero).unwrap(), pool.not(nonzero).unwrap()];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// `mulDiv(x, y, 0)` is 0, as `DIV` by zero gives.
    #[test]
    fn a_mul_div_by_zero_is_zero() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let d = pool.var("d", Sort::BitVec(Width::WORD)).unwrap();
        let zero = pool.word(U256::ZERO);
        let quotient = pool.mul_div(x, y, d).unwrap();
        let nonzero = pool.eq(quotient, zero).unwrap();
        let conjuncts = [pool.eq(d, zero).unwrap(), pool.not(nonzero).unwrap()];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// Uniswap's `int128 liquidity`: a value below `2^127` sign-extends from byte 15 to itself.
    /// As a fresh word, the extension took any value and every racer found a model.
    #[test]
    fn a_nonnegative_int128_sign_extends_to_itself() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let byte = pool.word(U256::from(15u8));
        let bound = pool.word(U256::from(1u8) << 127);
        let extended = pool.bin(BinOp::SignExtend, byte, x).unwrap();
        let same = pool.eq(extended, x).unwrap();
        let conjuncts = [pool.ult(x, bound).unwrap(), pool.not(same).unwrap()];
        for racer in RACERS {
            let answer = race(&pool, &conjuncts, racer, &Stop::default());
            assert!(
                matches!(answer, Some(Answer::Unsat(_))),
                "{racer:?}: {answer:?}"
            );
        }
    }

    /// ABDK's `mul` of signed 64.64 numbers, `(x·y) >> 64` rounded down: with `x ≥ 0 > y` it is
    /// `−(x·−y >> 64)` or one less. As a fresh word, the shift took any value.
    #[test]
    fn every_racer_rounds_a_negative_fixed_point_product_down() {
        let mut pool = ExprPool::new();
        let (zero, one) = (pool.word(U256::ZERO), pool.word(U256::from(1u8)));
        let (byte, amount) = (pool.word(U256::from(15u8)), pool.word(U256::from(64u8)));
        let [x, y] = ["x", "y"].map(|name| {
            let word = pool.var(name, Sort::BitVec(Width::WORD)).unwrap();
            pool.bin(BinOp::SignExtend, byte, word).unwrap()
        });
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let rounded = pool.bin(BinOp::Sar, amount, product).unwrap();
        let negated = pool.bin(BinOp::Sub, zero, y).unwrap();
        let positive = pool.bin(BinOp::Mul, x, negated).unwrap();
        let magnitude = pool.bin(BinOp::Sar, amount, positive).unwrap();
        let sum = pool.bin(BinOp::Add, rounded, magnitude).unwrap();
        let below = pool.bin(BinOp::Add, sum, one).unwrap();
        let negative_x = pool.slt(x, zero).unwrap();
        let exact = pool.eq(sum, zero).unwrap();
        let one_less = pool.eq(below, zero).unwrap();
        let conjuncts = [
            pool.not(negative_x).unwrap(),
            pool.slt(y, zero).unwrap(),
            pool.not(exact).unwrap(),
            pool.not(one_less).unwrap(),
        ];
        for racer in RACERS {
            let answer = race(&pool, &conjuncts, racer, &Stop::default());
            assert_eq!(answer, Some(Answer::Unsat(racer)));
        }
    }

    /// `SAR` by amounts below, at and past the width, constant and chosen by the path, gives
    /// the interpreter's result and no other, for words of both signs.
    #[test]
    fn arithmetic_shifts_give_the_evms_words() {
        let minus = |n: u64| U256::ZERO - U256::from(n);
        let min = U256::from(1u8) << 255;
        for value in [U256::from(7u8), minus(7), minus(1), min, U256::MAX >> 1] {
            for (amount, chosen) in [(0u64, false), (64, false), (255, false), (256, false)]
                .into_iter()
                .chain([(1, true), (1000, true)])
            {
                let mut pool = ExprPool::new();
                let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
                let long = pool.var("long", Sort::Bool).unwrap();
                let mut by = pool.word(U256::from(amount));
                if chosen {
                    let other = pool.word(U256::from(3u8));
                    by = pool.ite(long, by, other).unwrap();
                }
                let shifted = pool.bin(BinOp::Sar, by, x).unwrap();
                let expected = pool.word(evm::sar(U256::from(amount), value));
                let value = pool.word(value);
                let right = pool.eq(shifted, expected).unwrap();
                let wrong = pool.not(right).unwrap();
                let is = pool.eq(x, value).unwrap();
                let answer =
                    |last| race(&pool, &[is, long, last], Racer::Default, &Stop::default());
                let found = answer(right);
                assert!(
                    matches!(found, Some(Answer::Sat(..))),
                    "{amount}: {found:?}"
                );
                let found = answer(wrong);
                assert!(
                    matches!(found, Some(Answer::Unsat(_))),
                    "{amount}: {found:?}"
                );
            }
        }
    }

    /// ABDK's `inv(inv(x))` is `x` for a negative 64.64 number of magnitude below 1: with
    /// `a = 2^128 / |x|`, `a·(2^128 / a − |x|) < |x| ≤ a`. The word of each quotient, and the
    /// case for each sign, hid this from every racer, though the path fixes both signs.
    #[test]
    fn a_small_negative_number_is_the_inverse_of_its_inverse() {
        let mut pool = ExprPool::new();
        let zero = pool.word(U256::ZERO);
        let byte = pool.word(U256::from(15u8));
        let one = pool.word(U256::from(1u8) << 128);
        let least = pool.word(U256::ZERO - (U256::from(1u8) << 64));
        let word = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let x = pool.bin(BinOp::SignExtend, byte, word).unwrap();
        let inverse = pool.bin(BinOp::SDiv, one, x).unwrap();
        let back = pool.bin(BinOp::SDiv, one, inverse).unwrap();
        let same = pool.eq(back, x).unwrap();
        let conjuncts = [
            pool.slt(x, zero).unwrap(),
            pool.slt(least, x).unwrap(),
            pool.not(same).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// Factors below `2^128` have no high word.
    #[test]
    fn small_factors_have_no_high_word() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let bound = pool.word(U256::from(1u8) << 128);
        let zero = pool.word(U256::ZERO);
        let high = pool.mul_high(x, y).unwrap();
        let none = pool.eq(high, zero).unwrap();
        let conjuncts = [
            pool.ult(x, bound).unwrap(),
            pool.ult(y, bound).unwrap(),
            pool.not(none).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Unsat(_)), "{answer:?}");
    }

    /// A product past the word, divided back below it: models of its high word and of its
    /// quotient hold.
    #[test]
    fn a_product_past_the_word_has_a_model() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let d = pool.var("d", Sort::BitVec(Width::WORD)).unwrap();
        let big = pool.word(U256::from(1u8) << 200);
        let five = pool.word(U256::from(5u8));
        let seven = pool.word(U256::from(7u8));
        let high = pool.mul_high(x, y).unwrap();
        let quotient = pool.mul_div(x, y, d).unwrap();
        let conjuncts = [
            pool.ult(big, x).unwrap(),
            pool.eq(high, five).unwrap(),
            pool.eq(quotient, seven).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Sat(..)), "{answer:?}");
    }

    /// `mul_div` at both edges of its no-wrap bound, with every input pinned: `MAX·MAX / MAX`,
    /// whose high word is just below `d` and whose quotient is the largest word, and
    /// `MAX·MAX / (MAX − 1)`, whose high word reaches `d` and whose quotient wraps. Both have
    /// their model.
    #[test]
    fn a_mul_div_at_the_edge_of_wrapping_has_a_model() {
        for divisor in [U256::MAX, U256::MAX - U256::from(1u8)] {
            let mut pool = ExprPool::new();
            let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
            let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
            let d = pool.var("d", Sort::BitVec(Width::WORD)).unwrap();
            let max = pool.word(U256::MAX);
            let by = pool.word(divisor);
            let quotient = pool.mul_div(x, y, d).unwrap();
            let expected = pool.word(evm::mul_div(U256::MAX, U256::MAX, divisor));
            let conjuncts = [
                pool.eq(x, max).unwrap(),
                pool.eq(y, max).unwrap(),
                pool.eq(d, by).unwrap(),
                pool.eq(quotient, expected).unwrap(),
            ];
            let answer = check(&pool, &conjuncts, &Stop::default());
            assert!(matches!(answer, Answer::Sat(..)), "{divisor}: {answer:?}");
        }
    }

    /// Two products of one factor whose other factors are equal: `x·y = x·z` with `y = z`,
    /// `x = 3` and `y = 5`. Its model holds.
    #[test]
    fn equal_products_of_a_shared_factor_have_a_model() {
        let mut pool = ExprPool::new();
        let [x, y, z] =
            ["x", "y", "z"].map(|name| pool.var(name, Sort::BitVec(Width::WORD)).unwrap());
        let three = pool.word(U256::from(3u8));
        let five = pool.word(U256::from(5u8));
        let left = pool.bin(BinOp::Mul, x, y).unwrap();
        let right = pool.bin(BinOp::Mul, x, z).unwrap();
        let conjuncts = [
            pool.eq(left, right).unwrap(),
            pool.eq(y, z).unwrap(),
            pool.eq(x, three).unwrap(),
            pool.eq(y, five).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Sat(..)), "{answer:?}");
    }

    /// `addmod(x, y, n)` with `x, y < n` wraps at `n`, past the word: a model of it holds.
    #[test]
    fn an_addmod_past_the_word_has_a_model() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let n = pool.var("n", Sort::BitVec(Width::WORD)).unwrap();
        let big = pool.word(U256::MAX - U256::from(10u8));
        let sum = pool.addmod(x, y, n).unwrap();
        let one = pool.word(U256::from(1u8));
        let conjuncts = [
            pool.ult(big, n).unwrap(),
            pool.ult(x, n).unwrap(),
            pool.ult(y, n).unwrap(),
            pool.ult(big, x).unwrap(),
            pool.eq(sum, one).unwrap(),
        ];
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Sat(..)), "{answer:?}");
    }

    /// `keccak(x) = 5` holds in the translation, where the hash is a free value, but no model
    /// of it holds for the query, so the race answers nothing.
    #[test]
    fn a_model_that_breaks_the_query_answers_nothing() {
        let mut pool = ExprPool::new();
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let bytes: Vec<ExprId> = (0..32u16)
            .rev()
            .map(|byte| pool.extract(byte * 8 + 7, byte * 8, x).unwrap())
            .collect();
        let hash = pool.keccak(&bytes).unwrap();
        let five = pool.word(U256::from(5u8));
        let conjuncts = [pool.eq(hash, five).unwrap()];
        let stop = Stop::default();
        let answer = check(&pool, &conjuncts, &stop);
        assert_eq!(answer, Answer::Unknown);
        // Ended with no answer, it still wakes whoever waits on `stop`.
        assert!(stop.stopped_within(std::time::Duration::ZERO));
    }

    /// `x·y = 391` with both factors above 1 and below 391: 17·23 is the only model.
    fn factors(pool: &mut ExprPool) -> [ExprId; 5] {
        let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
        let y = pool.var("y", Sort::BitVec(Width::WORD)).unwrap();
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let target = pool.word(U256::from(391u16));
        let one = pool.word(U256::from(1u8));
        [
            pool.eq(product, target).unwrap(),
            pool.ult(one, x).unwrap(),
            pool.ult(one, y).unwrap(),
            pool.ult(x, target).unwrap(),
            pool.ult(y, target).unwrap(),
        ]
    }

    /// Each racer alone, so one that stops answering doesn't hide behind the others.
    #[test]
    fn every_racer_finds_a_model() {
        let mut pool = ExprPool::new();
        let conjuncts = factors(&mut pool);
        for racer in RACERS {
            let answer = race(&pool, &conjuncts, racer, &Stop::default());
            assert!(
                matches!(answer, Some(Answer::Sat(_, r)) if r == racer),
                "{racer:?}: {answer:?}"
            );
        }
    }

    #[test]
    fn a_model_satisfies_every_conjunct() {
        let mut pool = ExprPool::new();
        let conjuncts = factors(&mut pool);
        let Answer::Sat(model, _) = check(&pool, &conjuncts, &Stop::default()) else {
            panic!("391 = 17·23");
        };
        let mut evaluator = Evaluator::new(&pool, &model);
        for c in conjuncts {
            assert_eq!(evaluator.eval(c), Value::Bool(true));
        }
    }

    /// `t < 0 < s` and `(t / s − 1)·s > t` over `int24`s, Uniswap V3's tick `compress`: each
    /// racer ran out of work on it while the product multiplied two's-complement words.
    #[test]
    fn every_racer_refutes_a_rounded_down_tick_above_the_tick() {
        let mut pool = ExprPool::new();
        let (zero, one) = (pool.word(U256::ZERO), pool.word(U256::from(1u8)));
        let byte = pool.word(U256::from(2u8));
        let [t, s] = ["t", "s"].map(|name| {
            let word = pool.var(name, Sort::BitVec(Width::WORD)).unwrap();
            pool.bin(BinOp::SignExtend, byte, word).unwrap()
        });
        let quotient = pool.bin(BinOp::SDiv, t, s).unwrap();
        let compressed = pool.bin(BinOp::Sub, quotient, one).unwrap();
        let product = pool.bin(BinOp::Mul, compressed, s).unwrap();
        let conjuncts = [
            pool.slt(zero, s).unwrap(),
            pool.slt(t, zero).unwrap(),
            pool.slt(t, product).unwrap(),
        ];
        for racer in RACERS {
            let answer = race(&pool, &conjuncts, racer, &Stop::default());
            assert_eq!(answer, Some(Answer::Unsat(racer)));
        }
        // The other side of `compress`: with no remainder the quotient needs no rounding.
        let remainder = pool.bin(BinOp::SMod, t, s).unwrap();
        let exact = pool.bin(BinOp::Mul, quotient, s).unwrap();
        let conjuncts = [
            pool.slt(zero, s).unwrap(),
            pool.slt(t, zero).unwrap(),
            pool.eq(remainder, zero).unwrap(),
            pool.slt(t, exact).unwrap(),
        ];
        for racer in RACERS {
            let answer = race(&pool, &conjuncts, racer, &Stop::default());
            assert_eq!(answer, Some(Answer::Unsat(racer)));
        }
    }

    /// A Uniswap V2 swap that keeps `k` only up to rounding: `out = in·997·r1 / (r0·1000 +
    /// in·997)` with a loss at `(r0·1000 + in·997)·(r1 − out) ≤ r0·r1·1000`, and Solidity's
    /// overflow checks. No word of it is signed, and with `r1 − out` split into a sign and a
    /// magnitude no racer found a model.
    #[test]
    fn a_product_of_an_unsigned_difference_has_a_model() {
        let mut pool = ExprPool::new();
        let zero = pool.word(U256::ZERO);
        let [thousand, fee] = [1000u16, 997].map(|n| pool.word(U256::from(n)));
        let [paid, r0, r1] = ["in", "r0", "r1"].map(|name| {
            let narrow = pool
                .var(name, Sort::BitVec(Width::new(112).unwrap()))
                .unwrap();
            pool.zero_extend(144, narrow).unwrap()
        });
        let paid_with_fee = pool.bin(BinOp::Mul, paid, fee).unwrap();
        let numerator = pool.bin(BinOp::Mul, paid_with_fee, r1).unwrap();
        let scaled = pool.bin(BinOp::Mul, r0, thousand).unwrap();
        let denominator = pool.bin(BinOp::Add, scaled, paid_with_fee).unwrap();
        let out = pool.bin(BinOp::Div, numerator, denominator).unwrap();
        let left = pool.bin(BinOp::Sub, r1, out).unwrap();
        let after = pool.bin(BinOp::Mul, denominator, left).unwrap();
        let reserves = pool.bin(BinOp::Mul, r0, r1).unwrap();
        let before = pool.bin(BinOp::Mul, reserves, thousand).unwrap();
        let mut conjuncts = Vec::new();
        for x in [paid, r0, r1] {
            conjuncts.push(pool.ult(zero, x).unwrap());
        }
        let underflows = pool.ult(r1, out).unwrap();
        conjuncts.push(pool.not(underflows).unwrap());
        let divided_back = pool.bin(BinOp::Div, after, denominator).unwrap();
        conjuncts.push(pool.eq(divided_back, left).unwrap());
        let grew = pool.ult(before, after).unwrap();
        conjuncts.push(pool.not(grew).unwrap());
        let answer = check(&pool, &conjuncts, &Stop::default());
        assert!(matches!(answer, Answer::Sat(..)), "{answer:?}");
    }

    /// How many of Z3's assertions for `conjuncts` are clauses of three, as the axioms on a pair
    /// of products are.
    fn clauses_of_three(pool: &ExprPool, conjuncts: &[ExprId]) -> usize {
        with_z3_config(&Config::new(), || {
            let bounds = Bounds::new(pool, conjuncts);
            let mut lifter = Lifter::new(pool, bounds, Ints::default(), false);
            lifter.encode(conjuncts);
            let assertions = &lifter.backend.assertions;
            assertions
                .iter()
                .filter(|clause| clause.decl().name() == "or" && clause.num_children() == 3)
                .count()
        })
    }

    /// Z3 is told how far apart two products of one factor are only where one is a division's
    /// divisor times its quotient: told it of every pair, it took twice as long on Cetus.
    #[test]
    fn only_a_divisions_product_gets_its_gap_up_front() {
        let mut pool = ExprPool::new();
        let [x, y, z] = ["x", "y", "z"].map(|name| {
            let half = pool.var(name, Sort::BitVec(Width::new(128).unwrap()));
            pool.zero_extend(128, half.unwrap()).unwrap()
        });
        let one = pool.bin(BinOp::Mul, x, y).unwrap();
        let other = pool.bin(BinOp::Mul, x, z).unwrap();
        let products = [pool.ult(one, other).unwrap()];
        // Each order of the pair, without its gap.
        assert_eq!(clauses_of_three(&pool, &products), 2);

        let quotient = pool.bin(BinOp::Div, y, x).unwrap();
        let alone = [pool.ult(quotient, z).unwrap()];
        let beside = [alone[0], pool.ult(other, y).unwrap()];
        // Beside the division's `x·q`: each order of the pair and its gap.
        assert_eq!(
            clauses_of_three(&pool, &beside),
            clauses_of_three(&pool, &alone) + 4
        );
    }
}
