//! Cut proofs: `Unsat` for a final query whose chained divisions no bit-blasting solver
//! settles, such as the seven Newton steps of Solady's `sqrt`.
//!
//! Each divisor is a cut: bounds `lower * v <= d <= upper * v + 1` on it in terms of an
//! input variable `v`, proved before the next divisor is looked at. Once proved, the
//! divisor is abstracted to a fresh value with only its bounds, so every proof sees one
//! step of the computation, and the final query sees the last step with the bounds of
//! everything before it. A Newton step then needs only "`z` within `(1 + e) * v` gives
//! `z'` within `(1 + e') * v`", which Z3's nonlinear integer arithmetic proves in well
//! under a second at 256 bits, where Bitwuzla and cvc5 can't prove one step of AM-GM in
//! two minutes, nor Z3 the whole chain at once. This is how Gappa needed the steps of
//! GMP's square root stated (Melquiond, 2019), with the bounds found by search here
//! instead of written by hand.
//!
//! The bounds' constants come from bisection, each candidate checked, so a wrong guess
//! only costs a check. Every check is over integers: the bitvector operations are encoded
//! exactly where the encoding is cheap and by fresh values with sound bounds elsewhere, and
//! dropping constraints only weakens a check's hypotheses, so `Unsat` holds for the real
//! query; a `Sat` here means nothing and is never reported.

use std::str::FromStr;
use std::sync::{Condvar, Mutex, Once, PoisonError};
use std::thread;
use std::time::Duration;

use ::z3::ast::{Bool, Int};
use ::z3::{Config, Params, SatResult, Solver, StatisticsValue, Tactic, with_z3_config};
use alloy_primitives::{U256, U512};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Node, Sort};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::Bounds;

/// Stops Z3 from taking SIGINT, before its first use. By default each check installs a
/// handler that only cancels that check, so interrupting a run waited for the check after
/// it, and the one after that: over ten minutes in cut proofs.
pub(crate) fn leave_sigint() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| ::z3::set_global_param("ctrl_c", "false"));
}

/// Z3's work budget per check, in `rlimit` units, so answers don't depend on load. The
/// checks that hold take well under it; the ones that don't are what it cuts short.
const RLIMIT: u32 = 2_000_000;
/// Checks per query, across every bound searched for.
const MAX_CHECKS: usize = 1_500;
/// Z3's search steps per query, across its checks (see [`search_steps`]) and with
/// [`UNKNOWN_STEPS`] for each that ran out of [`RLIMIT`], about 2.5 minutes. Set when every
/// counter counted, as 25 million, and scaled by the [`SEARCH_COUNTERS`]' share of that sum on
/// Solady's `sqrt` (Test115) under Z3 5.1.0, 0.676, so the budget buys the search it did. That
/// proof now counts 9.96 million in 80 s under Z3 5.4.1: 682 checks, as under 5.1.0.
const MAX_STEPS: u64 = 17_000_000;
/// What a check cut short at [`RLIMIT`] counts for, in search steps: such checks took
/// 1.6-2.7 s each while counting only tens of thousands of steps. 300,000 when every counter
/// counted, scaled as [`MAX_STEPS`] is.
const UNKNOWN_STEPS: u64 = 200_000;
/// How long a stopped check may run on before it is interrupted again. Z3 clears its cancel flag
/// whenever it enters or leaves a work budget (`reslimit::push` and `pop`), as each check does
/// when it starts, and an nlsat call nested in one begins with a flag of its own, clear: one
/// interrupt just before either is lost, and the check runs on.
const INTERRUPT_AGAIN: Duration = Duration::from_millis(10);
/// The counters of Z3's search that [`search_steps`] counts: the SMT core's and nlsat's. Each
/// counted the same, to within 1%, under Z3 5.1.0 and 5.4.1 on the 76 checks the two shared
/// on Test115, with the same answers; a counter a later release adds can't change the budget.
const SEARCH_COUNTERS: [&str; 12] = [
    "decisions",
    "conflicts",
    "propagations",
    "binary propagations",
    "added eqs",
    "final checks",
    "restarts",
    "nlsat decisions",
    "nlsat conflicts",
    "nlsat propagations",
    "nlsat stages",
    "nlsat restarts",
];
/// Products of two unknowns, and divisions by one, in a check. Z3 spends work it doesn't
/// count on many: `x ** MAX`, 256 squarings, took it 73 s at any `rlimit`.
const MAX_PRODUCTS: usize = 32;
/// The highest polynomial degree in a check. Z3 doesn't stop at its `rlimit` on high
/// powers: `x^(2^k) mod 2^256 == 126` came back unsat in 0.01 s at degree 4, unknown after
/// 0.7 s at 8 and after 18 s at 16, and ran past 20 s at 32.
const MAX_DEGREE: u32 = 8;
/// Bits of a bound's constant past its leading one. On Solady's `sqrt` 6 is about the
/// least: 4 can loosen the bound on its first guess from a factor of 2.84 to 3, and from 3
/// the error recurrence leaves seven steps up to 1.9 from the root at 128 bits.
const MANTISSA_BITS: u32 = 6;
/// The largest coefficient tried, `2^MAX_EXP`, and the smallest excess, `2^MIN_EXP`.
const MAX_EXP: i32 = 64;
const MIN_EXP: i32 = -256;
/// The constants further bounds may be off by, `c * v - slack <= term <= c' * v + slack`:
/// floors lose up to 1 each, so `(i >> 1) + (i >> 3)` is `5/8 * i` only to within 2, and
/// for small `i` no `c` near 5/8 bounds it without a slack of 8; the step after it then
/// needs slack above too. A seed that is a constant plus a multiple of the input needs
/// more: Solmate's seed for inputs below 2^24 is about `45 + i * i / 2^18`, 45 times a
/// root of 1 and 2.8 times one of 4096, so no `c` near 2.8 bounds it without a slack of
/// 64, and roots below 16 went unproved. The first bounds are off by 0 below and 1
/// above, which the last Newton steps need, as they end within 1 of the root.
/// A wider slack is searched only where it halves the gap between the coefficients:
/// Solady's seed is 2.84 times its root at any size, so it never does, and Test115 took
/// 151 s with every slack searched, 121 s with only 8.
const SLACKS: [u64; 2] = [8, 64];
/// Shift amounts with at most this many possible values become a case per value.
const SHIFT_VALUES: usize = 64;

/// What [`prove`] found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The conjuncts can't all hold.
    Proved {
        cuts: usize,
        checks: usize,
        steps: u64,
    },
    NotProved {
        cuts: usize,
        checks: usize,
        steps: u64,
    },
}

/// A request, from another thread, that [`prove`] or [`crate::nia::check`] give up: checks not
/// yet started are skipped, and Z3 is interrupted in the one running.
#[derive(Debug, Default)]
pub struct Stop {
    stopped: Mutex<bool>,
    wake: Condvar,
}

impl Stop {
    pub fn stop(&self) {
        *self.stopped.lock().unwrap_or_else(PoisonError::into_inner) = true;
        self.wake.notify_all();
    }

    fn stopped(&self) -> bool {
        *self.stopped.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whether this is stopped within `timeout`, waiting for it until then.
    pub fn stopped_within(&self, timeout: Duration) -> bool {
        let stopped = self.stopped.lock().unwrap_or_else(PoisonError::into_inner);
        let (stopped, _) = self
            .wake
            .wait_timeout_while(stopped, timeout, |stopped| !*stopped)
            .unwrap_or_else(PoisonError::into_inner);
        *stopped
    }
}

/// Whether the integer encoding alone refutes `conjuncts`, in one check of at most
/// `rlimit` units: no cuts, and quotients and products exact where the bounds allow, which
/// a bitvector solver would bit-blast. With the search steps the check took.
pub fn refutes(pool: &ExprPool, conjuncts: &[ExprId], rlimit: u32) -> (bool, u64) {
    let stop = Stop::default();
    let mut prover = Prover {
        pool,
        conjuncts,
        stop: &stop,
        bounds: Bounds::new(pool, conjuncts),
        rlimit,
        cuts: Vec::new(),
        checks: 0,
        steps: 0,
    };
    let refuted = prover.unsat(None, None);
    (refuted, prover.steps)
}

/// Whether `conjuncts` provably can't all hold, by cuts at their divisors, or with no
/// divisor to cut, by the integer encoding alone. Once `stop` is stopped, every check
/// left answers `unknown`.
pub fn prove(pool: &ExprPool, conjuncts: &[ExprId], stop: &Stop) -> Outcome {
    let mut prover = Prover {
        pool,
        conjuncts,
        stop,
        bounds: Bounds::new(pool, conjuncts),
        rlimit: RLIMIT,
        cuts: Vec::new(),
        checks: 0,
        steps: 0,
    };
    let nodes = pool.reachable_all(conjuncts);
    let scales: Vec<ExprId> = nodes
        .iter()
        .copied()
        .filter(|&id| {
            matches!(pool.node(id), Node::Var(_)) && matches!(pool.sort(id), Sort::BitVec(_))
        })
        .collect();
    let mut divisors: Vec<ExprId> = nodes
        .iter()
        .filter_map(|&id| match *pool.node(id) {
            Node::Bin(BinOp::Div | BinOp::Mod, _, divisor)
                if pool.const_value(divisor).is_none() && !is_input(pool, divisor) =>
            {
                Some(divisor)
            }
            Node::Bin(_, _, _)
            | Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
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
            | Node::Apply { fun: _, args: _ } => None,
        })
        .collect();
    divisors.sort_unstable();
    divisors.dedup();
    // Without cuts, quotients keep their exact encoding, which proved Test77's `x ** 4`
    // at once where the check after cuts, with the divisors abstracted, never did. Cuts
    // only abstract terms within bounds every model keeps, so a model here is one of the
    // check with cuts too, and no cut can help.
    match prover.check(None, None) {
        SatResult::Unsat => {
            return Outcome::Proved {
                cuts: 0,
                checks: prover.checks,
                steps: prover.steps,
            };
        }
        SatResult::Sat => divisors.clear(),
        SatResult::Unknown => {}
    }
    let tried = !divisors.is_empty();
    for divisor in divisors {
        for &scale in &scales {
            if prover.checks >= MAX_CHECKS {
                break;
            }
            if let Some(cut) = prover.cut(divisor, scale) {
                prover.cuts.push(cut);
            }
        }
    }
    let cuts = prover.cuts.len();
    if tried && prover.unsat(None, None) {
        Outcome::Proved {
            cuts,
            checks: prover.checks,
            steps: prover.steps,
        }
    } else {
        Outcome::NotProved {
            cuts,
            checks: prover.checks,
            steps: prover.steps,
        }
    }
}

/// A variable, or one zero-extended: nothing to bound it by but itself.
fn is_input(pool: &ExprPool, mut id: ExprId) -> bool {
    loop {
        match *pool.node(id) {
            Node::Var(_) => return true,
            Node::ZeroExtend { by: _, arg } => id = arg,
            Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
            | Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Concat(_, _)
            | Node::Extract {
                hi: _,
                lo: _,
                arg: _,
            }
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => return false,
        }
    }
}

/// `num / 2^log_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ratio {
    num: U512,
    log_den: u32,
}

impl Ratio {
    /// `(2^MANTISSA_BITS + mantissa) * 2^(exp - MANTISSA_BITS)`, a power of two at mantissa 0.
    fn at(exp: i32, mantissa: u64) -> Self {
        let num = U512::from((1u64 << MANTISSA_BITS) + mantissa);
        let exp = exp - i32::try_from(MANTISSA_BITS).unwrap_or(0);
        if exp >= 0 {
            Self {
                num: num << exp.unsigned_abs() as usize,
                log_den: 0,
            }
        } else {
            Self {
                num,
                log_den: exp.unsigned_abs(),
            }
        }
    }

    fn half(self) -> Self {
        Self {
            num: self.num,
            log_den: self.log_den + 1,
        }
    }

    fn plus(self, other: Self) -> Self {
        let log_den = self.log_den.max(other.log_den);
        let scale = |r: Self| r.num << (log_den - r.log_den) as usize;
        Self {
            num: scale(self) + scale(other),
            log_den,
        }
    }
}

/// `lower * scale <= term <= upper * scale + 1` and, for each of [`SLACKS`],
/// `slacked.0 * scale - slack <= term <= slacked.1 * scale + slack`, each if known.
#[derive(Clone, Copy, Debug)]
struct Cut {
    term: ExprId,
    scale: ExprId,
    lower: Option<Ratio>,
    upper: Option<Ratio>,
    slacked: [(Option<Ratio>, Option<Ratio>); SLACKS.len()],
}

#[derive(Clone, Copy)]
enum Claim {
    /// `term >= c * scale - slack`.
    Lower(Ratio, u64),
    /// `term <= c * scale + slack`.
    Upper(Ratio, u64),
}

struct Prover<'a> {
    pool: &'a ExprPool,
    conjuncts: &'a [ExprId],
    stop: &'a Stop,
    bounds: Bounds,
    /// Z3's `rlimit` per check.
    rlimit: u32,
    cuts: Vec<Cut>,
    checks: usize,
    steps: u64,
}

impl Prover<'_> {
    /// The tightest bounds on `term` by `scale` that check, if it has an upper one.
    fn cut(&mut self, term: ExprId, scale: ExprId) -> Option<Cut> {
        let zero = Ratio {
            num: U512::ZERO,
            log_den: 0,
        };
        let loosest = Ratio::at(MAX_EXP, 0);
        if !self.holds(term, scale, Claim::Upper(loosest, 1)) {
            return None;
        }
        let lower = self.lower(term, scale, 0);
        let base = lower.unwrap_or(zero);
        let upper = self.upper(term, scale, base, 1);
        let mut slacked = [(None, None); SLACKS.len()];
        let mut narrower: Option<Option<Ratio>> = None;
        for (bounds, slack) in slacked.iter_mut().zip(SLACKS) {
            // Searching costs about 30 checks; one tells whether this slack at least
            // halves how far the narrower one's upper coefficient is above the lower.
            if let Some(Some(upper)) = narrower
                && !self.holds(term, scale, Claim::Upper(base.plus(upper).half(), slack))
            {
                break;
            }
            *bounds = (
                self.lower(term, scale, slack),
                self.upper(term, scale, base, slack),
            );
            narrower = Some(bounds.1);
        }
        Some(Cut {
            term,
            scale,
            lower,
            upper,
            slacked,
        })
    }

    /// The largest `c` with `term >= c * scale - slack`, to `MANTISSA_BITS` bits.
    fn lower(&mut self, term: ExprId, scale: ExprId, slack: u64) -> Option<Ratio> {
        let check = |prover: &mut Self, c: Ratio| prover.holds(term, scale, Claim::Lower(c, slack));
        if !check(self, Ratio::at(-MAX_EXP, 0)) {
            return None;
        }
        // `lo` holds; `hi` doesn't, or is past the range.
        let (mut lo, mut hi) = (-MAX_EXP, MAX_EXP + 1);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if check(self, Ratio::at(mid, 0)) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let (mut m_lo, mut m_hi) = (0u64, 1u64 << MANTISSA_BITS);
        while m_hi - m_lo > 1 {
            let mid = m_lo + (m_hi - m_lo) / 2;
            if check(self, Ratio::at(lo, mid)) {
                m_lo = mid;
            } else {
                m_hi = mid;
            }
        }
        Some(Ratio::at(lo, m_lo))
    }

    /// The smallest `base + e` with `term <= (base + e) * scale + slack`, `e` to
    /// `MANTISSA_BITS` bits, if one at most `base + 2^MAX_EXP` holds.
    fn upper(&mut self, term: ExprId, scale: ExprId, base: Ratio, slack: u64) -> Option<Ratio> {
        let check = |prover: &mut Self, e: Ratio| {
            prover.holds(term, scale, Claim::Upper(base.plus(e), slack))
        };
        if check(self, Ratio::at(MIN_EXP, 0)) {
            return Some(base.plus(Ratio::at(MIN_EXP, 0)));
        }
        if !check(self, Ratio::at(MAX_EXP, 0)) {
            return None;
        }
        // `hi` holds, `lo` doesn't.
        let (mut lo, mut hi) = (MIN_EXP, MAX_EXP);
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if check(self, Ratio::at(mid, 0)) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        // Between 2^(hi - 1), which fails, and 2^hi, which holds.
        let (mut m_lo, mut m_hi) = (0u64, 1u64 << MANTISSA_BITS);
        while m_hi - m_lo > 1 {
            let mid = m_lo + (m_hi - m_lo) / 2;
            if check(self, Ratio::at(hi - 1, mid)) {
                m_hi = mid;
            } else {
                m_lo = mid;
            }
        }
        let e = if m_hi == 1 << MANTISSA_BITS {
            Ratio::at(hi, 0)
        } else {
            Ratio::at(hi - 1, m_hi)
        };
        Some(base.plus(e))
    }

    fn holds(&mut self, term: ExprId, scale: ExprId, claim: Claim) -> bool {
        self.unsat(Some(term), Some((scale, claim)))
    }

    /// Whether the conjuncts, with the cut terms other than `open` abstracted, contradict
    /// `claim` about `open`, or, with no claim, each other. Conjuncts with nonlinear terms
    /// `open` doesn't have are left out: they cost the solver and rarely bear on one step.
    fn unsat(&mut self, open: Option<ExprId>, claim: Option<(ExprId, Claim)>) -> bool {
        self.check(open, claim) == SatResult::Unsat
    }

    /// As [`Self::unsat`], with z3's answer: `unknown` also when a budget is spent.
    fn check(&mut self, open: Option<ExprId>, claim: Option<(ExprId, Claim)>) -> SatResult {
        if self.checks >= MAX_CHECKS || self.steps >= MAX_STEPS || self.stop.stopped() {
            return SatResult::Unknown;
        }
        self.checks += 1;
        let abstracted: FxHashMap<ExprId, Vec<Cut>> = {
            let mut map: FxHashMap<ExprId, Vec<Cut>> = FxHashMap::default();
            for cut in &self.cuts {
                if Some(cut.term) != open {
                    map.entry(cut.term).or_default().push(*cut);
                }
            }
            map
        };
        let hypotheses: Vec<ExprId> = match open {
            Some(term) => {
                let allowed = nonlinear(self.pool, &[term], &abstracted);
                self.conjuncts
                    .iter()
                    .copied()
                    .filter(|&c| nonlinear(self.pool, &[c], &abstracted).is_subset(&allowed))
                    .collect()
            }
            None => self.conjuncts.to_vec(),
        };
        let mut roots = hypotheses.clone();
        roots.extend(open);
        if let Some((scale, _)) = claim {
            roots.push(scale);
        }
        let pool = self.pool;
        let order = encoding_order(pool, &roots, &abstracted);
        // Before Z3's context, whose creation alone cost about 10 ms a check: on a TickMath
        // query of 14 squarings, stage 2B, which asked Z3 then, spent 47 s a minute giving up
        // here.
        if over_caps(pool, &order, &abstracted) {
            return SatResult::Unknown;
        }
        let rlimit = self.rlimit;
        let bounds = &mut self.bounds;
        let steps = &mut self.steps;
        let stop = self.stop;
        leave_sigint();
        with_z3_config(&Config::new(), || {
            let mut encoder = Encoder {
                pool,
                bounds,
                abstracted: &abstracted,
                terms: FxHashMap::default(),
                side: Vec::new(),
            };
            encoder.encode(&order);
            let solver = solver();
            let mut params = Params::new();
            params.set_u32("rlimit", rlimit);
            params.set_u32("random_seed", 0);
            // Without its budget and seed a check would run unbounded and vary between
            // runs: it answers nothing instead.
            if solver.set_params(&params).is_err() {
                return SatResult::Unknown;
            }
            for side in &encoder.side {
                solver.assert(side);
            }
            for &hypothesis in &hypotheses {
                if let Some(b) = encoder.bool(hypothesis) {
                    solver.assert(&b);
                }
            }
            if let (Some(term), Some((scale, claim))) = (open, claim) {
                let (Some(t), Some(v)) = (encoder.int(term), encoder.int(scale)) else {
                    return SatResult::Unknown;
                };
                solver.assert(negated(&t, &v, claim));
            }
            let answer = checked(&solver, stop);
            *steps += search_steps(&solver);
            if answer == SatResult::Unknown {
                *steps += UNKNOWN_STEPS;
            }
            answer
        })
    }
}

/// `solver.check()`, interrupted if `stop` is stopped while it runs, and `Unknown` without one
/// if it already is.
pub(crate) fn checked(solver: &Solver, stop: &Stop) -> SatResult {
    if stop.stopped() {
        return SatResult::Unknown;
    }
    let context = ::z3::Context::thread_local();
    let handle = context.handle();
    let done = Mutex::new(false);
    let finished = || *done.lock().unwrap_or_else(PoisonError::into_inner);
    thread::scope(|scope| {
        scope.spawn(|| {
            let mut stopped = stop.stopped.lock().unwrap_or_else(PoisonError::into_inner);
            while !*stopped && !finished() {
                stopped = stop
                    .wake
                    .wait(stopped)
                    .unwrap_or_else(PoisonError::into_inner);
            }
            while !finished() {
                handle.interrupt();
                (stopped, _) = stop
                    .wake
                    .wait_timeout(stopped, INTERRUPT_AGAIN)
                    .unwrap_or_else(PoisonError::into_inner);
            }
        });
        let answer = solver.check();
        // Under `stopped`'s lock, so the watcher can't miss the wake between its test of
        // `done` and its wait.
        let guard = stop.stopped.lock().unwrap_or_else(PoisonError::into_inner);
        *done.lock().unwrap_or_else(PoisonError::into_inner) = true;
        drop(guard);
        stop.wake.notify_all();
        answer
    })
}

/// The search steps of `solver`'s last check (see [`counted_steps`]).
fn search_steps(solver: &Solver) -> u64 {
    counted_steps(
        solver
            .get_statistics()
            .entries()
            .filter_map(|entry| match entry.value {
                StatisticsValue::UInt(n) => Some((entry.key, u64::from(n))),
                StatisticsValue::Double(_) => None,
            }),
    )
}

/// The sum of the [`SEARCH_COUNTERS`] among a check's counters. Not every counter: Z3 5.3.2
/// added linear-arithmetic counters per pivot cell and per row (`arith-pivot-cells`,
/// `arith-pivot-row-updates`, `arith-bp-rows-analyzed`, ...), which made the same checks count
/// 3 to 200 times the steps and left Solady's `sqrt` unproved within [`MAX_STEPS`]. Nor the
/// `rlimit count`: it varies by a few hundred units between identical runs, on 74 of 326 checks
/// of a Newton proof whose counters all stayed the same, so a budget kept in it could flip a
/// proof that ends near the budget; and 5.3.2 charged it more for the same search.
fn counted_steps(counters: impl IntoIterator<Item = (String, u64)>) -> u64 {
    counters
        .into_iter()
        .filter(|(key, _)| SEARCH_COUNTERS.contains(&key.as_str()))
        .map(|(_, n)| n)
        .sum()
}

/// z3's own `QF_NIA` tactic, without its stages under `try_for`: those stop after 2 and 3
/// s of wall-clock time, so a check's answer, and every bound searched after it, would
/// change with machine load. The rest of that tactic only answers `sat`, which a check
/// counts the same as `unknown`.
fn solver() -> Solver {
    let mut som = Params::new();
    som.set_bool("som", true);
    #[expect(
        clippy::expect_used,
        reason = "`som` is one of `simplify`'s own parameters"
    )]
    let simplify_som = Tactic::new("simplify")
        .with(&som)
        .expect("simplify takes som");
    ["simplify", "propagate-values", "solve-eqs", "elim-uncnstr"]
        .into_iter()
        .map(Tactic::new)
        .chain([simplify_som, Tactic::new("smt")])
        .reduce(|first, then| first.and_then(&then))
        .map_or_default(|tactic| tactic.solver())
}

/// `term` breaking `claim` about it: `term < c * scale - slack` or `term > c * scale + slack`.
fn negated(term: &Int, scale: &Int, claim: Claim) -> Bool {
    match claim {
        Claim::Lower(c, slack) => {
            let den = pow2(c.log_den);
            (term * &den).lt(&(&(&big(&c.num) * scale) - &(&den * slack)))
        }
        Claim::Upper(c, slack) => {
            let den = pow2(c.log_den);
            (term * &den).gt(&(&(&big(&c.num) * scale) + &(&den * slack)))
        }
    }
}

fn big(value: &impl ToString) -> Int {
    #[expect(clippy::expect_used, reason = "a decimal numeral always parses")]
    Int::from_str(&value.to_string()).expect("a numeral")
}

fn pow2(bits: u32) -> Int {
    big(&(U512::from(1u8) << bits as usize))
}

/// Products of two unknowns and divisions by an unknown under `roots`, stopping at
/// abstracted terms.
fn nonlinear(
    pool: &ExprPool,
    roots: &[ExprId],
    abstracted: &FxHashMap<ExprId, Vec<Cut>>,
) -> FxHashSet<ExprId> {
    let mut seen = FxHashSet::default();
    let mut found = FxHashSet::default();
    let mut stack = roots.to_vec();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) || abstracted.contains_key(&id) {
            continue;
        }
        let node = pool.node(id);
        let unknown = |x: ExprId| pool.const_value(x).is_none();
        match *node {
            Node::Bin(BinOp::Mul, a, b) if unknown(a) && unknown(b) => {
                found.insert(id);
            }
            Node::Bin(BinOp::Div | BinOp::Mod | BinOp::SDiv | BinOp::SMod, _, b) if unknown(b) => {
                found.insert(id);
            }
            Node::AddMod(_, _, n) | Node::MulMod(_, _, n) if unknown(n) => {
                found.insert(id);
            }
            Node::MulHigh(a, b) if unknown(a) && unknown(b) => {
                found.insert(id);
            }
            Node::MulDiv(a, b, d) if (unknown(a) && unknown(b)) || unknown(d) => {
                found.insert(id);
            }
            Node::Bin(_, _, _)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::Bool(_)
            | Node::Const { value: _, width: _ }
            | Node::Var(_)
            | Node::Not(_)
            | Node::And(_, _)
            | Node::Or(_, _)
            | Node::Ite(_, _, _)
            | Node::Eq(_, _)
            | Node::Ult(_, _)
            | Node::Slt(_, _)
            | Node::BvNot(_)
            | Node::Clz(_)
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
            | Node::Apply { fun: _, args: _ } => {}
        }
        pool.for_each_child(id, |child| stack.push(child));
    }
    found
}

#[derive(Clone)]
enum Term {
    Int(Int),
    Bool(Bool),
    /// An array, which no integer encodes.
    Array,
}

/// Every node under `roots`, children first, stopping at abstracted terms, which get
/// fresh values within their bounds, and at the scales those bounds name.
fn encoding_order(
    pool: &ExprPool,
    roots: &[ExprId],
    abstracted: &FxHashMap<ExprId, Vec<Cut>>,
) -> Vec<ExprId> {
    let mut nodes = FxHashSet::default();
    let mut stack = roots.to_vec();
    while let Some(id) = stack.pop() {
        if !nodes.insert(id) {
            continue;
        }
        match abstracted.get(&id) {
            Some(cuts) => stack.extend(cuts.iter().map(|cut| cut.scale)),
            None => pool.for_each_child(id, |child| stack.push(child)),
        }
    }
    let mut order: Vec<ExprId> = nodes.into_iter().collect();
    // A scale with a smaller ID than the term it bounds comes first; a term encoded before its
    // scale goes without that bound, which only weakens the check.
    order.sort_unstable();
    order
}

/// Whether `conjuncts`, encoded whole, are past `MAX_PRODUCTS` or `MAX_DEGREE`, so a check
/// of them answers `unknown` before asking Z3.
pub fn beyond_caps(pool: &ExprPool, conjuncts: &[ExprId]) -> bool {
    let none = FxHashMap::default();
    over_caps(pool, &encoding_order(pool, conjuncts, &none), &none)
}

/// Whether encoding `order` would take more than [`MAX_PRODUCTS`] products of two unknowns
/// and divisions by one, or reach a polynomial degree above [`MAX_DEGREE`]. Products add
/// their operands' degrees, and a fresh value counts 1, though a quotient's side condition
/// multiplies it by the divisor.
fn over_caps(pool: &ExprPool, order: &[ExprId], abstracted: &FxHashMap<ExprId, Vec<Cut>>) -> bool {
    let unknown = |x: ExprId| pool.const_value(x).is_none();
    let mut degrees: FxHashMap<ExprId, u32> = FxHashMap::default();
    let (mut products, mut highest) = (0usize, 0u32);
    for &id in order {
        let of = |x: ExprId| degrees.get(&x).copied().unwrap_or(1);
        let degree = if abstracted.contains_key(&id) {
            1
        } else {
            match pool.node(id) {
                Node::Const { value: _, width: _ } | Node::Bool(_) => 0,
                Node::Var(_)
                | Node::Clz(_)
                | Node::AddMod(_, _, _)
                | Node::MulMod(_, _, _)
                | Node::MulHigh(_, _)
                | Node::MulDiv(_, _, _)
                | Node::Select { array: _, index: _ }
                | Node::Apply { fun: _, args: _ }
                | Node::Bin(BinOp::Exp, _, _) => 1,
                &Node::Bin(BinOp::Mul, a, b) if unknown(a) && unknown(b) => {
                    products += 1;
                    of(a).saturating_add(of(b))
                }
                &Node::Bin(op @ (BinOp::Div | BinOp::Mod | BinOp::SDiv | BinOp::SMod), _, b)
                    if unknown(b) =>
                {
                    if op == BinOp::Div {
                        products += 1;
                    }
                    highest = highest.max(of(b).saturating_add(1));
                    1
                }
                Node::Not(_)
                | Node::And(..)
                | Node::Or(..)
                | Node::Ite(..)
                | Node::Eq(..)
                | Node::Ult(..)
                | Node::Slt(..)
                | Node::BvNot(_)
                | Node::Bin(..)
                | Node::Concat(..)
                | Node::Extract { .. }
                | Node::ZeroExtend { .. }
                | Node::ConstArray { .. }
                | Node::Store { .. } => {
                    let mut degree = 0;
                    pool.for_each_child(id, |child| degree = degree.max(of(child)));
                    degree
                }
            }
        };
        degrees.insert(id, degree);
        highest = highest.max(degree);
    }
    products > MAX_PRODUCTS || highest > MAX_DEGREE
}

struct Encoder<'a> {
    pool: &'a ExprPool,
    bounds: &'a mut Bounds,
    abstracted: &'a FxHashMap<ExprId, Vec<Cut>>,
    terms: FxHashMap<ExprId, Term>,
    /// What the fresh values stand for, and every bitvector's range.
    side: Vec<Bool>,
}

impl Encoder<'_> {
    fn int(&self, id: ExprId) -> Option<Int> {
        match self.terms.get(&id)? {
            Term::Int(int) => Some(int.clone()),
            Term::Bool(_) | Term::Array => None,
        }
    }

    fn bool(&self, id: ExprId) -> Option<Bool> {
        match self.terms.get(&id)? {
            Term::Bool(b) => Some(b.clone()),
            Term::Int(_) | Term::Array => None,
        }
    }

    /// Encodes `order`, children first, as [`encoding_order`] gives it.
    fn encode(&mut self, order: &[ExprId]) {
        for &id in order {
            let term = if self.abstracted.contains_key(&id) {
                self.abstract_term(id)
            } else {
                self.translate(id)
            };
            self.terms.insert(id, term);
        }
    }

    fn abstract_term(&mut self, id: ExprId) -> Term {
        let value = self.fresh(id);
        let cuts = self.abstracted.get(&id).cloned().unwrap_or_default();
        for cut in cuts {
            let Some(scale) = self.int(cut.scale) else {
                continue;
            };
            if let Some(lower) = cut.lower {
                self.side
                    .push(negated(&value, &scale, Claim::Lower(lower, 0)).not());
            }
            if let Some(upper) = cut.upper {
                self.side
                    .push(negated(&value, &scale, Claim::Upper(upper, 1)).not());
            }
            for (slack, (lower, upper)) in SLACKS.into_iter().zip(cut.slacked) {
                if let Some(lower) = lower {
                    self.side
                        .push(negated(&value, &scale, Claim::Lower(lower, slack)).not());
                }
                if let Some(upper) = upper {
                    self.side
                        .push(negated(&value, &scale, Claim::Upper(upper, slack)).not());
                }
            }
        }
        Term::Int(value)
    }

    /// A fresh value of `id`'s sort, in range if a bitvector.
    fn fresh(&mut self, id: ExprId) -> Int {
        let value = Int::new_const(format!("f{}", id.index()));
        if let Sort::BitVec(width) = self.pool.sort(id) {
            self.side.push(value.ge(Int::from_u64(0)));
            self.side.push(value.lt(pow2(u32::from(width.bits()))));
        }
        value
    }

    fn fresh_term(&mut self, id: ExprId) -> Term {
        match self.pool.sort(id) {
            Sort::Bool => Term::Bool(Bool::new_const(format!("f{}", id.index()))),
            Sort::BitVec(_) => Term::Int(self.fresh(id)),
            Sort::Array { index: _, value: _ } => Term::Array,
        }
    }

    fn upper(&mut self, id: ExprId) -> U256 {
        let own = self.pool.upper_bound(id);
        self.bounds
            .upper(self.pool, id)
            .map_or(own, |bound| bound.min(own))
    }

    /// `x mod 2^bits` if `x` can reach `2^bits`, for a sum or product whose operands are
    /// below `2^bits`.
    fn wrap(sum: &Int, bits: u32, fits: bool) -> Int {
        if fits {
            sum.clone()
        } else {
            sum.modulo(pow2(bits))
        }
    }

    fn translate(&mut self, id: ExprId) -> Term {
        let pool = self.pool;
        let node = *pool.node(id);
        let width = match pool.sort(id) {
            Sort::BitVec(width) => u32::from(width.bits()),
            Sort::Bool | Sort::Array { index: _, value: _ } => 0,
        };
        let int = |me: &Self, x: ExprId| me.int(x);
        let boolean = |me: &Self, x: ExprId| me.bool(x);
        let encoded = match node {
            Node::Bool(b) => Some(Term::Bool(Bool::from_bool(b))),
            Node::Const { value, width: _ } => Some(Term::Int(big(&pool.constant(value)))),
            Node::Var(_) => match pool.sort(id) {
                Sort::Bool => Some(Term::Bool(Bool::new_const(format!("v{}", id.index())))),
                Sort::BitVec(_) => {
                    let value = Int::new_const(format!("v{}", id.index()));
                    self.side.push(value.ge(Int::from_u64(0)));
                    self.side.push(value.lt(pow2(width)));
                    Some(Term::Int(value))
                }
                Sort::Array { index: _, value: _ } => Some(Term::Array),
            },
            Node::Not(a) => boolean(self, a).map(|a| Term::Bool(a.not())),
            Node::And(a, b) => boolean(self, a)
                .zip(boolean(self, b))
                .map(|(a, b)| Term::Bool(Bool::and(&[a, b]))),
            Node::Or(a, b) => boolean(self, a)
                .zip(boolean(self, b))
                .map(|(a, b)| Term::Bool(Bool::or(&[a, b]))),
            Node::Ite(c, a, b) => match (
                boolean(self, c),
                self.terms.get(&a).cloned(),
                self.terms.get(&b).cloned(),
            ) {
                (Some(c), Some(Term::Int(a)), Some(Term::Int(b))) => Some(Term::Int(c.ite(&a, &b))),
                (Some(c), Some(Term::Bool(a)), Some(Term::Bool(b))) => {
                    Some(Term::Bool(c.ite(&a, &b)))
                }
                (Some(_) | None, Some(_) | None, Some(_) | None) => None,
            },
            Node::Eq(a, b) => match (self.terms.get(&a).cloned(), self.terms.get(&b).cloned()) {
                (Some(Term::Int(a)), Some(Term::Int(b))) => Some(Term::Bool(a.eq(&b))),
                (Some(Term::Bool(a)), Some(Term::Bool(b))) => Some(Term::Bool(a.eq(&b))),
                (Some(_) | None, Some(_) | None) => None,
            },
            Node::Ult(a, b) => int(self, a)
                .zip(int(self, b))
                .map(|(a, b)| Term::Bool(a.lt(&b))),
            Node::Slt(a, b) => {
                let bits = match pool.sort(a) {
                    Sort::BitVec(width) => u32::from(width.bits()),
                    Sort::Bool | Sort::Array { index: _, value: _ } => 0,
                };
                int(self, a).zip(int(self, b)).map(|(a, b)| {
                    let signed = |x: &Int| x.ge(pow2(bits - 1)).ite(&(x - &pow2(bits)), x);
                    Term::Bool(signed(&a).lt(signed(&b)))
                })
            }
            Node::BvNot(a) => int(self, a).map(|a| Term::Int(&(&pow2(width) - 1u64) - &a)),
            Node::Bin(op, a, b) => self.bin(id, op, a, b, width),
            Node::Concat(hi, lo) => {
                let low_bits = match pool.sort(lo) {
                    Sort::BitVec(width) => u32::from(width.bits()),
                    Sort::Bool | Sort::Array { index: _, value: _ } => 0,
                };
                int(self, hi)
                    .zip(int(self, lo))
                    .map(|(hi, lo)| Term::Int(&(&hi * &pow2(low_bits)) + &lo))
            }
            Node::Extract { hi, lo, arg } => int(self, arg).map(|arg| {
                let shifted = arg.div(pow2(u32::from(lo)));
                Term::Int(shifted.modulo(pow2(u32::from(hi) - u32::from(lo) + 1)))
            }),
            Node::ZeroExtend { by: _, arg } => int(self, arg).map(Term::Int),
            Node::Clz(_)
            | Node::AddMod(_, _, _)
            | Node::MulMod(_, _, _)
            | Node::MulHigh(_, _)
            | Node::MulDiv(_, _, _)
            | Node::ConstArray { index: _, value: _ }
            | Node::Select { array: _, index: _ }
            | Node::Store {
                array: _,
                index: _,
                value: _,
            }
            | Node::Apply { fun: _, args: _ } => None,
        };
        encoded.unwrap_or_else(|| self.fresh_term(id))
    }

    fn bin(
        &mut self,
        id: ExprId,
        op: BinOp,
        left: ExprId,
        right: ExprId,
        width: u32,
    ) -> Option<Term> {
        let pool = self.pool;
        let (lhs, rhs) = (self.int(left)?, self.int(right)?);
        let (known_left, known_right) = (pool.const_value(left), pool.const_value(right));
        let limit = U256::MAX >> (256 - width as usize);
        let result = match op {
            BinOp::Add => {
                let fits = self
                    .upper(left)
                    .checked_add(self.upper(right))
                    .is_some_and(|s| s <= limit);
                Self::wrap(&(&lhs + &rhs), width, fits)
            }
            BinOp::Sub => lhs
                .ge(&rhs)
                .ite(&(&lhs - &rhs), &(&(&lhs - &rhs) + &pow2(width))),
            BinOp::Mul => {
                let fits = self
                    .upper(left)
                    .checked_mul(self.upper(right))
                    .is_some_and(|p| p <= limit);
                Self::wrap(&(&lhs * &rhs), width, fits)
            }
            BinOp::Div => match known_right {
                Some(amount) if amount.is_zero() => Int::from_u64(0),
                Some(amount) => lhs.div(big(&amount)),
                None => {
                    let quotient = self.fresh(id);
                    let zero = Int::from_u64(0);
                    let defined = Bool::and(&[
                        (&quotient * &rhs).le(&lhs),
                        lhs.lt(&(&(&quotient * &rhs) + &rhs)),
                    ]);
                    self.side
                        .push(rhs.eq(&zero).ite(&quotient.eq(&zero), &defined));
                    self.side.push(quotient.le(&lhs));
                    quotient
                }
            },
            BinOp::Mod => match known_right {
                Some(amount) if amount.is_zero() => Int::from_u64(0),
                Some(amount) => lhs.modulo(big(&amount)),
                // Bounds only, which Newton steps on `i * i + n % i` need: without the
                // term, the conjunct defining the input was dropped and no cut held.
                None => {
                    let remainder = self.fresh(id);
                    let zero = Int::from_u64(0);
                    self.side
                        .push(rhs.eq(&zero).ite(&remainder.eq(&zero), &remainder.lt(&rhs)));
                    self.side.push(remainder.le(&lhs));
                    remainder
                }
            },
            BinOp::Shl | BinOp::Shr => {
                let shift = |value: &Int, amount: U256| -> Int {
                    match usize::try_from(amount)
                        .ok()
                        .filter(|&amount| amount < width as usize)
                    {
                        None => Int::from_u64(0),
                        Some(amount) => {
                            let amount = u32::try_from(amount).unwrap_or(0);
                            if op == BinOp::Shr {
                                value.div(pow2(amount))
                            } else {
                                (value * &pow2(amount)).modulo(pow2(width))
                            }
                        }
                    }
                };
                if let Some(amount) = known_left {
                    shift(&rhs, amount)
                } else {
                    let amounts = pool.values(left, SHIFT_VALUES)?;
                    let (&last, rest) = amounts.split_last()?;
                    rest.iter().rev().fold(shift(&rhs, last), |other, &amount| {
                        lhs.eq(big(&amount)).ite(&shift(&rhs, amount), &other)
                    })
                }
            }
            BinOp::And => match (known_left, known_right) {
                (Some(mask), None) | (None, Some(mask))
                    if mask & mask.wrapping_add(U256::from(1u8)) == U256::ZERO =>
                {
                    let other = if known_left.is_some() { &rhs } else { &lhs };
                    other.modulo(big(&mask.wrapping_add(U256::from(1u8))))
                }
                (Some(_) | None, Some(_) | None) => {
                    if disjoint(pool, left, right) {
                        Int::from_u64(0)
                    } else {
                        let bits = self.fresh(id);
                        self.side.push(bits.le(&lhs));
                        self.side.push(bits.le(&rhs));
                        bits
                    }
                }
            },
            BinOp::Or | BinOp::Xor => {
                if disjoint(pool, left, right) {
                    &lhs + &rhs
                } else if op == BinOp::Or {
                    let bits = self.fresh(id);
                    self.side.push(bits.ge(&lhs));
                    self.side.push(bits.ge(&rhs));
                    self.side.push(bits.le(&(&lhs + &rhs)));
                    bits
                } else {
                    return None;
                }
            }
            BinOp::SDiv
            | BinOp::SMod
            | BinOp::Exp
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend => return None,
        };
        Some(Term::Int(result))
    }
}

/// Whether `a` and `b` never share a set bit, from the values each can take.
pub(crate) fn disjoint(pool: &ExprPool, a: ExprId, b: ExprId) -> bool {
    let bits = |x: ExprId| {
        pool.values(x, SHIFT_VALUES)
            .map(|values| values.into_iter().fold(U256::ZERO, |acc, v| acc | v))
    };
    matches!((bits(a), bits(b)), (Some(p), Some(q)) if p & q == U256::ZERO)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The counters Z3 5.3.2 added per pivot cell and per row, and the `rlimit count`, add
    /// nothing; the search counters add what they say.
    #[test]
    fn only_the_search_counters_count_as_steps() {
        let counters = [
            ("decisions", 10),
            ("propagations", 5),
            ("nlsat stages", 2),
            ("arith-pivot-cells", 1_778_500),
            ("arith-pivot-row-updates", 174_607),
            ("rlimit count", 2_000_000),
            ("num allocs", 99),
        ]
        .map(|(key, n)| (key.to_owned(), n));
        assert_eq!(counted_steps(counters), 17);
    }

    /// A real check counts some search, so the list names counters Z3 still reports.
    #[test]
    fn a_check_counts_its_search() {
        let solver = solver();
        let x = Int::new_const("x");
        solver.assert(x.gt(Int::from_i64(1)));
        solver.assert(x.lt(Int::from_i64(1)));
        assert_eq!(solver.check(), SatResult::Unsat);
        assert!(search_steps(&solver) > 0);
    }

    #[test]
    fn a_check_already_stopped_never_starts() {
        let stop = Stop::default();
        stop.stop();
        let solver = Solver::new();
        assert_eq!(checked(&solver, &stop), SatResult::Unknown);
        assert_eq!(checked(&solver, &Stop::default()), SatResult::Sat);
    }
}
