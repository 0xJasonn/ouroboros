//! Replays recorded stage-2B queries (the `.smt2` files a shadow run writes) through the in-house
//! solver, so a change can be tried on the corpus in seconds instead of a full run:
//!
//! `OUROBOROS_REPLAY=<file or dir> cargo nextest run -p ouroboros-branch --test replay --run-ignored only --no-capture`
//!
//! As in the shadow run (`corpus.rs`), a query enumeration decides within `BRANCH_WORK` is
//! answered by it, with no solver work. With `OUROBOROS_REPLAY_ENUMERATE` set, every query whose
//! inputs are few enough bits is enumerated without that limit instead, to time that. With
//! `OUROBOROS_REPLAY_CUTS` set, each query goes to `enumerate::refuted_by_cuts` alone. With
//! `OUROBOROS_REPLAY_NIA` set, each query goes to each of `nia`'s racers alone, timed. With
//! `OUROBOROS_REPLAY_CHEAP` set, each query goes to the branch checker with stage 2B off.
//! `OUROBOROS_REPLAY_LEMMAS=<n>` replaces the in-house solver's limit on lemma rounds.
//!
//! The files are read back from the printer's output, so divisions arrive guarded and narrow
//! products as extracts: the lifted query is equivalent but not always the same, and the shadow
//! run stays the measure. Keccak is the real function again, as in the run, from the name the
//! printer leaves in a comment on its declaration.

#![allow(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::path::{Path, PathBuf};

use alloy_primitives::U256;
use ouroboros_arith::{Limits, Work};
use ouroboros_branch::enumerate::{self, BRANCH_WORK, Enumerated};
use ouroboros_branch::lift::{Lifted, check};
use ouroboros_branch::{cuts, exact_limits, nia};
use ouroboros_expr::{BinOp, ExprId, ExprPool, FunId, Sort, Width};
use rustc_hash::FxHashMap;

#[derive(Clone, PartialEq)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn parse(text: &str) -> Vec<Sexp> {
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    let mut atom = String::new();
    let mut comment = false;
    for c in text.chars() {
        if comment {
            comment = c != '\n';
            continue;
        }
        if c == '(' || c == ')' || c == ';' || c.is_whitespace() {
            if !atom.is_empty() {
                stack
                    .last_mut()
                    .unwrap()
                    .push(Sexp::Atom(std::mem::take(&mut atom)));
            }
            match c {
                '(' => stack.push(Vec::new()),
                ')' => {
                    let list = stack.pop().unwrap();
                    stack.last_mut().unwrap().push(Sexp::List(list));
                }
                ';' => comment = true,
                _ => {}
            }
        } else {
            atom.push(c);
        }
    }
    stack.pop().unwrap()
}

struct Reader {
    pool: ExprPool,
    names: FxHashMap<String, ExprId>,
    /// Uninterpreted functions the printer declared.
    funs: FxHashMap<String, FunId>,
    /// The printer's Keccak functions, by name, with the input's length in bytes: built
    /// again with [`ExprPool::keccak`], so they are the real function, as in the run.
    keccaks: FxHashMap<String, usize>,
    /// Each SMT-LIB division read: its zero-divisor test and the EVM operation inside.
    divisions: FxHashMap<ExprId, (ExprId, ExprId)>,
}

fn atom(s: &Sexp) -> Option<&str> {
    match s {
        Sexp::Atom(a) => Some(a),
        Sexp::List(_) => None,
    }
}

fn list(s: &Sexp) -> Option<&[Sexp]> {
    match s {
        Sexp::List(items) => Some(items),
        Sexp::Atom(_) => None,
    }
}

/// `(f args…)`: `f` and the arguments.
fn call(items: &[Sexp]) -> Option<(&str, &[Sexp])> {
    let (head, rest) = items.split_first()?;
    Some((atom(head)?, rest))
}

/// `((_ extract h 0) x)`: `x` and `h + 1`.
fn low(s: &Sexp) -> Option<(&Sexp, u16)> {
    let [Sexp::List(head), x] = list(s)? else {
        return None;
    };
    let [_, op, hi, lo] = head.as_slice() else {
        return None;
    };
    (atom(op) == Some("extract") && number::<u16>(lo) == Some(0))
        .then_some((x, number::<u16>(hi)?.checked_add(1)?))
}

/// `((_ zero_extend k) x)`: `x` and `256 − k`.
fn extended(s: &Sexp) -> Option<(&Sexp, u16)> {
    let [Sexp::List(head), x] = list(s)? else {
        return None;
    };
    let [_, op, by] = head.as_slice() else {
        return None;
    };
    (atom(op) == Some("zero_extend")).then_some((x, Width::WORD.bits().checked_sub(number(by)?)?))
}

/// `(_ bvN bits)`.
fn constant(value: U256, bits: u16) -> Sexp {
    Sexp::List(vec![
        Sexp::Atom("_".to_owned()),
        Sexp::Atom(format!("bv{value}")),
        Sexp::Atom(bits.to_string()),
    ])
}

fn number<T: std::str::FromStr>(s: &Sexp) -> Option<T> {
    atom(s)?.parse().ok()
}

fn sort(s: &Sexp) -> Option<Sort> {
    match s {
        Sexp::Atom(a) if a == "Bool" => Some(Sort::Bool),
        Sexp::List(items) => match items.as_slice() {
            [u, bv, n] if atom(u) == Some("_") && atom(bv) == Some("BitVec") => {
                Some(Sort::BitVec(Width::new(number(n)?)?))
            }
            [array, index, value] if atom(array) == Some("Array") => {
                let width = |s: &Sexp| match sort(s)? {
                    Sort::BitVec(w) => Some(w),
                    Sort::Bool | Sort::Array { index: _, value: _ } => None,
                };
                Some(Sort::Array {
                    index: width(index)?,
                    value: width(value)?,
                })
            }
            _ => None,
        },
        Sexp::Atom(_) => None,
    }
}

impl Reader {
    fn width(&self, id: ExprId) -> Option<Width> {
        match self.pool.sort(id) {
            Sort::BitVec(w) => Some(w),
            Sort::Bool | Sort::Array { index: _, value: _ } => None,
        }
    }

    fn fold(
        &mut self,
        args: &[ExprId],
        f: impl Fn(&mut ExprPool, ExprId, ExprId) -> Option<ExprId>,
    ) -> Option<ExprId> {
        let (&first, rest) = args.split_first()?;
        rest.iter()
            .try_fold(first, |acc, &x| f(&mut self.pool, acc, x))
    }

    /// The printer's operations wider than a word, which the pool can't hold: `addmod`/`mulmod` as
    /// `extract(255, 0, bvurem(op(zext a, zext b), zext n))`, `mul_div` as
    /// `extract(255, 0, bvudiv(bvmul(zext a, zext b), zext d))` and `mul_high` as
    /// `extract(511, 256, bvmul(zext a, zext b))`.
    fn modular(&mut self, indexed: &[Sexp], arg: &Sexp) -> Option<ExprId> {
        let [_, op, hi, lo] = indexed else {
            return None;
        };
        if atom(op) != Some("extract") {
            return None;
        }
        let Sexp::List(outer) = arg else { return None };
        let mut narrow = |s: &Sexp| match s {
            Sexp::List(items) => match items.as_slice() {
                [Sexp::List(ext), x] if ext.get(1).and_then(atom) == Some("zero_extend") => {
                    self.term(x)
                }
                _ => None,
            },
            Sexp::Atom(_) => None,
        };
        match (number::<u16>(hi)?, number::<u16>(lo)?, outer.as_slice()) {
            (511, 256, [mul, a, b]) if atom(mul) == Some("bvmul") => {
                let (a, b) = (narrow(a)?, narrow(b)?);
                self.pool.mul_high(a, b).ok()
            }
            (255, 0, [rem, Sexp::List(wide), n]) => {
                let [op, a, b] = wide.as_slice() else {
                    return None;
                };
                let (a, b, n) = (narrow(a)?, narrow(b)?, narrow(n)?);
                match (atom(rem)?, atom(op)?) {
                    ("bvurem", "bvadd") => self.pool.addmod(a, b, n).ok(),
                    ("bvurem", "bvmul") => self.pool.mulmod(a, b, n).ok(),
                    ("bvudiv", "bvmul") => self.pool.mul_div(a, b, n).ok(),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `op` on words, for operations the pool keeps to words: narrower operands are widened and
    /// the result cut back, which is exact for unsigned division and logical shifts.
    fn on_words(&mut self, op: BinOp, a: ExprId, b: ExprId) -> Option<ExprId> {
        let w = self.width(a)?;
        if w == Width::WORD {
            return self.pool.bin(op, a, b).ok();
        }
        if matches!(op, BinOp::SDiv | BinOp::SMod | BinOp::Sar) {
            return None;
        }
        let by = Width::WORD.bits() - w.bits();
        let (a, b) = (
            self.pool.zero_extend(by, a).ok()?,
            self.pool.zero_extend(by, b).ok()?,
        );
        let wide = self.pool.bin(op, a, b).ok()?;
        self.pool.extract(w.bits() - 1, 0, wide).ok()
    }

    /// `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem` with SMT-LIB's value for a zero divisor around the
    /// EVM operation, whose value there is 0.
    fn division(&mut self, op: BinOp, a: ExprId, b: ExprId) -> Option<ExprId> {
        let w = self.width(b)?;
        let zero = self.pool.bv_const(U256::ZERO, w).ok()?;
        let by_zero = self.pool.eq(b, zero).ok()?;
        let smt = match op {
            BinOp::Div => self.pool.bv_const(w.mask(), w).ok()?,
            BinOp::SDiv => {
                let negative = self.pool.slt(a, zero).ok()?;
                let one = self.pool.bv_const(U256::from(1u8), w).ok()?;
                let ones = self.pool.bv_const(w.mask(), w).ok()?;
                self.pool.ite(negative, one, ones).ok()?
            }
            BinOp::Mod | BinOp::SMod => a,
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::And
            | BinOp::Or
            | BinOp::Xor
            | BinOp::Exp
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Sar
            | BinOp::Byte
            | BinOp::SignExtend => return None,
        };
        let evm = self.on_words(op, a, b)?;
        let guarded = self.pool.ite(by_zero, smt, evm).ok()?;
        self.divisions.insert(guarded, (by_zero, evm));
        Some(guarded)
    }

    /// The printer's narrow forms of a word `MUL`, `DIV` or `MOD` whose result or dividend has
    /// fewer bits than the word, read back as that word operation, the query the engine asked:
    /// `zero_extend(bvmul(low a, low b))`, and
    /// `ite(b < 2^n, zero_extend(ite(low b = 0, 0, low a op low b)), large)`.
    fn narrowed(&mut self, items: &[Sexp]) -> Option<ExprId> {
        // Multiplication.
        if let [Sexp::List(head), arg] = items {
            let [_, op, by] = head.as_slice() else {
                return None;
            };
            if atom(op) != Some("zero_extend") {
                return None;
            }
            let bits = Width::WORD.bits().checked_sub(number(by)?)?;
            let (name, args) = call(list(arg)?)?;
            let [left, right] = args else { return None };
            let ((left, left_bits), (right, right_bits)) = (low(left)?, low(right)?);
            if name != "bvmul" || left_bits != bits || right_bits != bits {
                return None;
            }
            let (left, right) = (self.term(left)?, self.term(right)?);
            return self.pool.bin(BinOp::Mul, left, right).ok();
        }
        let (name, args) = call(items)?;
        let [test, then, large] = args else {
            return None;
        };
        if let Some(word) = self.byte_or_sign(name, test, then, large) {
            return Some(word);
        }
        // Division and remainder.
        let (test_name, test_args) = call(list(test)?)?;
        let [divisor, limit] = test_args else {
            return None;
        };
        let (inner, bits) = extended(then)?;
        let (guard_name, guard_args) = call(list(inner)?)?;
        let [is_zero, _, division] = guard_args else {
            return None;
        };
        let (op_name, op_args) = call(list(division)?)?;
        let [low_dividend, low_divisor] = op_args else {
            return None;
        };
        let ((dividend, dividend_bits), (narrow_divisor, divisor_bits)) =
            (low(low_dividend)?, low(low_divisor)?);
        let (eq_name, eq_args) = call(list(is_zero)?)?;
        let op = match op_name {
            "bvudiv" if *large == constant(U256::ZERO, Width::WORD.bits()) => BinOp::Div,
            "bvurem" if large == dividend => BinOp::Mod,
            _ => return None,
        };
        let limit_value = U256::from(1u8).checked_shl(usize::from(bits))?;
        if name != "ite"
            || test_name != "bvult"
            || *limit != constant(limit_value, Width::WORD.bits())
            || guard_name != "ite"
            || eq_name != "="
            || eq_args.first() != Some(low_divisor)
            || narrow_divisor != divisor
            || dividend_bits != bits
            || divisor_bits != bits
        {
            return None;
        }
        let (dividend, divisor) = (self.term(dividend)?, self.term(divisor)?);
        self.pool.bin(op, dividend, divisor).ok()
    }

    /// The printer's `BYTE(i, x)`,
    /// `ite(i < 32, bvand(bvlshr(x, (31 − i)·8), 255), 0)`, and `SIGNEXTEND(i, x)`,
    /// `ite(i < 31, ite(bit of x = 1, bvor(x, bvnot(low)), bvand(x, low)), x)`.
    fn byte_or_sign(
        &mut self,
        name: &str,
        test: &Sexp,
        then: &Sexp,
        otherwise: &Sexp,
    ) -> Option<ExprId> {
        let (test_name, test_args) = call(list(test)?)?;
        let [index, limit] = test_args else {
            return None;
        };
        if name != "ite" || test_name != "bvult" {
            return None;
        }
        let word = Width::WORD.bits();
        let (then_name, then_args) = call(list(then)?)?;
        if *limit == constant(U256::from(32u8), word) && *otherwise == constant(U256::ZERO, word) {
            let [shifted, mask] = then_args else {
                return None;
            };
            let (shift_name, shift_args) = call(list(shifted)?)?;
            let [x, _] = shift_args else { return None };
            if then_name != "bvand"
                || *mask != constant(U256::from(255u8), word)
                || shift_name != "bvlshr"
            {
                return None;
            }
            let (index, x) = (self.term(index)?, self.term(x)?);
            return self.pool.bin(BinOp::Byte, index, x).ok();
        }
        if *limit == constant(U256::from(31u8), word) {
            let [_, set, clear] = then_args else {
                return None;
            };
            let (set_name, set_args) = call(list(set)?)?;
            let (clear_name, clear_args) = call(list(clear)?)?;
            if then_name != "ite"
                || set_name != "bvor"
                || clear_name != "bvand"
                || set_args.first() != Some(otherwise)
                || clear_args.first() != Some(otherwise)
            {
                return None;
            }
            let (index, x) = (self.term(index)?, self.term(otherwise)?);
            return self.pool.bin(BinOp::SignExtend, index, x).ok();
        }
        None
    }

    /// `ite(d = 0, 0, x op d)` with SMT-LIB's division is how the shadow corpus prints the EVM
    /// operation itself, whose value at a zero divisor is 0: read back as that operation, so the
    /// lifter sees the query the engine asked, not one with a case split per division.
    fn ite(&mut self, test: ExprId, then: ExprId, otherwise: ExprId) -> Option<ExprId> {
        if let Some(&(by_zero, evm)) = self.divisions.get(&otherwise) {
            let zero = self.pool.bv_const(U256::ZERO, self.width(evm)?).ok()?;
            if by_zero == test && then == zero {
                return Some(evm);
            }
        }
        self.pool.ite(test, then, otherwise).ok()
    }

    fn term(&mut self, s: &Sexp) -> Option<ExprId> {
        let items = match s {
            Sexp::Atom(a) => {
                return match a.as_str() {
                    "true" => Some(self.pool.bool_const(true)),
                    "false" => Some(self.pool.bool_const(false)),
                    literal if literal.starts_with("#b") || literal.starts_with("#x") => {
                        let (radix, bits) = if literal.starts_with("#b") {
                            (2, 1)
                        } else {
                            (16, 4)
                        };
                        let digits = literal.get(2..)?;
                        let value = U256::from_str_radix(digits, radix).ok()?;
                        let w = Width::new(u16::try_from(digits.len() * bits).ok()?)?;
                        self.pool.bv_const(value, w).ok()
                    }
                    name => self.names.get(name).copied(),
                };
            }
            Sexp::List(items) => items,
        };
        if let Some(word) = self.narrowed(items) {
            return Some(word);
        }
        let (head, rest) = items.split_first()?;
        if let Sexp::List(indexed) = head {
            if let Some(modular) = self.modular(indexed, rest.first()?) {
                return Some(modular);
            }
            let arg = self.term(rest.first()?)?;
            return match indexed.as_slice() {
                [_, op, hi, lo] if atom(op) == Some("extract") => {
                    self.pool.extract(number(hi)?, number(lo)?, arg).ok()
                }
                [_, op, by] if atom(op) == Some("zero_extend") => {
                    self.pool.zero_extend(number(by)?, arg).ok()
                }
                _ => None,
            };
        }
        let head = atom(head)?;
        if head == "_" {
            let value: U256 = atom(rest.first()?)?.strip_prefix("bv")?.parse().ok()?;
            let w = Width::new(number(rest.get(1)?)?)?;
            return self.pool.bv_const(value, w).ok();
        }
        let args = rest
            .iter()
            .map(|a| self.term(a))
            .collect::<Option<Vec<_>>>()?;
        if let Some(&length) = self.keccaks.get(head) {
            let mut bytes = Vec::with_capacity(length);
            for &word in &args {
                let Sort::BitVec(width) = self.pool.sort(word) else {
                    return None;
                };
                for byte in (0..width.bits() / 8).rev() {
                    bytes.push(self.pool.extract(byte * 8 + 7, byte * 8, word).ok()?);
                }
            }
            return (bytes.len() == length)
                .then(|| self.pool.keccak(&bytes).ok())
                .flatten();
        }
        if let Some(&fun) = self.funs.get(head) {
            return self.pool.apply(fun, &args).ok();
        }
        let arg = |i: usize| args.get(i).copied();
        let bin =
            |op: BinOp| move |pool: &mut ExprPool, a: ExprId, b: ExprId| pool.bin(op, a, b).ok();
        match head {
            "not" => self.pool.not(arg(0)?).ok(),
            "select" => self.pool.select(arg(0)?, arg(1)?).ok(),
            "and" => self.fold(&args, |p, a, b| p.and(a, b).ok()),
            "or" => self.fold(&args, |p, a, b| p.or(a, b).ok()),
            "=" => self.pool.eq(arg(0)?, arg(1)?).ok(),
            "=>" => {
                let unless = self.pool.not(arg(0)?).ok()?;
                self.pool.or(unless, arg(1)?).ok()
            }
            "ite" => self.ite(arg(0)?, arg(1)?, arg(2)?),
            "bvadd" => self.fold(&args, bin(BinOp::Add)),
            "bvsub" => self.fold(&args, bin(BinOp::Sub)),
            "bvmul" => self.fold(&args, bin(BinOp::Mul)),
            "bvand" => self.fold(&args, bin(BinOp::And)),
            "bvor" => self.fold(&args, bin(BinOp::Or)),
            "bvxor" => self.fold(&args, bin(BinOp::Xor)),
            "bvshl" => self.on_words(BinOp::Shl, arg(1)?, arg(0)?),
            "bvlshr" => self.on_words(BinOp::Shr, arg(1)?, arg(0)?),
            "bvashr" => self.on_words(BinOp::Sar, arg(1)?, arg(0)?),
            "bvudiv" => self.division(BinOp::Div, arg(0)?, arg(1)?),
            "bvurem" => self.division(BinOp::Mod, arg(0)?, arg(1)?),
            "bvsdiv" => self.division(BinOp::SDiv, arg(0)?, arg(1)?),
            "bvsrem" => self.division(BinOp::SMod, arg(0)?, arg(1)?),
            "bvumulo" => {
                let high = self.pool.mul_high(arg(0)?, arg(1)?).ok()?;
                let zero = self.pool.word(U256::ZERO);
                let fits = self.pool.eq(high, zero).ok()?;
                self.pool.not(fits).ok()
            }
            "evm_exp" => self.pool.bin(BinOp::Exp, arg(0)?, arg(1)?).ok(),
            "bvnot" => self.pool.bv_not(arg(0)?).ok(),
            "concat" => self.pool.concat(arg(0)?, arg(1)?).ok(),
            "bvult" => self.pool.ult(arg(0)?, arg(1)?).ok(),
            "bvugt" => self.pool.ult(arg(1)?, arg(0)?).ok(),
            "bvslt" => self.pool.slt(arg(0)?, arg(1)?).ok(),
            "bvsgt" => self.pool.slt(arg(1)?, arg(0)?).ok(),
            "bvule" => {
                let gt = self.pool.ult(arg(1)?, arg(0)?).ok()?;
                self.pool.not(gt).ok()
            }
            "bvuge" => {
                let lt = self.pool.ult(arg(0)?, arg(1)?).ok()?;
                self.pool.not(lt).ok()
            }
            "bvsle" => {
                let gt = self.pool.slt(arg(1)?, arg(0)?).ok()?;
                self.pool.not(gt).ok()
            }
            "bvsge" => {
                let lt = self.pool.slt(arg(0)?, arg(1)?).ok()?;
                self.pool.not(lt).ok()
            }
            _ => None,
        }
    }
}

/// The query's conjuncts, or the name of the first command using something the reader doesn't
/// take (a stored or constant array).
fn load(text: &str) -> Result<(ExprPool, Vec<ExprId>), String> {
    let mut reader = Reader {
        pool: ExprPool::new(),
        names: FxHashMap::default(),
        funs: FxHashMap::default(),
        keccaks: text
            .lines()
            .filter_map(|line| {
                let rest = line.strip_prefix("(declare-fun ")?;
                let (name, _) = rest.split_once(' ')?;
                let length = line.rsplit_once("; \"keccak256#")?.1.strip_suffix('"')?;
                Some((name.to_owned(), length.parse().ok()?))
            })
            .collect(),
        divisions: FxHashMap::default(),
    };
    // The printer asserts its own lemmas for SMT solvers first and the query last.
    let mut query = None;
    for command in parse(text) {
        let Sexp::List(items) = command else { continue };
        let name = items.get(1).and_then(atom).unwrap_or("").to_owned();
        let arguments = match items.get(2) {
            Some(Sexp::List(arguments)) => arguments.as_slice(),
            Some(Sexp::Atom(_)) | None => &[],
        };
        let read = match items.first().and_then(atom) {
            Some("declare-fun") if name == "evm_exp" || reader.keccaks.contains_key(&name) => {
                Some(())
            }
            Some("declare-fun") if !arguments.is_empty() => arguments
                .iter()
                .map(sort)
                .collect::<Option<Vec<_>>>()
                .zip(items.get(3).and_then(sort))
                .and_then(|(domain, range)| reader.pool.declare_fun(&name, domain, range).ok())
                .map(|fun| {
                    reader.funs.insert(name.clone(), fun);
                }),
            Some("declare-fun") => items
                .get(3)
                .and_then(sort)
                .filter(|_| matches!(items.get(2), Some(Sexp::List(args)) if args.is_empty()))
                .and_then(|s| reader.pool.var(&name, s).ok())
                .map(|var| {
                    reader.names.insert(name.clone(), var);
                }),
            Some("define-fun") => items
                .get(4)
                .and_then(|body| reader.term(body))
                .map(|value| {
                    reader.names.insert(name.clone(), value);
                }),
            Some("assert") => items.get(1).map(|body| {
                query = Some(body.clone());
            }),
            _ => Some(()),
        };
        if read.is_none() {
            return Err(name);
        }
    }
    let query = query
        .and_then(|body| reader.term(&body))
        .ok_or_else(|| "assert".to_owned())?;
    Ok((reader.pool, vec![query]))
}

fn header(text: &str, field: &str) -> String {
    let prefix = format!("; {field}: ");
    text.lines()
        .find_map(|l| l.strip_prefix(&prefix))
        .unwrap_or("-")
        .to_owned()
}

fn files(path: &Path) -> Vec<PathBuf> {
    if path.is_dir() {
        let mut all: Vec<PathBuf> = std::fs::read_dir(path)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.extension().is_some_and(|e| e == "smt2"))
            .collect();
        all.sort();
        all
    } else {
        vec![path.to_owned()]
    }
}

#[test]
#[ignore = "reads OUROBOROS_REPLAY"]
fn replay() {
    let Ok(target) = std::env::var("OUROBOROS_REPLAY") else {
        return;
    };
    for file in files(Path::new(&target)) {
        let text = std::fs::read_to_string(&file).unwrap();
        let name = file.file_name().unwrap().to_string_lossy();
        let recorded = format!(
            "z3 {} arith {}",
            header(&text, "z3-int"),
            header(&text, "arith")
        );
        match load(&text) {
            Err(at) => println!("{name} {recorded} replay unreadable at {at}"),
            Ok((pool, conjuncts)) if std::env::var_os("OUROBOROS_REPLAY_ENUMERATE").is_some() => {
                let started = std::time::Instant::now();
                let answer = match enumerate::decide(&pool, &conjuncts) {
                    Some(Enumerated::Sat(_)) => "sat",
                    Some(Enumerated::Unsat) => "unsat",
                    None => "inapplicable",
                };
                println!(
                    "{name} {recorded} enumerate {answer} {:.2} ms",
                    started.elapsed().as_secs_f64() * 1e3
                );
            }
            Ok((pool, conjuncts)) if std::env::var_os("OUROBOROS_REPLAY_NIA").is_some() => {
                // Each racer alone, stopped after 120 s: one that runs past that ignores both its
                // budget and the stop.
                for racer in nia::RACERS {
                    let stop = cuts::Stop::default();
                    let started = std::time::Instant::now();
                    let answer = std::thread::scope(|scope| {
                        scope.spawn(|| {
                            if !stop.stopped_within(std::time::Duration::from_secs(120)) {
                                stop.stop();
                            }
                        });
                        let answer = nia::race(&pool, &conjuncts, racer, &stop);
                        stop.stop();
                        answer
                    });
                    let answer = match answer {
                        Some(nia::Answer::Sat(..)) => "sat",
                        Some(nia::Answer::Unsat(_)) => "unsat",
                        Some(nia::Answer::Unknown) | None => "none",
                    };
                    println!(
                        "{name} nia {racer:?} {answer} {:.2} ms",
                        started.elapsed().as_secs_f64() * 1e3
                    );
                }
            }
            Ok((pool, conjuncts)) if std::env::var_os("OUROBOROS_REPLAY_CHEAP").is_some() => {
                let started = std::time::Instant::now();
                let Some((&cond, path)) = conjuncts.split_last() else {
                    continue;
                };
                let budget = ouroboros_branch::Budget {
                    exact: false,
                    sweeps: true,
                    ..ouroboros_branch::Budget::default()
                };
                let answer = match ouroboros_branch::check(
                    &pool,
                    path,
                    &ouroboros_expr::Model::new(),
                    cond,
                    budget,
                ) {
                    ouroboros_branch::Feasibility::Feasible(model) => format!("sat {model:?}"),
                    ouroboros_branch::Feasibility::Infeasible => "unsat".to_owned(),
                    ouroboros_branch::Feasibility::Inconclusive => "undecided".to_owned(),
                };
                println!(
                    "{name} {recorded} cheap {answer} {:.2} ms",
                    started.elapsed().as_secs_f64() * 1e3
                );
            }
            Ok((pool, conjuncts)) if std::env::var_os("OUROBOROS_REPLAY_CUTS").is_some() => {
                let started = std::time::Instant::now();
                let mut bounds = ouroboros_branch::Bounds::new(&pool, &conjuncts);
                let refuted =
                    enumerate::refuted_by_cuts(&pool, &conjuncts, BRANCH_WORK, &mut bounds);
                let answer = if refuted { "unsat" } else { "undecided" };
                println!(
                    "{name} {recorded} cuts {answer} {:.2} ms",
                    started.elapsed().as_secs_f64() * 1e3
                );
            }
            Ok((pool, conjuncts)) => {
                let started = std::time::Instant::now();
                let limits = exact_limits(&pool, &conjuncts);
                let lemmas = std::env::var("OUROBOROS_REPLAY_LEMMAS")
                    .ok()
                    .and_then(|n| n.parse().ok())
                    .unwrap_or(limits.lemmas);
                let (answer, work) = match enumerate::decide_within(&pool, &conjuncts, BRANCH_WORK)
                {
                    Some(Enumerated::Sat(_)) => ("sat", Work::default()),
                    Some(Enumerated::Unsat) => ("unsat", Work::default()),
                    None => {
                        let (answer, work) = check(&pool, &conjuncts, Limits { lemmas, ..limits });
                        let answer = match answer {
                            Lifted::Sat(_) => "sat",
                            Lifted::Unsat => "unsat",
                            Lifted::Unknown => "unknown",
                            Lifted::Spurious => "spurious",
                        };
                        (answer, work)
                    }
                };
                println!(
                    "{name} {recorded} replay {answer} {:.2} ms {work:?}",
                    started.elapsed().as_secs_f64() * 1e3
                );
            }
        }
    }
}

/// Final queries of mulDiv checks from mathlib-bench, with the racers that prove each only with
/// `ints.rs`'s lemmas: Solady's `fullMulDiv` and one of Uniswap's `mulDivRoundingUp` queries
/// need products that share a factor related, another of the latter needs the quotient's no-wrap
/// bound.
#[test]
fn the_race_proves_mul_div_queries() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/race");
    for (file, racers) in [
        ("sl_fullMulDiv.smt2", &[nia::Racer::Default][..]),
        (
            "uni_mulDivRoundingUp-shared-factor.smt2",
            &[nia::Racer::Smt, nia::Racer::Default],
        ),
        ("uni_mulDivRoundingUp-no-wrap.smt2", &[nia::Racer::Nlsat]),
    ] {
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        let (pool, conjuncts) = load(&text).unwrap();
        for &racer in racers {
            let answer = nia::race(&pool, &conjuncts, racer, &cuts::Stop::default());
            assert!(
                matches!(answer, Some(nia::Answer::Unsat(_))),
                "{file} {racer:?}: {answer:?}"
            );
        }
    }
}
