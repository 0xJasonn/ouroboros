use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};

use alloy_primitives::U256;
use ouroboros_expr::{BinOp, ExprId, ExprPool, FunId, Node, Sort, VarId, Width};

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PrintError {
    #[error("an assertion must be Bool, found {0}")]
    NotBool(Sort),
    #[error("a query needs at least one conjunct")]
    NoConjuncts,
}

/// A `QF_AUFBV` query for one assertion, ready for any SMT-LIB solver.
#[derive(Debug, Clone)]
pub struct Script {
    text: String,
    wide: Option<String>,
    abstracted: Option<String>,
    assertion: ExprId,
    requests: Vec<ExprId>,
    uses_exp: bool,
    const_arrays: bool,
    class: QueryClass,
}

/// The kinds of operation in a query that decide which solver is fastest on it. Integer
/// blasting (cvc5) proves sums with overflow checks fast, and is slow on products and
/// bitwise operations of two unknowns, where Bitwuzla is fast. An operation with a
/// constant operand doesn't count, except a constant divided by an unknown: nearly every
/// query masks addresses and shifts selectors by constants.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueryClass {
    /// Multiplication of two unknowns, or division, remainder or modulo by an unknown.
    pub nonlinear: bool,
    /// AND, OR, XOR, a shift or BYTE of two unknowns.
    pub bitwise: bool,
    pub arrays: bool,
    /// Uninterpreted functions, such as Keccak and abstracted `EXP`.
    pub functions: bool,
}

impl Script {
    /// The query, ending in `(check-sat)`. Saved alongside an `UNKNOWN` verdict.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// The query with every product and quotient at full width, for Yices, if that
    /// differs from [`Self::text`], where those whose bounds fit in fewer bits are
    /// narrowed: Bitwuzla and cvc5 are faster on that, Yices slower. An overflow check is a
    /// product here and a `bvumulo` there, which Yices doesn't have.
    pub fn wide_text(&self) -> Option<&str> {
        self.wide.as_deref()
    }

    /// The query with every `MUL`, `DIV`, `SDIV`, `MOD` and `SMOD` of two unknowns an
    /// uninterpreted function, if it has any: an `unsat` holds for the real query, and a
    /// model is one of the real query only if the real assertion holds under it. On 92 of
    /// Morpho's nonlinear reachability queries, the race took 211.9 s on the real text, and
    /// 44.5 s on this one first, falling back to the real text when it didn't decide.
    pub fn abstracted_text(&self) -> Option<&str> {
        self.abstracted.as_deref()
    }

    pub fn assertion(&self) -> ExprId {
        self.assertion
    }

    /// Whether the query abstracts `EXP` as an uninterpreted function, so a Sat model
    /// may not satisfy it under real `EXP` semantics.
    pub fn uses_exp(&self) -> bool {
        self.uses_exp
    }

    /// Whether the query has a constant array, `((as const ..) v)`, which Yices 2.7
    /// can't parse.
    pub fn const_arrays(&self) -> bool {
        self.const_arrays
    }

    pub fn class(&self) -> QueryClass {
        self.class
    }

    /// The terms whose values make a model: every variable, and every uninterpreted
    /// function application with its arguments. Ascending, so the order is fixed.
    pub fn requests(&self) -> &[ExprId] {
        &self.requests
    }

    /// The `(get-value ..)` command for [`Self::requests`], or `None` if there are none.
    pub fn get_value(&self, pool: &ExprPool) -> Option<String> {
        if self.requests.is_empty() {
            return None;
        }
        let terms: Vec<String> = self.requests.iter().map(|&id| term(pool, id)).collect();
        Some(format!("(get-value ({}))\n", terms.join(" ")))
    }
}

/// Symbolic exponents have no bounded exact encoding, so `EXP` is an uninterpreted
/// function: an Unsat answer still holds, and a spurious Sat's model fails the query under
/// our evaluator ([`crate::Verdict::SatAbstracted`]).
const EXP: &str = "evm_exp";

/// The prefix of the uninterpreted functions [`Script::abstracted_text`] puts in place of
/// a nonlinear operation, followed by the operation and its width.
const ABSTRACT: &str = "ouro";

pub fn print(pool: &ExprPool, assertion: ExprId) -> Result<Script, PrintError> {
    print_bounded(pool, assertion, &mut |_| None)
}

/// As [`print()`], narrowing products and quotients by `bound` too, an upper bound on a
/// term's unsigned value or `None`, where it is tighter than the term's own. Every model of
/// `assertion` must keep within `bound`, as bounds from constraints it conjoins do: the
/// narrowed terms then agree with the full-width ones wherever it holds.
pub fn print_bounded(
    pool: &ExprPool,
    assertion: ExprId,
    bound: &mut dyn FnMut(ExprId) -> Option<U256>,
) -> Result<Script, PrintError> {
    print_roots(pool, assertion, &[assertion], 0, bound)
}

/// A query asserting all of `conjuncts`, for callers that can't build their conjunction in
/// the pool. The script's `assertion` is the first conjunct.
pub fn print_conjuncts(pool: &ExprPool, conjuncts: &[ExprId]) -> Result<Script, PrintError> {
    let &first = conjuncts.first().ok_or(PrintError::NoConjuncts)?;
    print_roots(pool, first, conjuncts, 0, &mut |_| None)
}

/// A query asserting `named`, the `i`th as `c<i>`, and `background`, unnamed, that asks
/// for an unsat core: the named conjuncts an Unsat answer needed. The script's
/// `assertion` is the first named conjunct.
pub fn print_named(
    pool: &ExprPool,
    named: &[ExprId],
    background: &[ExprId],
) -> Result<Script, PrintError> {
    let &first = named.first().ok_or(PrintError::NoConjuncts)?;
    let roots: Vec<ExprId> = named.iter().chain(background).copied().collect();
    print_roots(pool, first, &roots, named.len(), &mut |_| None)
}

/// The query for `roots`, the first `named` of them asserted apart under names for an unsat
/// core; with none named, their conjunction in one assertion.
fn print_roots(
    pool: &ExprPool,
    assertion: ExprId,
    roots: &[ExprId],
    named: usize,
    bound: &mut dyn FnMut(ExprId) -> Option<U256>,
) -> Result<Script, PrintError> {
    for &root in roots {
        let sort = pool.sort(root);
        if sort != Sort::Bool {
            return Err(PrintError::NotBool(sort));
        }
    }
    let ids = pool.reachable_all(roots);
    let mut decls = String::new();
    let mut defs = String::new();
    let mut funs = BTreeSet::new();
    let mut requests = BTreeSet::new();
    let mut uses_exp = false;
    let mut narrowed = false;
    let mut abstracted = BTreeSet::new();
    let mut const_arrays = false;
    let mut class = QueryClass::default();
    for &id in &ids {
        classify(pool, id, &mut class);
        const_arrays |= matches!(pool.node(id), Node::ConstArray { index: _, value: _ });
        if let Node::Var(var) = pool.node(id) {
            declare_var(pool, *var, &mut decls);
            requests.insert(id);
        }
        if let Node::Apply { fun, args } = pool.node(id) {
            funs.insert(*fun);
            requests.insert(id);
            requests.extend(pool.args(*args).iter().copied());
        }
        let defined = define(
            pool,
            id,
            Encoding::Narrow,
            bound,
            &mut defs,
            &mut abstracted,
        );
        uses_exp |= defined.exp;
        narrowed |= defined.narrowed;
    }
    let lemmas = share_lemmas(pool, &ids, bound)
        + &part_lemmas(pool, &ids)
        + &signed_division_lemmas(pool, &ids);
    let wide = narrowed.then(|| {
        let mut wide = String::new();
        for &id in &ids {
            define(
                pool,
                id,
                Encoding::Wide,
                &mut |_| None,
                &mut wide,
                &mut abstracted,
            );
        }
        wide
    });
    let abstract_defs = class.nonlinear.then(|| {
        let mut defs = String::new();
        for &id in &ids {
            define(
                pool,
                id,
                Encoding::Abstract,
                bound,
                &mut defs,
                &mut abstracted,
            );
        }
        defs
    });
    for fun in funs {
        declare_fun(pool, fun, &mut decls);
    }
    if uses_exp {
        emit(
            &mut decls,
            format_args!("(declare-fun {EXP} ((_ BitVec 256) (_ BitVec 256)) (_ BitVec 256))\n"),
        );
    }
    // Yices takes options only before the logic is set.
    let (options, asserted, after) = if named == 0 {
        let asserted = match roots {
            [root] => term(pool, *root),
            roots => {
                let terms: Vec<String> = roots.iter().map(|&id| term(pool, id)).collect();
                format!("(and true {})", terms.join(" "))
            }
        };
        (
            "(set-option :produce-models true)\n",
            format!("(assert {asserted})\n"),
            "",
        )
    } else {
        let mut asserted = String::new();
        for (index, &root) in roots.iter().enumerate() {
            let term = term(pool, root);
            if index < named {
                emit(
                    &mut asserted,
                    format_args!("(assert (! {term} :named c{index}))\n"),
                );
            } else {
                emit(&mut asserted, format_args!("(assert {term})\n"));
            }
        }
        (
            "(set-option :produce-unsat-cores true)\n",
            asserted,
            "(get-unsat-core)\n",
        )
    };
    let script = |functions: &str, defs: &str| {
        format!(
            "{options}(set-logic QF_AUFBV)\n{decls}{functions}{defs}{lemmas}{asserted}(check-sat)\n{after}"
        )
    };
    let mut functions = String::new();
    for &(op, bits) in &abstracted {
        emit(
            &mut functions,
            format_args!(
                "(declare-fun {ABSTRACT}_{op}_{bits} ((_ BitVec {bits}) (_ BitVec {bits})) (_ BitVec {bits}))\n"
            ),
        );
    }
    Ok(Script {
        text: script("", &defs),
        wide: wide.map(|wide| script("", &wide)),
        abstracted: abstract_defs
            .filter(|_| !abstracted.is_empty())
            .map(|defs| script(&functions, &defs)),
        assertion,
        requests: requests.into_iter().collect(),
        uses_exp,
        const_arrays,
        class,
    })
}

/// The declarations and definitions `roots` need, then `; label: term` for each, to read
/// what a state holds. Nothing is asserted, so it isn't a query.
pub fn print_terms(pool: &ExprPool, roots: &[(String, ExprId)]) -> String {
    let ids: Vec<ExprId> = roots.iter().map(|&(_, id)| id).collect();
    let mut decls = String::new();
    let mut defs = String::new();
    let mut funs = BTreeSet::new();
    let mut uses_exp = false;
    for id in pool.reachable_all(&ids) {
        if let Node::Var(var) = pool.node(id) {
            declare_var(pool, *var, &mut decls);
        }
        if let Node::Apply { fun, args: _ } = pool.node(id) {
            funs.insert(*fun);
        }
        uses_exp |= define(
            pool,
            id,
            Encoding::Narrow,
            &mut |_| None,
            &mut defs,
            &mut BTreeSet::new(),
        )
        .exp;
    }
    for fun in funs {
        declare_fun(pool, fun, &mut decls);
    }
    if uses_exp {
        emit(
            &mut decls,
            format_args!("(declare-fun {EXP} ((_ BitVec 256) (_ BitVec 256)) (_ BitVec 256))\n"),
        );
    }
    let mut out = decls + &defs;
    for (label, id) in roots {
        emit(&mut out, format_args!("; {label}: {}\n", term(pool, *id)));
    }
    out
}

/// Adds what `id`'s own operation contributes to `class`.
fn classify(pool: &ExprPool, id: ExprId, class: &mut QueryClass) {
    let unknown = |child: &ExprId| !matches!(pool.node(*child), Node::Const { value: _, width: _ });
    match pool.node(id) {
        Node::Bin(op, a, b) => {
            let both = unknown(a) && unknown(b);
            match op {
                BinOp::Mul => class.nonlinear |= both,
                // By an unknown, a constant's quotient is as nonlinear as another's:
                // `q = 2^128 / x` bounds `q * x`.
                BinOp::Div | BinOp::SDiv | BinOp::Mod | BinOp::SMod => {
                    class.nonlinear |= unknown(b);
                }
                BinOp::Exp => class.functions |= both,
                BinOp::And
                | BinOp::Or
                | BinOp::Xor
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Sar
                | BinOp::Byte => class.bitwise |= both,
                BinOp::Add | BinOp::Sub | BinOp::SignExtend => {}
            }
        }
        Node::AddMod(a, b, n) | Node::MulMod(a, b, n) => {
            let product =
                matches!(pool.node(id), Node::MulMod(_, _, _)) && unknown(a) && unknown(b);
            class.nonlinear |= product || unknown(n);
        }
        Node::MulHigh(a, b) => class.nonlinear |= unknown(a) && unknown(b),
        Node::MulDiv(a, b, d) => class.nonlinear |= (unknown(a) && unknown(b)) || unknown(d),
        Node::ConstArray { index: _, value: _ }
        | Node::Select { array: _, index: _ }
        | Node::Store {
            array: _,
            index: _,
            value: _,
        } => class.arrays = true,
        Node::Apply { fun: _, args: _ } => class.functions = true,
        Node::Bool(_)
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
        | Node::ZeroExtend { by: _, arg: _ } => {}
    }
}

fn emit(out: &mut String, args: fmt::Arguments<'_>) {
    #[expect(clippy::expect_used, reason = "writing to a String cannot fail")]
    out.write_fmt(args).expect("String accepts any text");
}

fn sort_name(sort: Sort) -> String {
    match sort {
        Sort::Bool => "Bool".to_owned(),
        Sort::BitVec(width) => format!("(_ BitVec {width})"),
        Sort::Array { index, value } => format!("(Array (_ BitVec {index}) (_ BitVec {value}))"),
    }
}

fn declare_var(pool: &ExprPool, var: VarId, out: &mut String) {
    // Debug formatting escapes newlines, so a name can't end the comment early.
    emit(
        out,
        format_args!(
            "(declare-fun v{} () {}) ; {:?}\n",
            var.index(),
            sort_name(pool.var_sort(var)),
            pool.var_name(var)
        ),
    );
}

fn declare_fun(pool: &ExprPool, fun: FunId, out: &mut String) {
    let decl = pool.fun(fun);
    let domain: Vec<String> = decl.domain.iter().map(|&sort| sort_name(sort)).collect();
    emit(
        out,
        format_args!(
            "(declare-fun f{} ({}) {}) ; {:?}\n",
            fun.index(),
            domain.join(" "),
            sort_name(decl.range),
            decl.name
        ),
    );
}

/// How `id` appears inside other terms: leaves inline, everything else by name.
pub(crate) fn term(pool: &ExprPool, id: ExprId) -> String {
    match pool.node(id) {
        Node::Bool(b) => b.to_string(),
        Node::Const { value, width } => format!("(_ bv{} {width})", pool.constant(*value)),
        Node::Var(var) => format!("v{}", var.index()),
        Node::Not(_)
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
        | Node::ZeroExtend { by: _, arg: _ }
        | Node::ConstArray { index: _, value: _ }
        | Node::Select { array: _, index: _ }
        | Node::Store {
            array: _,
            index: _,
            value: _,
        }
        | Node::Apply { fun: _, args: _ } => format!("e{}", id.index()),
    }
}

fn width(pool: &ExprPool, id: ExprId) -> Width {
    match pool.sort(id) {
        Sort::BitVec(width) => width,
        Sort::Bool | Sort::Array { index: _, value: _ } => {
            unreachable!("constructors check sorts, so a bitvector operand is a bitvector")
        }
    }
}

/// How a product, or a quotient or remainder, whose bound fits in fewer bits than its
/// width is printed. On 89 factorization queries, each solver alone, narrowing took
/// Bitwuzla from 19.9 s to 5.7 s and cvc5 from 114 s to 7.1 s, but Yices from 0.8 s to
/// 3.1 s, so each solver gets the encoding it is faster on. An overflow check,
/// `MulHigh(x, y) == 0`, is a predicate under [`Self::Narrow`] alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Encoding {
    /// At the bits the bound needs, zero-extended back to the width.
    Narrow,
    /// At the full width.
    Wide,
    /// As [`Self::Narrow`], with the operation itself, where both operands are unknown,
    /// an uninterpreted function at the width it is printed at.
    Abstract,
}

/// What a [`define`] wrote.
#[derive(Debug, Clone, Copy, Default)]
struct Defined {
    /// It uses [`EXP`].
    exp: bool,
    /// It was printed narrow, or with an overflow predicate, so the [`Encoding::Wide`] text
    /// differs.
    narrowed: bool,
}

/// Writes the `define-fun` for `id` (and any helpers it needs) unless it is a leaf. Under
/// [`Encoding::Abstract`], adds each operation and width it makes uninterpreted to
/// `abstracted`.
fn define(
    pool: &ExprPool,
    id: ExprId,
    encoding: Encoding,
    bound: &mut dyn FnMut(ExprId) -> Option<U256>,
    out: &mut String,
    abstracted: &mut BTreeSet<(&'static str, u16)>,
) -> Defined {
    let t = |child: ExprId| term(pool, child);
    let name = format!("e{}", id.index());
    let mut narrowed = false;
    let body = match pool.node(id) {
        Node::Bool(_) | Node::Const { value: _, width: _ } | Node::Var(_) => {
            return Defined::default();
        }
        Node::Not(a) => format!("(not {})", t(*a)),
        Node::And(a, b) => format!("(and {} {})", t(*a), t(*b)),
        Node::Or(a, b) => format!("(or {} {})", t(*a), t(*b)),
        Node::Ite(c, a, b) => format!("(ite {} {} {})", t(*c), t(*a), t(*b)),
        Node::Eq(a, b) => match unwrapped_product(pool, *a, *b) {
            // SMT-LIB 2.7's overflow predicate: a multiplier one bit wider than the word,
            // not the 512-bit product. Yices has none, and it gets the Wide text and the
            // Abstract one too, so both keep the product.
            Some((left, right)) if encoding == Encoding::Narrow => {
                narrowed = true;
                format!("(not (bvumulo {} {}))", t(left), t(right))
            }
            Some(_) | None => format!("(= {} {})", t(*a), t(*b)),
        },
        Node::Ult(a, b) => format!("(bvult {} {})", t(*a), t(*b)),
        Node::Slt(a, b) => format!("(bvslt {} {})", t(*a), t(*b)),
        Node::BvNot(a) => format!("(bvnot {})", t(*a)),
        Node::Clz(a) => clz(&name, &t(*a), out),
        Node::Bin(op, a_id, b_id) => {
            let (a, b) = (t(*a_id), t(*b_id));
            let width = width(pool, id);
            let unknown = |x: ExprId| !matches!(pool.node(x), Node::Const { value: _, width: _ });
            let free = encoding == Encoding::Abstract && unknown(*a_id) && unknown(*b_id);
            // The SMT-LIB operation `op` at `bits`, or the function standing for it.
            let mut op_at = |op: &'static str, bits: u16| {
                if free {
                    abstracted.insert((op, bits));
                    format!("{ABSTRACT}_{op}_{bits}")
                } else {
                    op.to_owned()
                }
            };
            let zero = format!("(_ bv0 {width})");
            // SMT-LIB division by zero is not the EVM's: bvudiv gives all ones,
            // bvurem gives the dividend.
            let guarded = |op: &str| format!("(ite (= {b} {zero}) {zero} ({op} {a} {b}))");
            let mut upper = |x: ExprId| {
                let own = pool.upper_bound(x);
                bound(x).map_or(own, |bound| bound.min(own))
            };
            // Bits a product, or a dividend, can need, if fewer than the width.
            let mut narrow = |bound: U256| {
                let bits = u16::try_from(bound.bit_len()).unwrap_or(u16::MAX).max(1);
                let fewer = (bits < width.bits()).then_some(bits);
                narrowed |= fewer.is_some();
                fewer.filter(|_| encoding != Encoding::Wide)
            };
            match op {
                BinOp::Add => format!("(bvadd {a} {b})"),
                BinOp::Sub => format!("(bvsub {a} {b})"),
                BinOp::Mul => match narrow(upper(id)) {
                    Some(bits) => narrow_mul(&op_at("bvmul", bits), &a, &b, bits, width),
                    None => format!("({} {a} {b})", op_at("bvmul", width.bits())),
                },
                BinOp::And => format!("(bvand {a} {b})"),
                BinOp::Or => format!("(bvor {a} {b})"),
                BinOp::Xor => format!("(bvxor {a} {b})"),
                BinOp::Div => match narrow(upper(*a_id)) {
                    Some(bits) => {
                        narrow_division(&op_at("bvudiv", bits), &zero, &a, &b, bits, width)
                    }
                    None => guarded(&op_at("bvudiv", width.bits())),
                },
                BinOp::SDiv => guarded(&op_at("bvsdiv", width.bits())),
                BinOp::Mod => match narrow(upper(*a_id)) {
                    Some(bits) => narrow_division(&op_at("bvurem", bits), &a, &a, &b, bits, width),
                    None => guarded(&op_at("bvurem", width.bits())),
                },
                // SMOD takes the dividend's sign, which is bvsrem, not bvsmod.
                BinOp::SMod => guarded(&op_at("bvsrem", width.bits())),
                BinOp::Exp => {
                    emit(
                        out,
                        format_args!("(define-fun {name} () (_ BitVec 256) ({EXP} {a} {b}))\n"),
                    );
                    return Defined {
                        exp: true,
                        narrowed: false,
                    };
                }
                // EVM shifts take the shift amount first.
                BinOp::Shl => format!("(bvshl {b} {a})"),
                BinOp::Shr => format!("(bvlshr {b} {a})"),
                BinOp::Sar => format!("(bvashr {b} {a})"),
                BinOp::Byte => format!(
                    "(ite (bvult {a} (_ bv32 256)) (bvand (bvlshr {b} (bvmul (bvsub (_ bv31 256) {a}) (_ bv8 256))) (_ bv255 256)) (_ bv0 256))"
                ),
                BinOp::SignExtend => signextend(&name, &a, &b, out),
            }
        }
        Node::AddMod(a, b, n) => modular("bvadd", 1, &t(*a), &t(*b), &t(*n)),
        Node::MulMod(a, b, n) => modular("bvmul", 256, &t(*a), &t(*b), &t(*n)),
        Node::MulHigh(a, b) => format!(
            "((_ extract 511 256) (bvmul ((_ zero_extend 256) {}) ((_ zero_extend 256) {})))",
            t(*a),
            t(*b)
        ),
        Node::MulDiv(a, b, d) => modular_div(&t(*a), &t(*b), &t(*d)),
        Node::Concat(hi, lo) => format!("(concat {} {})", t(*hi), t(*lo)),
        Node::Extract { hi, lo, arg } => format!("((_ extract {hi} {lo}) {})", t(*arg)),
        Node::ZeroExtend { by, arg } => format!("((_ zero_extend {by}) {})", t(*arg)),
        Node::ConstArray { index: _, value } => {
            format!("((as const {}) {})", sort_name(pool.sort(id)), t(*value))
        }
        Node::Select { array, index } => format!("(select {} {})", t(*array), t(*index)),
        Node::Store {
            array,
            index,
            value,
        } => format!("(store {} {} {})", t(*array), t(*index), t(*value)),
        Node::Apply { fun, args } => {
            if args.is_empty() {
                format!("f{}", fun.index())
            } else {
                let args: Vec<String> = pool.args(*args).iter().map(|&arg| t(arg)).collect();
                format!("(f{} {})", fun.index(), args.join(" "))
            }
        }
    };
    emit(
        out,
        format_args!(
            "(define-fun {name} () {} {body})\n",
            sort_name(pool.sort(id))
        ),
    );
    Defined {
        exp: false,
        narrowed,
    }
}

/// The factors of `MulHigh(x, y) == 0`, either way round: the check that `x * y` doesn't wrap.
fn unwrapped_product(pool: &ExprPool, a: ExprId, b: ExprId) -> Option<(ExprId, ExprId)> {
    let zero = |id: ExprId| pool.const_value(id).is_some_and(|value| value.is_zero());
    let (high, other) = if zero(a) { (b, a) } else { (a, b) };
    let Node::MulHigh(x, y) = pool.node(high) else {
        return None;
    };
    zero(other).then_some((*x, *y))
}

/// For each `a * b / k` whose operands' bounds rule out a wrap, hevm's mulDiv lemmas: `a <= k`
/// bounds the quotient by `b`, and `b <= k` by `a`. A proof that a share of an amount
/// doesn't exceed it (`amount * weight / 1e6 <= amount` for a capped weight) otherwise goes
/// through the division circuit, where no solver finds it: two Drips queries went from no
/// answer in 300 s to Unsat in 1-4 s. A bound on the product alone isn't enough, since a
/// wrapped product can be small.
fn share_lemmas(
    pool: &ExprPool,
    ids: &[ExprId],
    bound: &mut dyn FnMut(ExprId) -> Option<U256>,
) -> String {
    let mut upper = |x: ExprId| {
        let own = pool.upper_bound(x);
        bound(x).map_or(own, |bound| bound.min(own))
    };
    let mut out = String::new();
    for &id in ids {
        let &Node::Bin(BinOp::Div, product, k) = pool.node(id) else {
            continue;
        };
        let &Node::Bin(BinOp::Mul, a, b) = pool.node(product) else {
            continue;
        };
        let fits = upper(a)
            .checked_mul(upper(b))
            .is_some_and(|max| max.bit_len() <= usize::from(width(pool, product).bits()));
        if !fits {
            continue;
        }
        for (x, y) in [(a, b), (b, a)] {
            emit(
                &mut out,
                format_args!(
                    "(assert (=> (bvule {} {}) (bvule {} {})))\n",
                    term(pool, x),
                    term(pool, k),
                    term(pool, id),
                    term(pool, y)
                ),
            );
        }
    }
    out
}

/// For each product `x / t * y` of a quotient and another word, that `y <= t` bounds it by
/// `x`: `(x / t) * y <= (x / t) * t <= x`, so the product can't wrap either, and `t = 0`
/// makes the quotient 0. A pro-rata gain (`1e18 * seized / total` per unit times a deposit)
/// then can't exceed what was seized; through the division circuit no solver showed it
/// within 60 s on a Liquity stability pool query, and with this lemma and the ratio law
/// Bitwuzla did in 4.6 s.
fn part_lemmas(pool: &ExprPool, ids: &[ExprId]) -> String {
    let mut out = String::new();
    for &id in ids {
        let &Node::Bin(BinOp::Mul, a, b) = pool.node(id) else {
            continue;
        };
        for (quotient, part) in [(a, b), (b, a)] {
            let &Node::Bin(BinOp::Div, dividend, divisor) = pool.node(quotient) else {
                continue;
            };
            if width(pool, part) != width(pool, divisor) || width(pool, id) != width(pool, dividend)
            {
                continue;
            }
            emit(
                &mut out,
                format_args!(
                    "(assert (=> (bvule {} {}) (bvule {} {})))\n",
                    term(pool, part),
                    term(pool, divisor),
                    term(pool, id),
                    term(pool, dividend)
                ),
            );
        }
    }
    out
}

/// For `SDIV` and `SMOD` of the same operands, the identity linking them, `q * b + r == a`
/// wherever `b` isn't zero (EVM's `SDIV(MIN, -1)` is `MIN` with remainder 0, so it holds
/// there too); and for each `SMOD`, that the remainder is zero or has the sign of `a`. A
/// query that needs either otherwise goes through two 256-bit division circuits, where no
/// solver answered Manticore's `sdiv*b + smod == a` within 60 s.
fn signed_division_lemmas(pool: &ExprPool, ids: &[ExprId]) -> String {
    let mut quotients = BTreeMap::new();
    let mut remainders = Vec::new();
    for &id in ids {
        if let Node::Bin(BinOp::SDiv, a, b) = *pool.node(id) {
            quotients.insert((a, b), id);
        }
        if let Node::Bin(BinOp::SMod, a, b) = *pool.node(id) {
            remainders.push((id, a, b));
        }
    }
    let mut out = String::new();
    for (r, a, b) in remainders {
        let bits = width(pool, a).bits();
        emit(
            &mut out,
            format_args!(
                "(assert (or (= {r} (_ bv0 {bits})) (= (bvslt {r} (_ bv0 {bits})) (bvslt {a} (_ bv0 {bits})))))\n",
                r = term(pool, r),
                a = term(pool, a),
            ),
        );
        if let Some(&q) = quotients.get(&(a, b)) {
            emit(
                &mut out,
                format_args!(
                    "(assert (=> (not (= {b} (_ bv0 {bits}))) (= (bvadd (bvmul {q} {b}) {r}) {a})))\n",
                    q = term(pool, q),
                    b = term(pool, b),
                    r = term(pool, r),
                    a = term(pool, a),
                ),
            );
        }
    }
    out
}

/// `ADDMOD`/`MULMOD` without wrapping: widen by `extra` bits, reduce, narrow back.
/// Modulo zero gives 0.
fn modular(op: &str, extra: u16, a: &str, b: &str, n: &str) -> String {
    let wide = |x: &str| format!("((_ zero_extend {extra}) {x})");
    format!(
        "(ite (= {n} (_ bv0 256)) (_ bv0 256) ((_ extract 255 0) (bvurem ({op} {} {}) {})))",
        wide(a),
        wide(b),
        wide(n)
    )
}

/// [`Node::MulDiv`]: the 512-bit product divided by `d`, its low word; 0 for `d = 0`.
fn modular_div(a: &str, b: &str, d: &str) -> String {
    let wide = |x: &str| format!("((_ zero_extend 256) {x})");
    format!(
        "(ite (= {d} (_ bv0 256)) (_ bv0 256) ((_ extract 255 0) (bvudiv (bvmul {} {}) {})))",
        wide(a),
        wide(b),
        wide(d)
    )
}

/// `a * b` for a product known to fit in `bits`: the low `bits` of a product are the
/// product of the operands' low `bits`, so a `bits`-wide multiplier gives it exactly.
/// Bitwuzla turns a multiplication into a circuit of width squared size, and doesn't
/// see on its own that the high bits of masked operands are zero.
fn narrow_mul(op: &str, a: &str, b: &str, bits: u16, width: Width) -> String {
    let low = |x: &str| format!("((_ extract {} 0) {x})", bits - 1);
    format!(
        "((_ zero_extend {}) ({op} {} {}))",
        width.bits() - bits,
        low(a),
        low(b)
    )
}

/// EVM `DIV` (`op` `bvudiv`) or `MOD` (`bvurem`) of a dividend `a` known to fit in
/// `bits`: a divisor that fits too divides at that width; a larger one exceeds `a`, so
/// the quotient is 0 and the remainder `a`, which `large` gives. Division by zero gives 0.
fn narrow_division(op: &str, large: &str, a: &str, b: &str, bits: u16, width: Width) -> String {
    let low = |x: &str| format!("((_ extract {} 0) {x})", bits - 1);
    let zero = format!("(_ bv0 {bits})");
    let limit = U256::from(1u8) << bits;
    format!(
        "(ite (bvult {b} (_ bv{limit} {width})) ((_ zero_extend {}) (ite (= {} {zero}) {zero} ({op} {} {}))) {large})",
        width.bits() - bits,
        low(b),
        low(a),
        low(b)
    )
}

/// `CLZ` by binary search: at each step, if the top `k` bits are zero, count them and
/// shift them out.
fn clz(name: &str, a: &str, out: &mut String) -> String {
    let mut x = a.to_owned();
    let mut counts = Vec::new();
    for (step, k) in [128u16, 64, 32, 16, 8, 4, 2, 1].into_iter().enumerate() {
        let zero = format!("{name}_z{step}");
        emit(
            out,
            format_args!(
                "(define-fun {zero} () Bool (= ((_ extract 255 {}) {x}) (_ bv0 {k})))\n",
                256 - k
            ),
        );
        let shifted = format!("{name}_x{step}");
        emit(
            out,
            format_args!(
                "(define-fun {shifted} () (_ BitVec 256) (ite {zero} (bvshl {x} (_ bv{k} 256)) {x}))\n"
            ),
        );
        counts.push(format!("(ite {zero} (_ bv{k} 256) (_ bv0 256))"));
        x = shifted;
    }
    format!(
        "(ite (= {a} (_ bv0 256)) (_ bv256 256) (bvadd {}))",
        counts.join(" ")
    )
}

/// `SIGNEXTEND(b, x)`: the sign bit is bit `8b + 7`; `x` is unchanged for `b >= 31`.
fn signextend(name: &str, b: &str, x: &str, out: &mut String) -> String {
    let sign_bit = format!("{name}_bit");
    let low = format!("{name}_low");
    emit(
        out,
        format_args!(
            "(define-fun {sign_bit} () (_ BitVec 256) (bvadd (bvmul {b} (_ bv8 256)) (_ bv7 256)))\n"
        ),
    );
    emit(
        out,
        format_args!(
            "(define-fun {low} () (_ BitVec 256) (bvlshr (bvnot (_ bv0 256)) (bvsub (_ bv255 256) {sign_bit})))\n"
        ),
    );
    format!(
        "(ite (bvult {b} (_ bv31 256)) (ite (= ((_ extract 0 0) (bvlshr {x} {sign_bit})) #b1) (bvor {x} (bvnot {low})) (bvand {x} {low})) {x})"
    )
}
