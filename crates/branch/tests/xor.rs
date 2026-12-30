//! Word-level XOR elimination: every not-applicable path, ground truth by enumerating every
//! assignment at widths 4 to 8, and Bitwuzla at width 256, where an Unsat (or a branch
//! side dropped as infeasible) that Bitwuzla finds satisfiable fails the test. The last
//! needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]
#![allow(
    clippy::many_single_char_names,
    reason = "short names mirror the algebra under test"
)]

use alloy_primitives::U256;
use ouroboros_branch::xor::{Skip, Solved, solve, solve_within};
use ouroboros_branch::{Budget, Feasibility, check};
use ouroboros_expr::{BinOp, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, VarId, Width};
use ouroboros_smt::{Solver, Verdict, print};
use proptest::prelude::*;

const WORD: Sort = Sort::BitVec(Width::WORD);

fn var(pool: &mut ExprPool, name: &str) -> ExprId {
    pool.var(name, WORD).unwrap()
}

fn var_id(pool: &ExprPool, id: ExprId) -> VarId {
    let &Node::Var(var) = pool.node(id) else {
        panic!("not a variable");
    };
    var
}

fn word(pool: &mut ExprPool, k: U256) -> ExprId {
    pool.word(k)
}

fn xor(pool: &mut ExprPool, terms: &[ExprId]) -> ExprId {
    let (&first, rest) = terms.split_first().unwrap();
    rest.iter()
        .fold(first, |acc, &term| pool.bin(BinOp::Xor, acc, term).unwrap())
}

/// `terms` XORed equal to `k`.
fn xor_eq(pool: &mut ExprPool, terms: &[ExprId], k: U256) -> ExprId {
    let sum = xor(pool, terms);
    let k = word(pool, k);
    pool.eq(sum, k).unwrap()
}

fn xor_ne(pool: &mut ExprPool, terms: &[ExprId], k: U256) -> ExprId {
    let equal = xor_eq(pool, terms, k);
    pool.not(equal).unwrap()
}

fn holds(pool: &ExprPool, model: &Model, conjuncts: &[ExprId]) -> bool {
    let mut evaluator = Evaluator::new(pool, model);
    conjuncts
        .iter()
        .all(|&conjunct| evaluator.eval(conjunct) == Value::Bool(true))
}

fn solved(pool: &ExprPool, conjuncts: &[ExprId]) -> Solved {
    solve(pool, conjuncts, &[conjuncts], &Model::new())
}

fn assert_sat(pool: &ExprPool, conjuncts: &[ExprId]) -> Model {
    match solved(pool, conjuncts) {
        Solved::Sat(model) => {
            assert!(holds(pool, &model, conjuncts), "{model:?}");
            model
        }
        other @ (Solved::Unsat | Solved::NotApplicable(_)) => panic!("expected sat: {other:?}"),
    }
}

fn assert_unsat(pool: &ExprPool, conjuncts: &[ExprId]) {
    match solved(pool, conjuncts) {
        Solved::Unsat => {}
        other @ (Solved::Sat(_) | Solved::NotApplicable(_)) => {
            panic!("expected unsat: {other:?}")
        }
    }
}

fn assert_skips(pool: &ExprPool, conjuncts: &[ExprId], skip: Skip) {
    match solved(pool, conjuncts) {
        Solved::NotApplicable(found) => assert_eq!(found, skip),
        other @ (Solved::Unsat | Solved::Sat(_)) => panic!("expected {skip:?}: {other:?}"),
    }
}

fn k(n: u64) -> U256 {
    U256::from(n)
}

/// `CheckedXor.t.sol`'s `checkChain`: `x[i] ^ x[i + 1] == edges[i]` for `i < 7`, and the
/// XOR of the edges, which `x[0] ^ x[7]` equals.
struct Chain {
    xs: Vec<ExprId>,
    path: Vec<ExprId>,
    edges: Vec<U256>,
    parity: U256,
}

fn chain(pool: &mut ExprPool) -> Chain {
    let xs: Vec<ExprId> = (0..8).map(|i| var(pool, &format!("x{i}"))).collect();
    let edges: Vec<U256> = (0..7u64)
        .map(|i| (U256::from(0x1234_5678_9abc_u64) << (i * 29)) | k(i))
        .collect();
    let path = xs
        .windows(2)
        .zip(&edges)
        .map(|(pair, &edge)| xor_eq(pool, pair, edge))
        .collect();
    let parity = edges.iter().fold(U256::ZERO, |acc, &edge| acc ^ edge);
    Chain {
        xs,
        path,
        edges,
        parity,
    }
}

#[test]
fn a_chain_implies_its_ends_and_rules_out_their_negation() {
    let mut pool = ExprPool::new();
    let Chain {
        xs,
        mut path,
        parity,
        ..
    } = chain(&mut pool);
    let ends = [xs[0], xs[7]];
    let fails = xor_ne(&mut pool, &ends, parity);
    path.push(fails);
    assert_unsat(&pool, &path);
    path.pop();
    let passes = xor_eq(&mut pool, &ends, parity);
    path.push(passes);
    assert_sat(&pool, &path);
}

/// `checkComplementCycle`: `~(a ^ b) == l`, `b ^ c == r` imply `~(a ^ c) == l ^ r`.
#[test]
fn complements_cancel_around_a_cycle() {
    let mut pool = ExprPool::new();
    let (a, b, c) = (
        var(&mut pool, "a"),
        var(&mut pool, "b"),
        var(&mut pool, "c"),
    );
    let (l, r) = (k(0xdead) << 200, k(0xbeef) << 17);
    let ab = xor(&mut pool, &[a, b]);
    let not_ab = pool.bv_not(ab).unwrap();
    let l_id = word(&mut pool, l);
    let left = pool.eq(not_ab, l_id).unwrap();
    let right = xor_eq(&mut pool, &[b, c], r);
    let ac = xor(&mut pool, &[a, c]);
    let not_ac = pool.bv_not(ac).unwrap();
    let lr = word(&mut pool, l ^ r);
    let implied = pool.eq(not_ac, lr).unwrap();
    let forbidden = pool.not(implied).unwrap();
    assert_unsat(&pool, &[left, right, forbidden]);
    assert_sat(&pool, &[left, right, implied]);
}

/// `checkWrongHighBit`: the asserted parity is off in bit 255, so the failing side has a
/// model.
#[test]
fn a_wrong_parity_has_a_counterexample() {
    let mut pool = ExprPool::new();
    let (a, b, c) = (
        var(&mut pool, "a"),
        var(&mut pool, "b"),
        var(&mut pool, "c"),
    );
    let (l, r) = (k(77) << 100, k(99) << 3);
    let left = xor_eq(&mut pool, &[a, b], l);
    let right = xor_eq(&mut pool, &[b, c], r);
    let claim = xor_eq(&mut pool, &[a, c], l ^ r ^ (U256::from(1u8) << 255));
    let fails = pool.not(claim).unwrap();
    let model = assert_sat(&pool, &[left, right, fails]);
    assert_unsat(&pool, &[left, right, claim]);
    let value = |id| model.var(var_id(&pool, id)).cloned().unwrap();
    let (Value::Bv { value: va, .. }, Value::Bv { value: vb, .. }) = (value(a), value(b)) else {
        panic!("word values");
    };
    assert_eq!(va ^ vb, l);
}

#[test]
fn inconsistent_equalities_are_unsat() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let first = xor_eq(&mut pool, &[x, y], k(1));
    let second = xor_eq(&mut pool, &[y, z], k(2));
    let third = xor_eq(&mut pool, &[x, z], k(4));
    assert_unsat(&pool, &[first, second, third]);
}

/// The third equality is the XOR of the first two: dependent, not contradictory.
#[test]
fn a_dependent_equality_is_dropped() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let first = xor_eq(&mut pool, &[x, y], k(1));
    let second = xor_eq(&mut pool, &[y, z], k(2));
    let third = xor_eq(&mut pool, &[x, z], k(3));
    assert_sat(&pool, &[first, second, third]);
}

/// The zero model gives `x ^ z == 0`, which the disequality forbids: a free variable must
/// move.
#[test]
fn a_disequality_the_zero_choice_breaks_still_has_a_model() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let first = xor_eq(&mut pool, &[x, y], k(0));
    let second = xor_ne(&mut pool, &[x, z], k(0));
    let third = xor_ne(&mut pool, &[y, z], k(1));
    assert_sat(&pool, &[first, second, third]);
}

/// The witness satisfies conjuncts outside the system, `5 < y < 10`, and the model keeps
/// them: `y` is the free column (columns are numbered `x`, `z`, `y`, so `x` and `z` become
/// pivots), and free columns start at the witness's values. From zeros, `y` would break
/// them.
#[test]
fn free_columns_keep_the_witness_values() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let first = xor_eq(&mut pool, &[x, z], k(0x00ff));
    let second = xor_eq(&mut pool, &[x, y], k(0xff00));
    let (five, ten) = (word(&mut pool, k(5)), word(&mut pool, k(10)));
    let above = pool.ult(five, y).unwrap();
    let below = pool.ult(y, ten).unwrap();
    let conjuncts = [first, second, above, below];
    let mut witness = Model::new();
    witness
        .assign(&pool, var_id(&pool, y), Value::word(k(7)))
        .unwrap();
    let Solved::Sat(model) = solve(&pool, &conjuncts, &[&conjuncts], &witness) else {
        panic!("expected sat");
    };
    assert!(holds(&pool, &model, &conjuncts));
    assert_eq!(model.var(var_id(&pool, y)), Some(&Value::word(k(7))));
    assert_skips(&pool, &conjuncts, Skip::Model);
}

/// Read as equalities, `x ^ z == 1` and `y ^ z == 1` give `x ^ y == 0`, which `x ^ y == 5`
/// contradicts; as a disequality, `x ^ y != 5` holds. So the disequality never enters the
/// basis.
#[test]
fn a_disequality_is_never_a_pivot_row() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let differs = xor_ne(&mut pool, &[x, y], k(5));
    let first = xor_eq(&mut pool, &[x, z], k(1));
    let second = xor_eq(&mut pool, &[y, z], k(1));
    assert_sat(&pool, &[differs, first, second]);
}

/// `x == z` has no XOR, but it is over the system's columns, so it joins the rows and
/// contradicts `x ^ z == 3`, which the two XOR equalities imply.
#[test]
fn a_plain_equality_over_the_columns_joins_the_system() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let first = xor_eq(&mut pool, &[x, y], k(1));
    let second = xor_eq(&mut pool, &[y, z], k(2));
    let same = pool.eq(x, z).unwrap();
    assert_unsat(&pool, &[first, second, same]);
    // `w` is no column, so `x == w` stays out of the system, and the model, which leaves
    // `w` at the witness's zero, breaks it.
    let w = var(&mut pool, "w");
    let other = pool.eq(x, w).unwrap();
    assert_skips(&pool, &[first, second, other], Skip::Model);
}

/// `keccak(x)` on both sides is one column, which cancels.
#[test]
fn opaque_terms_that_cancel_prove_unsat() {
    let mut pool = ExprPool::new();
    let (x, y, z) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
    );
    let bytes: Vec<ExprId> = (0..32u16)
        .rev()
        .map(|byte| pool.extract(byte * 8 + 7, byte * 8, x).unwrap())
        .collect();
    let hash = pool.keccak(&bytes).unwrap();
    let first = xor_eq(&mut pool, &[hash, y], k(1));
    let second = xor_eq(&mut pool, &[hash, z], k(2));
    let third = xor_ne(&mut pool, &[y, z], k(3));
    assert_unsat(&pool, &[first, second, third]);
}

/// `x & 0xf0` and `y & 0x0f` make a row with no variable, so one of them would have to take a
/// value only evaluation can give: not applicable, never a wrong model.
#[test]
fn an_opaque_pivot_is_not_applicable() {
    let mut pool = ExprPool::new();
    let (x, y) = (var(&mut pool, "x"), var(&mut pool, "y"));
    let (high, low) = (word(&mut pool, k(0xf0)), word(&mut pool, k(0x0f)));
    let (xm, ym) = (
        pool.bin(BinOp::And, x, high).unwrap(),
        pool.bin(BinOp::And, y, low).unwrap(),
    );
    let first = xor_eq(&mut pool, &[xm, ym], k(0x30));
    let second = xor_ne(&mut pool, &[xm, ym], k(0x40));
    assert_skips(&pool, &[first, second], Skip::Model);
}

/// The system forces `x` to a large value, which `x < 5` outside it rules out.
#[test]
fn a_model_that_breaks_the_rest_of_the_path_is_not_applicable() {
    let mut pool = ExprPool::new();
    let (x, y) = (var(&mut pool, "x"), var(&mut pool, "y"));
    let zero = word(&mut pool, U256::ZERO);
    let y_zero = pool.eq(y, zero).unwrap();
    let first = xor_eq(&mut pool, &[x, y], k(1000));
    let not_x = pool.bv_not(x).unwrap();
    let not_y = pool.bv_not(y).unwrap();
    let flipped = xor(&mut pool, &[not_x, not_y]);
    let thousand = word(&mut pool, k(1000));
    let second = pool.eq(flipped, thousand).unwrap();
    let five = word(&mut pool, k(5));
    let small = pool.ult(x, five).unwrap();
    let conjuncts = [y_zero, first, second, small];
    assert_skips(&pool, &conjuncts, Skip::Model);
}

#[test]
fn a_single_relation_is_left_to_the_other_stages() {
    let mut pool = ExprPool::new();
    let (x, y) = (var(&mut pool, "x"), var(&mut pool, "y"));
    let only = xor_eq(&mut pool, &[x, y], k(3));
    assert_skips(&pool, &[only], Skip::Guard);
}

#[test]
fn relations_with_no_shared_column_are_left_to_the_other_stages() {
    let mut pool = ExprPool::new();
    let (x, y, z, w) = (
        var(&mut pool, "x"),
        var(&mut pool, "y"),
        var(&mut pool, "z"),
        var(&mut pool, "w"),
    );
    let first = xor_eq(&mut pool, &[x, y], k(3));
    let second = xor_eq(&mut pool, &[z, w], k(3));
    assert_skips(&pool, &[first, second], Skip::Guard);
}

#[test]
fn disequalities_alone_are_left_to_the_other_stages() {
    let mut pool = ExprPool::new();
    let (x, y) = (var(&mut pool, "x"), var(&mut pool, "y"));
    let first = xor_ne(&mut pool, &[x, y], k(3));
    let second = xor_ne(&mut pool, &[x, y], k(4));
    assert_skips(&pool, &[first, second], Skip::Guard);
}

#[test]
fn queries_without_xor_are_left_to_the_other_stages() {
    let mut pool = ExprPool::new();
    let (x, y) = (var(&mut pool, "x"), var(&mut pool, "y"));
    let equal = pool.eq(x, y).unwrap();
    let five = word(&mut pool, k(5));
    let small = pool.ult(x, five).unwrap();
    assert_skips(&pool, &[equal, small], Skip::Guard);
    assert_skips(&pool, &[], Skip::Guard);
}

#[test]
fn more_than_64_columns_is_too_wide() {
    let mut pool = ExprPool::new();
    // 33 relations of three variables each, chained by their ends: 67 columns.
    let xs: Vec<ExprId> = (0..67).map(|i| var(&mut pool, &format!("x{i}"))).collect();
    let conjuncts: Vec<ExprId> = xs
        .windows(3)
        .step_by(2)
        .map(|three| xor_eq(&mut pool, three, k(1)))
        .collect();
    assert_eq!(conjuncts.len(), 33);
    assert_skips(&pool, &conjuncts, Skip::TooWide);
}

#[test]
fn more_than_64_relations_is_too_wide() {
    let mut pool = ExprPool::new();
    let (x, y) = (var(&mut pool, "x"), var(&mut pool, "y"));
    let mut conjuncts: Vec<ExprId> = (0..65).map(|i| xor_ne(&mut pool, &[x, y], k(i))).collect();
    conjuncts.push(xor_eq(&mut pool, &[x, y], k(100)));
    assert_skips(&pool, &conjuncts, Skip::TooWide);
}

#[test]
fn running_out_of_work_is_not_applicable() {
    let mut pool = ExprPool::new();
    let Chain {
        xs,
        mut path,
        parity,
        ..
    } = chain(&mut pool);
    let fails = xor_ne(&mut pool, &[xs[0], xs[7]], parity);
    path.push(fails);
    let witness = Model::new();
    for work in [0, 10, 40] {
        match solve_within(&pool, &path, &[&path], &witness, work) {
            Solved::NotApplicable(Skip::Budget) => {}
            other @ (Solved::Unsat | Solved::Sat(_) | Solved::NotApplicable(_)) => {
                panic!("{work}: {other:?}")
            }
        }
    }
    assert!(matches!(
        solve_within(&pool, &path, &[&path], &witness, 1_000),
        Solved::Unsat
    ));
}

/// The branch checker drops the side the chain rules out and gives the other a model,
/// from a witness that satisfies the path.
#[test]
fn the_branch_checker_decides_both_sides_of_a_chain() {
    let mut pool = ExprPool::new();
    let Chain {
        xs,
        path,
        edges,
        parity,
    } = chain(&mut pool);
    let mut witness = Model::new();
    let mut value = U256::ZERO;
    for (i, &x) in xs.iter().enumerate() {
        witness
            .assign(&pool, var_id(&pool, x), Value::word(value))
            .unwrap();
        value ^= edges.get(i).copied().unwrap_or_default();
    }
    assert!(holds(&pool, &witness, &path));
    let holds_side = xor_eq(&mut pool, &[xs[0], xs[7]], parity);
    let fails_side = pool.not(holds_side).unwrap();
    assert!(matches!(
        check(&pool, &path, &witness, fails_side, Budget::default()),
        Feasibility::Infeasible
    ));
    // A witness of zeros breaks the path; the model still holds on all of it.
    let Feasibility::Feasible(model) =
        check(&pool, &path, &Model::new(), holds_side, Budget::default())
    else {
        panic!("the passing side holds");
    };
    assert!(holds(&pool, &model, &path));
    assert!(holds(&pool, &model, &[holds_side]));
}

/// One XOR item of a generated relation.
#[derive(Clone, Copy, Debug)]
enum Item {
    Var(usize),
    /// `x & mask`, an opaque column.
    Masked(usize, u64),
}

#[derive(Clone, Debug)]
struct Rel {
    items: Vec<Item>,
    not: bool,
    constant: u64,
    equal: bool,
}

fn rel(vars: usize, opaque: bool) -> impl Strategy<Value = Rel> {
    let item = if opaque {
        prop_oneof![
            3 => (0..vars).prop_map(Item::Var),
            1 => ((0..vars), any::<u64>()).prop_map(|(v, m)| Item::Masked(v, m)),
        ]
        .boxed()
    } else {
        (0..vars).prop_map(Item::Var).boxed()
    };
    (
        prop::collection::vec(item, 1..4),
        any::<bool>(),
        any::<u64>(),
        prop::bool::weighted(0.7),
    )
        .prop_map(|(items, not, constant, equal)| Rel {
            items,
            not,
            constant,
            equal,
        })
}

/// `rel`'s side: its items XORed, then complemented if `rel.not`.
fn side(pool: &mut ExprPool, vars: &[ExprId], rel: &Rel, width: Width) -> ExprId {
    let terms: Vec<ExprId> = rel
        .items
        .iter()
        .map(|&item| match item {
            Item::Var(v) => vars[v],
            Item::Masked(v, m) => {
                let m = pool.bv_const(U256::from(m) & width.mask(), width).unwrap();
                pool.bin(BinOp::And, vars[v], m).unwrap()
            }
        })
        .collect();
    let term = xor(pool, &terms);
    if rel.not {
        pool.bv_not(term).unwrap()
    } else {
        term
    }
}

/// `side == constant`, or `side != constant` unless `equal`.
fn relate(pool: &mut ExprPool, side: ExprId, constant: U256, equal: bool) -> ExprId {
    let Sort::BitVec(width) = pool.sort(side) else {
        panic!("a bitvector side");
    };
    let constant = pool.bv_const(constant & width.mask(), width).unwrap();
    let relation = pool.eq(side, constant).unwrap();
    if equal {
        relation
    } else {
        pool.not(relation).unwrap()
    }
}

/// Builds `rels` over `vars` at `width`, with constants and masks cut to the width.
fn build(pool: &mut ExprPool, vars: &[ExprId], rels: &[Rel], width: Width) -> Vec<ExprId> {
    rels.iter()
        .map(|rel| {
            let side = side(pool, vars, rel, width);
            relate(pool, side, U256::from(rel.constant), rel.equal)
        })
        .collect()
}

/// Whether at least two variables appear an odd number of times in `rel`, so the
/// builder keeps an XOR at the top of its side.
fn mixes_variables(rel: &Rel) -> bool {
    let mut odd = 0u64;
    for &item in &rel.items {
        if let Item::Var(v) = item {
            odd ^= 1 << v;
        }
    }
    odd.count_ones() >= 2
}

/// Whether `rels` hold at `values`, computed directly on machine words.
fn rels_hold(rels: &[Rel], values: &[u64], mask: u64) -> bool {
    rels.iter().all(|rel| {
        let mut sum = rel.items.iter().fold(0, |acc, &item| {
            acc ^ match item {
                Item::Var(v) => values[v],
                Item::Masked(v, m) => values[v] & m,
            }
        });
        if rel.not {
            sum = !sum;
        }
        ((sum ^ rel.constant) & mask == 0) == rel.equal
    })
}

/// Shapes small enough to enumerate: at most 16 bits of variables in all.
fn small_system() -> impl Strategy<Value = (u16, usize, Vec<Rel>, Vec<u64>, bool)> {
    (4u16..=8, any::<bool>()).prop_flat_map(|(bits, opaque)| {
        let vars = (16 / usize::from(bits)).clamp(2, 4);
        (
            Just(bits),
            Just(vars),
            prop::collection::vec(rel(vars, opaque), 2..6),
            prop::collection::vec(any::<u64>(), vars),
            Just(opaque),
        )
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    /// Unsat only if no assignment satisfies the system, a model only if it does, and
    /// with only variables every system the guard admits is decided.
    #[test]
    fn verdicts_match_every_assignment((bits, vars, rels, start, opaque) in small_system()) {
        let width = Width::new(bits).unwrap();
        let mask = (1u64 << bits) - 1;
        let mut pool = ExprPool::new();
        let ids: Vec<ExprId> = (0..vars)
            .map(|i| pool.var(&format!("v{i}"), Sort::BitVec(width)).unwrap())
            .collect();
        let conjuncts = build(&mut pool, &ids, &rels, width);
        let mut witness = Model::new();
        for (&id, &value) in ids.iter().zip(&start) {
            let value = Value::Bv { value: U256::from(value & mask), width };
            witness.assign(&pool, var_id(&pool, id), value).unwrap();
        }
        let total = 1u64 << (u32::from(bits) * u32::try_from(vars).unwrap());
        let satisfiable = (0..total).any(|assignment| {
            let values: Vec<u64> =
                (0..vars).map(|i| (assignment >> (usize::from(bits) * i)) & mask).collect();
            rels_hold(&rels, &values, mask)
        });
        match solve(&pool, &conjuncts, &[&conjuncts], &witness) {
            Solved::Unsat => prop_assert!(!satisfiable, "{rels:?}"),
            Solved::Sat(model) => {
                prop_assert!(satisfiable);
                prop_assert!(holds(&pool, &model, &conjuncts));
            }
            Solved::NotApplicable(skip) => {
                // A relation on one variable folds to `v == c` and leaves the system, so
                // the model may break it.
                let pure = !opaque && rels.iter().all(mixes_variables);
                prop_assert!(!pure || skip == Skip::Guard, "{skip:?} on {rels:?}");
            }
        }
    }
}

/// With a time limit, so a slow query fails the case instead of hanging the run.
fn bitwuzla(pool: &mut ExprPool, conjuncts: &[ExprId]) -> Verdict {
    let all = conjuncts
        .iter()
        .fold(pool.bool_const(true), |acc, &c| pool.and(acc, c).unwrap());
    let script = print(pool, all).unwrap();
    Solver::default()
        .with_time_limit_ms(10_000)
        .check(pool, &script)
        .unwrap()
}

/// Relations over 256-bit words and a hidden solution for the test to take their constants
/// from; in some systems one relation gets a different constant, so both verdicts are common.
fn wide_system() -> impl Strategy<Value = (usize, Vec<Rel>, Vec<[u64; 4]>, Option<usize>)> {
    (2usize..=6).prop_flat_map(|vars| {
        (
            Just(vars),
            prop::collection::vec(rel(vars, true), 2..9),
            prop::collection::vec(any::<[u64; 4]>(), vars),
            prop::option::of(0usize..8),
        )
    })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]

    /// Every Unsat, from the module or a branch side the checker drops, is Bitwuzla's
    /// unsat too; every model holds.
    #[test]
    fn unsat_agrees_with_bitwuzla((vars, rels, hidden, broken) in wide_system()) {
        let mut pool = ExprPool::new();
        let ids: Vec<ExprId> = (0..vars).map(|i| var(&mut pool, &format!("v{i}"))).collect();
        let hidden: Vec<U256> = hidden.into_iter().map(U256::from_limbs).collect();
        // Constants that `hidden` satisfies, as words: build each side, evaluate it there.
        let mut solution = Model::new();
        for (&id, &value) in ids.iter().zip(&hidden) {
            solution.assign(&pool, var_id(&pool, id), Value::word(value)).unwrap();
        }
        let mut conjuncts = Vec::new();
        for (i, rel) in rels.iter().enumerate() {
            let side = side(&mut pool, &ids, rel, Width::WORD);
            let Value::Bv { value: at_hidden, .. } = Evaluator::new(&pool, &solution).eval(side)
            else {
                panic!("a word");
            };
            let constant = if broken == Some(i) {
                at_hidden ^ U256::from(rel.constant | 1)
            } else {
                at_hidden
            };
            conjuncts.push(relate(&mut pool, side, constant, rel.equal));
        }
        let verdict = bitwuzla(&mut pool, &conjuncts);
        match solve(&pool, &conjuncts, &[&conjuncts], &Model::new()) {
            Solved::Unsat => prop_assert!(matches!(verdict, Verdict::Unsat), "{verdict:?}"),
            Solved::Sat(model) => {
                prop_assert!(holds(&pool, &model, &conjuncts));
                prop_assert!(!matches!(verdict, Verdict::Unsat));
            }
            Solved::NotApplicable(_) => {}
        }
        let Some((&cond, path)) = conjuncts.split_last() else {
            return Ok(());
        };
        match check(&pool, path, &Model::new(), cond, Budget::default()) {
            Feasibility::Infeasible => {
                prop_assert!(matches!(verdict, Verdict::Unsat), "{verdict:?}");
            }
            Feasibility::Feasible(model) => {
                prop_assert!(holds(&pool, &model, &conjuncts));
            }
            Feasibility::Inconclusive => {}
        }
    }
}
