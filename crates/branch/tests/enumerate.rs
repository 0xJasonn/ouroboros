//! Deciding small-domain queries by evaluating them at every assignment.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_primitives::U256;
use ouroboros_branch::Bounds;
use ouroboros_branch::enumerate::{
    BRANCH_WORK, Enumerated, WORK, applies, decide, decide_within, refuted_by_cuts,
};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Model, Node, Sort, Value, VarId, Width, eval};

const WORD: Sort = Sort::BitVec(Width::WORD);

fn bits(n: u16) -> Sort {
    Sort::BitVec(Width::new(n).unwrap())
}

fn var_id(pool: &ExprPool, id: ExprId) -> VarId {
    let &Node::Var(var) = pool.node(id) else {
        panic!("not a variable");
    };
    var
}

/// `zext(x) * zext(x) == square` over words, for an 8-bit `x`.
fn square_is(pool: &mut ExprPool, x: ExprId, square: u64) -> ExprId {
    let wide = pool.zero_extend(248, x).unwrap();
    let product = pool.bin(BinOp::Mul, wide, wide).unwrap();
    let square = pool.word(U256::from(square));
    pool.eq(product, square).unwrap()
}

#[test]
fn the_first_satisfying_assignment_is_the_model() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let query = square_is(&mut pool, x, 49);
    let Some(Enumerated::Sat(model)) = decide(&pool, &[query]) else {
        panic!("x = 7 squares to 49");
    };
    assert_eq!(
        model.var(var_id(&pool, x)),
        Some(&Value::Bv {
            value: U256::from(7u8),
            width: Width::BYTE,
        })
    );
    assert_eq!(eval(&pool, &model, query), Value::Bool(true));
}

#[test]
fn no_satisfying_assignment_is_unsat() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let query = square_is(&mut pool, x, 2);
    assert_eq!(decide(&pool, &[query]), Some(Enumerated::Unsat));
}

/// The conjuncts hold together only at x = 3 with b true; the highest values of x come
/// last, so the search must go through every combination of the two variables.
#[test]
fn booleans_and_bitvectors_are_enumerated_together() {
    let mut pool = ExprPool::new();
    let b = pool.var("b", Sort::Bool).unwrap();
    let x = pool.var("x", bits(8)).unwrap();
    let three = pool.bv_const(U256::from(3u8), Width::BYTE).unwrap();
    let is_three = pool.eq(x, three).unwrap();
    let Some(Enumerated::Sat(model)) = decide(&pool, &[b, is_three]) else {
        panic!("b true and x = 3 satisfy both");
    };
    assert_eq!(model.var(var_id(&pool, b)), Some(&Value::Bool(true)));
    let not_b = pool.not(b).unwrap();
    assert_eq!(
        decide(&pool, &[not_b, b, is_three]),
        Some(Enumerated::Unsat)
    );
}

/// Keccak has a real definition, so the evaluator computes it and the hash of the one
/// byte that matches is found, where the solver only has axioms about it.
#[test]
fn real_hashes_are_evaluated() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let five = pool.bv_const(U256::from(5u8), Width::BYTE).unwrap();
    let target = pool.keccak(&[five]).unwrap();
    let hash = pool.keccak(&[x]).unwrap();
    let query = pool.eq(hash, target).unwrap();
    let Some(Enumerated::Sat(model)) = decide(&pool, &[query]) else {
        panic!("x = 5 hashes to the target");
    };
    assert_eq!(
        model.var(var_id(&pool, x)),
        Some(&Value::Bv {
            value: U256::from(5u8),
            width: Width::BYTE,
        })
    );
}

#[test]
fn wide_variables_are_left_to_the_solver() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let query = pool.eq(x, zero).unwrap();
    assert!(!applies(&pool, &[query]));
    assert_eq!(decide(&pool, &[query]), None);
}

#[test]
fn arrays_are_left_to_the_solver() {
    let mut pool = ExprPool::new();
    let storage = pool
        .var(
            "storage",
            Sort::Array {
                index: Width::WORD,
                value: Width::WORD,
            },
        )
        .unwrap();
    let zero = pool.word(U256::ZERO);
    let read = pool.select(storage, zero).unwrap();
    let query = pool.eq(read, zero).unwrap();
    assert!(!applies(&pool, &[query]));
}

/// A function without a definition can take any value, which no evaluation covers.
#[test]
fn uninterpreted_functions_are_left_to_the_solver() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let f = pool.declare_fun("f", vec![bits(8)], WORD).unwrap();
    let applied = pool.apply(f, &[x]).unwrap();
    let zero = pool.word(U256::ZERO);
    let query = pool.eq(applied, zero).unwrap();
    assert!(!applies(&pool, &[query]));
}

/// 2^24 assignments of a three-node query cost 3 * 2^24 = 50M evaluations, within
/// [`WORK`]; 2^26 of them cost 3 * 2^26, over it.
#[test]
fn the_work_cap_counts_assignments_times_nodes() {
    let mut pool = ExprPool::new();
    for (width, applies_to) in [(24, true), (26, false)] {
        let x = pool.var(&format!("x{width}"), bits(width)).unwrap();
        let zero = pool
            .bv_const(U256::ZERO, Width::new(width).unwrap())
            .unwrap();
        let query = pool.eq(x, zero).unwrap();
        assert_eq!(pool.reachable(query).len(), 3);
        assert_eq!(applies(&pool, &[query]), applies_to, "{width} bits");
    }
    const { assert!(3 << 24 <= WORK && 3 << 26 > WORK) };
}

#[test]
fn no_variables_is_one_assignment() {
    let mut pool = ExprPool::new();
    let truth = pool.bool_const(true);
    assert!(matches!(
        decide(&pool, &[truth]),
        Some(Enumerated::Sat(model)) if model == Model::new()
    ));
}

/// Both values of `b` satisfy `b || x == 0` at x = 0; false comes first.
#[test]
fn false_is_tried_before_true() {
    let mut pool = ExprPool::new();
    let b = pool.var("b", Sort::Bool).unwrap();
    let x = pool.var("x", bits(8)).unwrap();
    let zero = pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
    let is_zero = pool.eq(x, zero).unwrap();
    let query = pool.or(b, is_zero).unwrap();
    let Some(Enumerated::Sat(model)) = decide(&pool, &[query]) else {
        panic!("b false and x = 0 satisfy it");
    };
    assert_eq!(model.var(var_id(&pool, b)), Some(&Value::Bool(false)));
}

/// Each variable takes only its own bits of the assignment, so a variable below another
/// gets values of its width.
#[test]
fn each_variable_takes_its_own_bits() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let y = pool.var("y", bits(8)).unwrap();
    let three = pool.bv_const(U256::from(3u8), Width::BYTE).unwrap();
    let five = pool.bv_const(U256::from(5u8), Width::BYTE).unwrap();
    let x_is_three = pool.eq(x, three).unwrap();
    let y_is_five = pool.eq(y, five).unwrap();
    let Some(Enumerated::Sat(model)) = decide(&pool, &[x_is_three, y_is_five]) else {
        panic!("x = 3 and y = 5 satisfy both");
    };
    for (var, value) in [(x, 3u8), (y, 5)] {
        assert_eq!(
            model.var(var_id(&pool, var)),
            Some(&Value::Bv {
                value: U256::from(value),
                width: Width::BYTE,
            })
        );
    }
}

/// x² = 49 over an 8-bit x: filtering x by its one conjunct evaluates 256 values of a
/// 5-node conjunct, 1,280 nodes, and the one value left, x = 7, is charged one more, as an
/// assignment with no conjunct left to check; a smaller budget leaves the query to the solver,
/// and that budget or more decides it as [`decide`] does.
#[test]
fn a_budget_below_the_counted_work_answers_nothing() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let query = square_is(&mut pool, x, 49);
    assert_eq!(pool.reachable(query).len(), 5);
    assert_eq!(decide_within(&pool, &[query], 1_280), None);
    assert_eq!(
        decide_within(&pool, &[query], 1_281),
        decide(&pool, &[query])
    );
}

/// x < 3 bounds x to 0..=2, so filtering tries 3 values of its 3-node conjunct, and 768
/// assignments are left, each charged the 5 nodes of `x·y == 6` (y has no conjunct of its
/// own): 3·3 + 768·5 = 3,849 nodes.
#[test]
fn assignments_left_after_filtering_are_charged_the_rest() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(8)).unwrap();
    let y = pool.var("y", bits(8)).unwrap();
    let three = pool.bv_const(U256::from(3u8), Width::BYTE).unwrap();
    let small = pool.ult(x, three).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let six = pool.bv_const(U256::from(6u8), Width::BYTE).unwrap();
    let is_six = pool.eq(product, six).unwrap();
    let query = [small, is_six];
    assert_eq!(pool.reachable(small).len(), 3);
    assert_eq!(pool.reachable(is_six).len(), 5);
    let work = 3 * 3 + 3 * 256 * 5;
    assert_eq!(decide_within(&pool, &query, work - 1), None);
    assert_eq!(decide_within(&pool, &query, work), decide(&pool, &query));
    assert!(matches!(decide(&pool, &query), Some(Enumerated::Sat(_))));
}

/// Two variables no conjunct reads alone, with more values than memory holds: the count must
/// reject the query from their ranges, not from a list of their values.
#[test]
fn a_query_past_the_budget_is_rejected_without_listing_its_values() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", bits(48)).unwrap();
    let y = pool.var("y", bits(48)).unwrap();
    let below = pool.ult(x, y).unwrap();
    assert_eq!(decide_within(&pool, &[below], 1 << 50), None);
}

/// A word whose range is 1..=16, as InvMod17's seed: too wide for [`decide`], 16 values for
/// [`decide_within`], which finds x = 7 for x² = 49 and no x for x² = 2.
#[test]
fn a_wide_variable_with_a_narrow_range_is_enumerated_over_its_range() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let sixteen = pool.word(U256::from(16u8));
    let above_zero = pool.ult(zero, x).unwrap();
    let not_above = pool.ult(sixteen, x).unwrap();
    let at_most_sixteen = pool.not(not_above).unwrap();
    let range = pool.and(above_zero, at_most_sixteen).unwrap();
    let square = |pool: &mut ExprPool, n: u8| {
        let product = pool.bin(BinOp::Mul, x, x).unwrap();
        let n = pool.word(U256::from(n));
        pool.eq(product, n).unwrap()
    };
    let is_49 = square(&mut pool, 49);
    let is_2 = square(&mut pool, 2);
    assert_eq!(decide(&pool, &[range, is_49]), None);
    let Some(Enumerated::Sat(model)) = decide_within(&pool, &[range, is_49], 1 << 10) else {
        panic!("x = 7 is in range and squares to 49");
    };
    assert_eq!(
        model.var(var_id(&pool, x)),
        Some(&Value::Bv {
            value: U256::from(7u8),
            width: Width::WORD,
        })
    );
    assert_eq!(
        decide_within(&pool, &[range, is_2], 1 << 10),
        Some(Enumerated::Unsat)
    );
    // Without the range, its 2^256 values are past any budget.
    assert_eq!(decide_within(&pool, &[is_49], u64::MAX), None);
}

/// The plain count [`decide`] must agree with: every assignment of `vars` in order, the
/// first variable in the lowest bits, each conjunct evaluated under the full assignment.
fn counted(pool: &ExprPool, vars: &[(VarId, Option<Width>)], conjuncts: &[ExprId]) -> Enumerated {
    let bits: u32 = vars
        .iter()
        .map(|&(_, width)| width.map_or(1, |width| u32::from(width.bits())))
        .sum();
    for assignment in 0..1u64 << bits {
        let mut model = Model::new();
        let mut rest = assignment;
        for &(var, width) in vars {
            let value = match width {
                None => Value::Bool(rest & 1 == 1),
                Some(width) => Value::Bv {
                    value: U256::from(rest) & width.mask(),
                    width,
                },
            };
            rest >>= width.map_or(1, Width::bits);
            model.assign(pool, var, value).unwrap();
        }
        if conjuncts
            .iter()
            .all(|&conjunct| eval(pool, &model, conjunct) == Value::Bool(true))
        {
            return Enumerated::Sat(model);
        }
    }
    Enumerated::Unsat
}

/// A conjunct over a 6-bit `x`, a 5-bit `y` and a Boolean `b`, by `kind`: some read one
/// variable, so [`decide`] filters by them first, some read two, and a conjunction's parts
/// each read one.
fn conjunct(
    pool: &mut ExprPool,
    [x, y, b]: [ExprId; 3],
    kind: u8,
    first: u8,
    second: u8,
) -> ExprId {
    let wide_x = pool.zero_extend(2, x).unwrap();
    let wide_y = pool.zero_extend(3, y).unwrap();
    let first = pool.bv_const(U256::from(first), Width::BYTE).unwrap();
    let second = pool.bv_const(U256::from(second), Width::BYTE).unwrap();
    match kind % 9 {
        0 => pool.ult(first, wide_x).unwrap(),
        1 => pool.ult(wide_x, first).unwrap(),
        2 => pool.ult(first, wide_y).unwrap(),
        3 => {
            let sum = pool.bin(BinOp::Add, wide_x, wide_y).unwrap();
            pool.eq(sum, first).unwrap()
        }
        4 => {
            let product = pool.bin(BinOp::Mul, wide_x, wide_y).unwrap();
            pool.ult(product, first).unwrap()
        }
        5 => b,
        6 => {
            let low = pool.bin(BinOp::And, wide_x, first).unwrap();
            pool.eq(low, second).unwrap()
        }
        7 => {
            let below = pool.ult(wide_y, first).unwrap();
            pool.or(b, below).unwrap()
        }
        _ => {
            let x_above = pool.ult(first, wide_x).unwrap();
            let y_below = pool.ult(wide_y, second).unwrap();
            pool.and(x_above, y_below).unwrap()
        }
    }
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(512))]

    /// Filtering each variable by its own conjuncts first, or by the path's bounds, changes
    /// neither the answer nor the model.
    #[test]
    fn filtered_domains_give_the_plain_count_s_answer(
        picks in proptest::collection::vec((0u8..9, 0u8..=255, 0u8..=255), 0..5)
    ) {
        let mut pool = ExprPool::new();
        let x = pool.var("x", bits(6)).unwrap();
        let y = pool.var("y", bits(5)).unwrap();
        let b = pool.var("b", Sort::Bool).unwrap();
        let conjuncts: Vec<ExprId> = picks
            .iter()
            .map(|&(kind, c, d)| conjunct(&mut pool, [x, y, b], kind, c, d))
            .collect();
        let reached = pool.reachable_all(&conjuncts);
        let vars: Vec<(VarId, Option<Width>)> = [
            (x, Width::new(6)),
            (y, Width::new(5)),
            (b, None),
        ]
        .into_iter()
        .filter(|(var, _)| reached.contains(var))
        .map(|(var, width)| (var_id(&pool, var), width))
        .collect();
let want = counted(&pool, &vars, &conjuncts);
        proptest::prop_assert_eq!(decide(&pool, &conjuncts), Some(want.clone()));
        proptest::prop_assert_eq!(decide_within(&pool, &conjuncts, u64::MAX), Some(want));
    }
}

/// The 32 bytes of the word `word`, most significant first.
fn word_bytes(pool: &mut ExprPool, word: ExprId) -> Vec<ExprId> {
    (0..32u16)
        .rev()
        .map(|byte| pool.extract(byte * 8 + 7, byte * 8, word).unwrap())
        .collect()
}

/// `keccak(key, 4) + 1`: the slot of a mapping at slot 4 holding a struct, its second field.
fn field_slot(pool: &mut ExprPool, key: ExprId) -> ExprId {
    let four = pool.word(U256::from(4));
    let mut bytes = word_bytes(pool, key);
    bytes.extend(word_bytes(pool, four));
    let hash = pool.keccak(&bytes).unwrap();
    let one = pool.word(U256::from(1));
    pool.bin(BinOp::Add, hash, one).unwrap()
}

fn refuted(pool: &ExprPool, conjuncts: &[ExprId], work: u64) -> bool {
    refuted_by_cuts(pool, conjuncts, work, &mut Bounds::new(pool, conjuncts))
}

/// A storage read at the slot `keccak(w % 5, 4) + 1`, compared with the two slots the path
/// wrote, those of keys 1 and 3, is a word only through `w % 5`: its five values decide it,
/// where the word `w` leaves plain enumeration nothing to count.
#[test]
fn a_read_at_a_hashed_small_key_is_refuted_by_the_key_s_values() {
    let mut pool = ExprPool::new();
    let w = pool.var("w", WORD).unwrap();
    let five = pool.word(U256::from(5));
    let key = pool.bin(BinOp::Mod, w, five).unwrap();
    let slot = field_slot(&mut pool, key);
    let (one, three) = (pool.word(U256::from(1)), pool.word(U256::from(3)));
    let written = [field_slot(&mut pool, one), field_slot(&mut pool, three)];
    assert!(written.iter().all(|&slot| pool.const_value(slot).is_some()));
    // What the slot held before, below 8: a choice among constants alone the pool would
    // decide by itself.
    let held = pool.var("held", WORD).unwrap();
    let (seven, nine) = (pool.word(U256::from(7)), pool.word(U256::from(9)));
    let at_three = pool.eq(slot, written[1]).unwrap();
    let inner = pool.ite(at_three, nine, held).unwrap();
    let at_one = pool.eq(slot, written[0]).unwrap();
    let read = pool.ite(at_one, seven, inner).unwrap();
    let four = pool.word(U256::from(4));
    let above_four = pool.ult(four, w).unwrap();
    let eight = pool.word(U256::from(8));
    let held_below_eight = pool.ult(held, eight).unwrap();
    let reads_eight = pool.eq(read, eight).unwrap();
    let reads_nine = pool.eq(read, nine).unwrap();
    let never = [above_four, held_below_eight, reads_eight];
    assert_eq!(decide_within(&pool, &never, BRANCH_WORK), None);
    assert!(refuted(&pool, &never, BRANCH_WORK));
    // w = 8 reads key 3's nine.
    assert!(!refuted(
        &pool,
        &[above_four, held_below_eight, reads_nine],
        BRANCH_WORK
    ));
    // The five values times the nodes above `w % 5` are counted before any is tried.
    assert!(!refuted(&pool, &never, 4));
}

/// The terms above one small term are computed from it, so they keep their relation: with
/// `w % 5` at 4, `ite(w % 5 = 1, 7, 9) + w % 5` is 13, never 8. Cut apart, as two inputs, the
/// sum and the key would admit 8 and 4 together.
#[test]
fn terms_above_a_small_term_keep_their_relation() {
    let mut pool = ExprPool::new();
    let w = pool.var("w", WORD).unwrap();
    let five = pool.word(U256::from(5));
    let key = pool.bin(BinOp::Mod, w, five).unwrap();
    let word = |pool: &mut ExprPool, n: u8| pool.word(U256::from(n));
    let (one, four, seven, nine) = (
        word(&mut pool, 1),
        word(&mut pool, 4),
        word(&mut pool, 7),
        word(&mut pool, 9),
    );
    let is_one = pool.eq(key, one).unwrap();
    let picked = pool.ite(is_one, seven, nine).unwrap();
    let sum = pool.bin(BinOp::Add, picked, key).unwrap();
    let (eight, thirteen) = (word(&mut pool, 8), word(&mut pool, 13));
    let sum_eight = pool.eq(sum, eight).unwrap();
    let key_four = pool.eq(key, four).unwrap();
    assert!(refuted(&pool, &[sum_eight, key_four], BRANCH_WORK));
    let sum_thirteen = pool.eq(sum, thirteen).unwrap();
    assert!(!refuted(&pool, &[sum_thirteen, key_four], BRANCH_WORK));
    // Only the key's last value, 4, makes the sum 13.
    assert!(!refuted(&pool, &[sum_thirteen], BRANCH_WORK));
}

/// A term over `w`, a 17-bit variable as a word, too wide to be a cut itself, by `kind`: most
/// have few values.
fn small_term(pool: &mut ExprPool, w: ExprId, kind: u8, c: u8) -> ExprId {
    let constant = |pool: &mut ExprPool, n: u64| pool.word(U256::from(n));
    match kind % 5 {
        0 => {
            let divisor = constant(pool, u64::from(c % 7) + 2);
            pool.bin(BinOp::Mod, w, divisor).unwrap()
        }
        1 => {
            let mask = constant(pool, u64::from(c & 0x3f));
            pool.bin(BinOp::And, w, mask).unwrap()
        }
        2 => {
            let divisor = constant(pool, 4096);
            pool.bin(BinOp::Div, w, divisor).unwrap()
        }
        3 => {
            let (three, which) = (constant(pool, 3), constant(pool, u64::from(c % 3)));
            let low = pool.bin(BinOp::Mod, w, three).unwrap();
            let is = pool.eq(low, which).unwrap();
            let (then, other) = (
                constant(pool, u64::from(c % 5)),
                constant(pool, u64::from(c % 7)),
            );
            pool.ite(is, then, other).unwrap()
        }
        _ => {
            let (shift, four) = (constant(pool, u64::from(c)), constant(pool, 4));
            let moved = pool.bin(BinOp::Add, w, shift).unwrap();
            pool.bin(BinOp::Mod, moved, four).unwrap()
        }
    }
}

/// A conjunct over [`small_term`]s of `w`, by `kind`, or one that reads `w` itself.
fn cut_conjunct(pool: &mut ExprPool, w: ExprId, (kind, a, b, c): (u8, u8, u8, u8)) -> ExprId {
    let first = small_term(pool, w, a, c);
    let second = small_term(pool, w, b, c.wrapping_mul(3));
    match kind % 5 {
        0 => {
            let value = pool.word(U256::from(c % 8));
            pool.eq(first, value).unwrap()
        }
        1 => pool.ult(first, second).unwrap(),
        2 => {
            let same = pool.eq(first, second).unwrap();
            pool.not(same).unwrap()
        }
        3 => {
            let bound = pool.word(U256::from(u64::from(c) << 9));
            pool.ult(w, bound).unwrap()
        }
        _ => {
            let three = pool.word(U256::from(3));
            let tripled = pool.bin(BinOp::Mul, w, three).unwrap();
            let value = pool.word(U256::from(u64::from(c) << 8));
            pool.eq(tripled, value).unwrap()
        }
    }
}

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(128))]

    /// Every refutation by the small terms is one counting every value of `w` makes too.
    #[test]
    fn a_refutation_by_small_terms_holds_for_every_value(
        picks in proptest::collection::vec((0u8..5, 0u8..5, 0u8..5, 0u8..=255), 1..5)
    ) {
        let mut pool = ExprPool::new();
        let narrow = pool.var("w", bits(17)).unwrap();
        let w = pool.zero_extend(239, narrow).unwrap();
        let conjuncts: Vec<ExprId> = picks
            .iter()
            .map(|&pick| cut_conjunct(&mut pool, w, pick))
            .collect();
        if refuted(&pool, &conjuncts, u64::MAX) {
            proptest::prop_assert_eq!(
                decide_within(&pool, &conjuncts, u64::MAX),
                Some(Enumerated::Unsat)
            );
        }
    }
}
