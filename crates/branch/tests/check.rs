//! The branch checker against Bitwuzla: every `Infeasible` must be Unsat, and every
//! `Feasible` model must satisfy the path and the condition under our own evaluator.
//! Needs `bitwuzla` on PATH.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::print_stdout,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]
#![allow(
    clippy::many_single_char_names,
    reason = "short names mirror the algebra under test"
)]

use std::hash::{Hash, Hasher};
use std::io::Write;

use alloy_primitives::U256;
use ouroboros_branch::{
    Budget, Feasibility, PathIndex, Stage2, bisection_candidate, check, check_counting,
    check_indexed,
};
use ouroboros_expr::{BinOp, Evaluator, ExprId, ExprPool, Model, Node, Sort, Value, Width, eval};
use ouroboros_smt::{Solver, Verdict, print};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};

const WORD: Sort = Sort::BitVec(Width::WORD);

fn w(x: u64) -> U256 {
    U256::from(x)
}

fn address_mask() -> U256 {
    (U256::from(1u8) << 160) - U256::from(1u8)
}

fn conjunction(pool: &mut ExprPool, path: &[ExprId], cond: ExprId) -> ExprId {
    let mut all = cond;
    for &conjunct in path {
        all = pool.and(all, conjunct).unwrap();
    }
    all
}

/// With a time limit: random cases now and then give Bitwuzla a query it takes far
/// longer on, which would hang the run instead of failing it.
fn solve(pool: &ExprPool, assertion: ExprId) -> Verdict {
    let script = print(pool, assertion).unwrap();
    Solver::default()
        .with_time_limit_ms(10_000)
        .check(pool, &script)
        .unwrap()
}

fn satisfies(pool: &ExprPool, model: &Model, path: &[ExprId], cond: ExprId) -> bool {
    let mut evaluator = Evaluator::new(pool, model);
    path.iter()
        .chain([&cond])
        .all(|&id| evaluator.eval(id) == Value::Bool(true))
}

fn assert_infeasible(pool: &ExprPool, path: &[ExprId], cond: ExprId) {
    match check(pool, path, &Model::new(), cond, Budget::default()) {
        Feasibility::Infeasible => {}
        other @ (Feasibility::Feasible(_) | Feasibility::Inconclusive) => {
            panic!("expected infeasible, got {other:?}")
        }
    }
}

fn feasible_model(pool: &ExprPool, path: &[ExprId], witness: &Model, cond: ExprId) -> Model {
    match check(pool, path, witness, cond, Budget::default()) {
        Feasibility::Feasible(model) => {
            assert!(satisfies(pool, &model, path, cond));
            model
        }
        other @ (Feasibility::Infeasible | Feasibility::Inconclusive) => {
            panic!("expected feasible, got {other:?}")
        }
    }
}

fn is_inconclusive(result: &Feasibility) -> bool {
    match result {
        Feasibility::Inconclusive => true,
        Feasibility::Infeasible | Feasibility::Feasible(_) => false,
    }
}

#[test]
fn a_constant_false_condition_is_infeasible() {
    let mut pool = ExprPool::new();
    let f = pool.bool_const(false);
    assert_infeasible(&pool, &[], f);
}

#[test]
fn contradictory_bounds_linked_to_the_condition_are_infeasible() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let five = pool.word(w(5));
    let ten = pool.word(w(10));
    let below = pool.ult(x, five).unwrap();
    let above = pool.ult(ten, x).unwrap();
    let cond = pool.eq(x, y).unwrap();
    assert_infeasible(&pool, &[below, above], cond);
}

fn assert_not_infeasible(pool: &ExprPool, path: &[ExprId], cond: ExprId) {
    let result = check(pool, path, &Model::new(), cond, Budget::default());
    assert!(!matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// `0 <=s x <=s 255`, as Uniswap's `tick` after `vm.assume`, leaves only `[0, 255]`: each
/// bound alone allows values of both signs, two unsigned ranges.
#[test]
fn signed_bounds_on_both_sides_bound_the_unsigned_value() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (zero, top) = (pool.word(U256::ZERO), pool.word(w(255)));
    let negative = pool.slt(x, zero).unwrap();
    let above = pool.slt(top, x).unwrap();
    let path = [pool.not(negative).unwrap(), pool.not(above).unwrap()];
    for (bit, possible) in [(128, true), (256, false), (1 << 40, false)] {
        let mask = pool.word(w(bit));
        let masked = pool.bin(BinOp::And, x, mask).unwrap();
        let clear = pool.eq(masked, zero).unwrap();
        let set = pool.not(clear).unwrap();
        if possible {
            assert_not_infeasible(&pool, &path, set);
        } else {
            assert_infeasible(&pool, &path, set);
        }
    }
}

/// `-20 <s x <s -10` leaves only negative values, whose high bits are all set: each
/// bound alone allows values of both signs.
#[test]
fn signed_bounds_below_zero_fix_the_high_bits() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (minus_ten, minus_twenty) = (pool.word(U256::MAX - w(9)), pool.word(U256::MAX - w(19)));
    let path = [
        pool.slt(x, minus_ten).unwrap(),
        pool.slt(minus_twenty, x).unwrap(),
    ];
    let zero = pool.word(U256::ZERO);
    for (bit, possible) in [(1u64, true), (1 << 40, false)] {
        let mask = pool.word(w(bit));
        let masked = pool.bin(BinOp::And, x, mask).unwrap();
        let clear = pool.eq(masked, zero).unwrap();
        if possible {
            assert_not_infeasible(&pool, &path, clear);
        } else {
            assert_infeasible(&pool, &path, clear);
        }
    }
}

#[test]
fn a_dispatched_selector_rules_out_every_other_selector() {
    let mut pool = ExprPool::new();
    let calldata = pool.var("calldata0", WORD).unwrap();
    let k = pool.word(w(224));
    let selector = pool.bin(BinOp::Shr, k, calldata).unwrap();
    let transfer = pool.word(w(0xa905_9cbb));
    let approve = pool.word(w(0x095e_a7b3));
    let is_transfer = pool.eq(selector, transfer).unwrap();
    let is_approve = pool.eq(selector, approve).unwrap();
    assert_infeasible(&pool, &[is_transfer], is_approve);
}

#[test]
fn a_selector_bounds_the_calldata_word() {
    // shr(224, x) == sel fixes the top 32 bits of x, so x < sel << 224 is impossible.
    let mut pool = ExprPool::new();
    let calldata = pool.var("calldata0", WORD).unwrap();
    let k = pool.word(w(224));
    let selector = pool.bin(BinOp::Shr, k, calldata).unwrap();
    let transfer = pool.word(w(0xa905_9cbb));
    let is_transfer = pool.eq(selector, transfer).unwrap();
    let floor = pool.word(w(0xa905_9cbb) << 224);
    let below = pool.ult(calldata, floor).unwrap();
    assert_infeasible(&pool, &[is_transfer], below);
}

#[test]
fn an_address_mask_bounds_the_result() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let mask = pool.word(address_mask());
    let masked = pool.bin(BinOp::And, y, mask).unwrap();
    let assigned = pool.eq(x, masked).unwrap();
    let too_big = pool.ult(mask, x).unwrap();
    assert_infeasible(&pool, &[assigned], too_big);
}

#[test]
fn bounded_operands_bound_their_sum() {
    let mut pool = ExprPool::new();
    let a = pool.var("a", WORD).unwrap();
    let b = pool.var("b", WORD).unwrap();
    let hundred = pool.word(w(100));
    let a_small = pool.ult(a, hundred).unwrap();
    let b_small = pool.ult(b, hundred).unwrap();
    let sum = pool.bin(BinOp::Add, a, b).unwrap();
    let thousand = pool.word(w(1000));
    let big = pool.ult(thousand, sum).unwrap();
    assert_infeasible(&pool, &[a_small, b_small], big);
}

#[test]
fn equal_arguments_give_equal_hashes() {
    let mut pool = ExprPool::new();
    let keccak = pool.declare_fun("keccak", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let hx = pool.apply(keccak, &[x]).unwrap();
    let hy = pool.apply(keccak, &[y]).unwrap();
    let same = pool.eq(x, y).unwrap();
    let hashes_equal = pool.eq(hx, hy).unwrap();
    let differ = pool.not(hashes_equal).unwrap();
    assert_infeasible(&pool, &[same], differ);
}

/// The bytes of a word, most significant first, as Keccak reads them.
fn word_bytes(pool: &mut ExprPool, word: ExprId) -> Vec<ExprId> {
    (0..32u16)
        .rev()
        .map(|byte| pool.extract(byte * 8 + 7, byte * 8, word).unwrap())
        .collect()
}

/// Repair alone, without stage 2B, which finds some of the same models.
const REPAIR_ONLY: Budget = Budget {
    repairs: 64,
    exact: false,
    sweeps: true,
};

/// An unknown function, such as a fork's unfetched slots, at a value the witness doesn't
/// give it: repair sets the table entry at the arguments' values, and the side is
/// feasible, so the path keeps a witness.
#[test]
fn repair_sets_an_unknown_functions_value() {
    let mut pool = ExprPool::new();
    let slots = pool.declare_fun("slots", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let read = pool.apply(slots, &[x]).unwrap();
    let one = pool.word(w(1));
    let cond = pool.eq(read, one).unwrap();
    let mut witness = Model::new();
    let Node::Var(var) = *pool.node(x) else {
        panic!("a variable")
    };
    witness.assign(&pool, var, Value::word(w(3))).unwrap();
    let Feasibility::Feasible(model) = check(&pool, &[], &witness, cond, REPAIR_ONLY) else {
        panic!("repair gives the read its value");
    };
    assert!(satisfies(&pool, &model, &[], cond));
}

/// A change to `x` moves `slots(keccak(x))` to new arguments, where the table has no
/// entry: the read keeps its value there, so the path's `slots(keccak(x)) > 4` still
/// holds and `x = 7` is a repair.
#[test]
fn repair_carries_an_unknown_functions_value_to_new_arguments() {
    let mut pool = ExprPool::new();
    let slots = pool.declare_fun("slots", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let input = word_bytes(&mut pool, x);
    let key = pool.keccak(&input).unwrap();
    let read = pool.apply(slots, &[key]).unwrap();
    let (four, seven) = (pool.word(w(4)), pool.word(w(7)));
    let path = [pool.ult(four, read).unwrap()];
    let cond = pool.eq(x, seven).unwrap();
    let Node::Var(var) = *pool.node(x) else {
        panic!("a variable")
    };
    let mut witness = Model::new();
    witness.assign(&pool, var, Value::word(w(3))).unwrap();
    let hashed = pool.keccak_bytes(&w(3).to_be_bytes::<32>());
    witness
        .define(&pool, slots, vec![Value::word(hashed)], Value::word(w(10)))
        .unwrap();
    let yes = pool.bool_const(true);
    assert!(satisfies(&pool, &witness, &path, yes));
    let Feasibility::Feasible(model) = check(&pool, &path, &witness, cond, REPAIR_ONLY) else {
        panic!("x = 7 with the read's value carried is a repair");
    };
    assert!(satisfies(&pool, &model, &path, cond));
}

#[test]
fn congruence_reaches_nested_applications() {
    let mut pool = ExprPool::new();
    let keccak = pool.declare_fun("keccak", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let hx = pool.apply(keccak, &[x]).unwrap();
    let hy = pool.apply(keccak, &[y]).unwrap();
    let hhx = pool.apply(keccak, &[hx]).unwrap();
    let hhy = pool.apply(keccak, &[hy]).unwrap();
    let same = pool.eq(x, y).unwrap();
    let hashes_equal = pool.eq(hhx, hhy).unwrap();
    let differ = pool.not(hashes_equal).unwrap();
    assert_infeasible(&pool, &[same], differ);
}

/// Solady's ERC721 transfer to oneself (corpus 10e378dc): `zero_extend(from) = zero_extend(to)`,
/// and each account's balance is read through a storage key `concat(account, seed)`, compared
/// with the keys the storage holds. The new balance can't equal one account's old balance and
/// differ from the other's. The closure reaches it only through the extensions' arguments, so
/// stage 1 refutes it, with stage 2B off.
#[test]
fn equal_extensions_have_equal_arguments() {
    let mut pool = ExprPool::new();
    let address = Sort::BitVec(Width::new(160).unwrap());
    let (from, to) = (
        pool.var("from", address).unwrap(),
        pool.var("to", address).unwrap(),
    );
    let new = pool.var("new", WORD).unwrap();
    let seed = pool
        .bv_const(w(0x0a5a_2e7a), Width::new(64).unwrap())
        .unwrap();
    let held = pool
        .bv_const(w(0x7a) << 64usize, Width::new(224).unwrap())
        .unwrap();
    let (one, zero) = (pool.word(w(1)), pool.word(w(0)));
    let mut balance = |account: ExprId| {
        let key = pool.concat(account, seed).unwrap();
        let is_held = pool.eq(key, held).unwrap();
        pool.ite(is_held, one, zero).unwrap()
    };
    let (from_balance, to_balance) = (balance(from), balance(to));
    let (wide_from, wide_to) = (
        pool.zero_extend(96, from).unwrap(),
        pool.zero_extend(96, to).unwrap(),
    );
    let path = [
        pool.eq(wide_from, wide_to).unwrap(),
        pool.eq(from_balance, new).unwrap(),
    ];
    let same = pool.eq(to_balance, new).unwrap();
    let differ = pool.not(same).unwrap();
    let stage_1 = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &path, &Model::new(), differ, stage_1);
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// `x = y` and `ite(x = c, 1, 0) ≠ ite(y = c, 1, 0)`, with `c` made between `x` and `y`, so the
/// pool orders the comparisons `x = c` and `c = y`: the closure must still see one comparison
/// (ERC721's balance keys, corpus 10e378dc).
#[test]
fn comparisons_in_either_order_are_congruent() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let c = pool.word(w(7));
    let y = pool.var("y", WORD).unwrap();
    let (one, zero) = (pool.word(w(1)), pool.word(w(0)));
    let mut flag = |v: ExprId| {
        let is = pool.eq(v, c).unwrap();
        pool.ite(is, one, zero).unwrap()
    };
    let (fx, fy) = (flag(x), flag(y));
    let path = [pool.eq(x, y).unwrap()];
    let same = pool.eq(fx, fy).unwrap();
    let differ = pool.not(same).unwrap();
    let stage_1 = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &path, &Model::new(), differ, stage_1);
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// `x = y` and `ite(x = y, a, b) ≠ a`: the condition is known true, so the `ite` is `a` (ERC721's
/// balance after a transfer to oneself, corpus 10e378dc).
#[test]
fn a_decided_condition_picks_its_branch() {
    let mut pool = ExprPool::new();
    let (x, y, a, b) = (
        pool.var("x", WORD).unwrap(),
        pool.var("y", WORD).unwrap(),
        pool.var("a", WORD).unwrap(),
        pool.var("b", WORD).unwrap(),
    );
    let equal = pool.eq(x, y).unwrap();
    let picked = pool.ite(equal, a, b).unwrap();
    let same = pool.eq(picked, a).unwrap();
    let differ = pool.not(same).unwrap();
    let stage_1 = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &[equal], &Model::new(), differ, stage_1);
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// `x = y` and `ite(f(x) = f(y), a, b) ≠ a`, where the closure decides the condition itself and
/// more nodes use it than use the TRUE class: the closure merges the TRUE class into the
/// condition's and must still re-sign the `ite` (ERC721, corpus 10e378dc, whose split into path
/// and condition decided it).
#[test]
fn a_condition_the_closure_decides_picks_its_branch() {
    let mut pool = ExprPool::new();
    let f = pool.declare_fun("f", vec![WORD], WORD).unwrap();
    let (x, y, a, b) = (
        pool.var("x", WORD).unwrap(),
        pool.var("y", WORD).unwrap(),
        pool.var("a", WORD).unwrap(),
        pool.var("b", WORD).unwrap(),
    );
    let (fx, fy) = (pool.apply(f, &[x]).unwrap(), pool.apply(f, &[y]).unwrap());
    let hashes_equal = pool.eq(fx, fy).unwrap();
    let picked = pool.ite(hashes_equal, a, b).unwrap();
    let mut others = Vec::new();
    for i in 0..4u64 {
        let k = pool.word(w(i));
        others.push(pool.ite(hashes_equal, k, b).unwrap());
    }
    let mut path = vec![pool.eq(x, y).unwrap()];
    for other in others {
        let above = pool.ult(a, other).unwrap();
        path.push(pool.not(above).unwrap());
    }
    let same = pool.eq(picked, a).unwrap();
    let differ = pool.not(same).unwrap();
    let stage_1 = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &path, &Model::new(), differ, stage_1);
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// Congruence that climbed one level of nesting per pass over every node cost depth
/// times nodes: 4.5 s in release at this depth. Incremental closure takes well under a
/// second even in debug.
#[test]
fn congruence_through_deep_nesting_takes_near_linear_time() {
    let mut pool = ExprPool::new();
    let keccak = pool.declare_fun("keccak", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (mut hx, mut hy) = (x, y);
    for _ in 0..4_000 {
        hx = pool.apply(keccak, &[hx]).unwrap();
        hy = pool.apply(keccak, &[hy]).unwrap();
    }
    let same = pool.eq(x, y).unwrap();
    let hashes_equal = pool.eq(hx, hy).unwrap();
    let differ = pool.not(hashes_equal).unwrap();
    let start = std::time::Instant::now();
    assert_infeasible(&pool, &[same], differ);
    let elapsed = start.elapsed();
    assert!(elapsed.as_secs() < 10, "depth 4,000 took {elapsed:?}");
}

/// Many congruence merges into one growing class, each bringing a parent: `g(y_i)` joins
/// `g(x)` for every `y_i == x`, and `h(g(y_i))` must follow. A merge that re-signed the
/// growing class's parents instead of the newcomer's is quadratic: 12.5 s in debug at
/// 4,000 merges, against 0.3 s.
#[test]
fn congruence_merges_into_a_large_class_take_near_linear_time() {
    let mut pool = ExprPool::new();
    let g = pool.declare_fun("g", vec![WORD], WORD).unwrap();
    let h = pool.declare_fun("h", vec![WORD], WORD).unwrap();
    let x = pool.var("x", WORD).unwrap();
    let gx = pool.apply(g, &[x]).unwrap();
    let hgx = pool.apply(h, &[gx]).unwrap();
    let max = pool.word(U256::MAX);
    let mut path = Vec::new();
    let mut last = hgx;
    for i in 0..8_000 {
        let y = pool.var(&format!("y{i}"), WORD).unwrap();
        path.push(pool.eq(x, y).unwrap());
        let gy = pool.apply(g, &[y]).unwrap();
        last = pool.apply(h, &[gy]).unwrap();
        // Puts every `h(g(y_i))` in the path, so each takes part in the closure.
        path.push(pool.ult(last, max).unwrap());
    }
    let equal = pool.eq(hgx, last).unwrap();
    let differ = pool.not(equal).unwrap();
    let start = std::time::Instant::now();
    assert_infeasible(&pool, &path, differ);
    let elapsed = start.elapsed();
    assert!(elapsed.as_secs() < 10, "8,000 merges took {elapsed:?}");
}

#[test]
fn a_masked_value_fixes_the_bits_under_the_mask() {
    // x & 3 == 2 says bit 0 of x is clear, which only working backwards from 2 shows.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(w(1));
    let two = pool.word(w(2));
    let three = pool.word(w(3));
    let low_two = pool.bin(BinOp::And, x, three).unwrap();
    let path = pool.eq(low_two, two).unwrap();
    let low_one = pool.bin(BinOp::And, x, one).unwrap();
    let cond = pool.eq(low_one, one).unwrap();
    assert_infeasible(&pool, &[path], cond);
}

#[test]
fn a_conjunction_that_holds_fixes_both_sides() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    let q = pool.var("q", Sort::Bool).unwrap();
    let both = pool.and(p, q).unwrap();
    let not_p = pool.not(p).unwrap();
    assert_infeasible(&pool, &[both], not_p);
}

/// `9 < x & 0xff`: contradicts `x < 10`, but only through the bound on `x`, which
/// evaluating the path can't recover; the bound has to come from splitting it.
fn low_byte_above_nine(pool: &mut ExprPool, x: ExprId) -> ExprId {
    let mask = pool.word(w(0xff));
    let low = pool.bin(BinOp::And, x, mask).unwrap();
    let nine = pool.word(w(9));
    pool.ult(nine, low).unwrap()
}

#[test]
fn bounds_inside_a_conjunction_that_holds_are_facts() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let p = pool.var("p", Sort::Bool).unwrap();
    let ten = pool.word(w(10));
    let below = pool.ult(x, ten).unwrap();
    let both = pool.and(below, p).unwrap();
    let cond = low_byte_above_nine(&mut pool, x);
    assert_infeasible(&pool, &[both], cond);
}

#[test]
fn bounds_inside_a_false_disjunction_are_facts() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let p = pool.var("p", Sort::Bool).unwrap();
    let nine = pool.word(w(9));
    let above = pool.ult(nine, x).unwrap();
    let either = pool.or(above, p).unwrap();
    let neither = pool.not(either).unwrap();
    let cond = low_byte_above_nine(&mut pool, x);
    assert_infeasible(&pool, &[neither], cond);
}

#[test]
fn a_false_conjunction_fixes_neither_side() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    let q = pool.var("q", Sort::Bool).unwrap();
    let both = pool.and(p, q).unwrap();
    let not_both = pool.not(both).unwrap();
    feasible_model(&pool, &[not_both], &Model::new(), p);
}

#[test]
fn a_false_disjunction_fixes_both_sides() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    let q = pool.var("q", Sort::Bool).unwrap();
    let either = pool.or(p, q).unwrap();
    let neither = pool.not(either).unwrap();
    assert_infeasible(&pool, &[neither], p);
}

#[test]
fn a_disjunction_that_holds_fixes_neither_side() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    let q = pool.var("q", Sort::Bool).unwrap();
    let either = pool.or(p, q).unwrap();
    let not_p = pool.not(p).unwrap();
    feasible_model(&pool, &[either], &Model::new(), not_p);
}

/// `term == value` on the path, with `cond` constraining another term of `x`, so only
/// working backwards from `value` links them.
fn backward(
    build: impl Fn(&mut ExprPool, ExprId) -> (ExprId, ExprId),
) -> (ExprPool, ExprId, ExprId) {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (path, cond) = build(&mut pool, x);
    (pool, path, cond)
}

fn low_byte_is(pool: &mut ExprPool, x: ExprId, byte: u64) -> ExprId {
    let mask = pool.word(w(0xff));
    let low = pool.bin(BinOp::And, x, mask).unwrap();
    let byte = pool.word(w(byte));
    pool.eq(low, byte).unwrap()
}

#[test]
fn a_subtraction_from_a_constant_inverts() {
    // 10 - x == 6 means x == 4.
    let sub_from = |pool: &mut ExprPool, x: ExprId, low: u64| {
        let ten = pool.word(w(10));
        let six = pool.word(w(6));
        let diff = pool.bin(BinOp::Sub, ten, x).unwrap();
        (pool.eq(diff, six).unwrap(), low_byte_is(pool, x, low))
    };
    let (pool, path, cond) = backward(|pool, x| sub_from(pool, x, 0x10));
    assert_infeasible(&pool, &[path], cond);
    let (pool, path, cond) = backward(|pool, x| sub_from(pool, x, 4));
    feasible_model(&pool, &[path], &Model::new(), cond);
}

#[test]
fn a_subtraction_of_a_constant_inverts() {
    // x - 3 == 7 means x == 10.
    let sub_const = |pool: &mut ExprPool, x: ExprId, low: u64| {
        let three = pool.word(w(3));
        let seven = pool.word(w(7));
        let diff = pool.bin(BinOp::Sub, x, three).unwrap();
        (pool.eq(diff, seven).unwrap(), low_byte_is(pool, x, low))
    };
    let (pool, path, cond) = backward(|pool, x| sub_const(pool, x, 0xfc));
    assert_infeasible(&pool, &[path], cond);
    let (pool, path, cond) = backward(|pool, x| sub_const(pool, x, 10));
    feasible_model(&pool, &[path], &Model::new(), cond);
}

#[test]
fn a_selector_fixes_the_top_bits_of_the_word() {
    // 0xa9059cbb has bit 7 set and bit 6 clear, so x has bit 231 set and bit 230 clear.
    let selector_and_bit = |pool: &mut ExprPool, x: ExprId, bit: usize, set: bool| {
        let k = pool.word(w(224));
        let selector = pool.bin(BinOp::Shr, k, x).unwrap();
        let transfer = pool.word(w(0xa905_9cbb));
        let path = pool.eq(selector, transfer).unwrap();
        let mask = pool.word(U256::from(1u8) << bit);
        let masked = pool.bin(BinOp::And, x, mask).unwrap();
        let value = pool.word(if set {
            U256::from(1u8) << bit
        } else {
            U256::ZERO
        });
        (path, pool.eq(masked, value).unwrap())
    };
    let (pool, path, cond) = backward(|pool, x| selector_and_bit(pool, x, 231, false));
    assert_infeasible(&pool, &[path], cond);
    let (pool, path, cond) = backward(|pool, x| selector_and_bit(pool, x, 230, true));
    assert_infeasible(&pool, &[path], cond);
    let (pool, path, cond) = backward(|pool, x| selector_and_bit(pool, x, 231, true));
    feasible_model(&pool, &[path], &Model::new(), cond);
}

#[test]
fn an_extracted_byte_fixes_those_bits_of_the_word() {
    // Bits 15..8 of x are 0xab, so bit 8 is set and bit 10 clear.
    let byte_and_bit = |pool: &mut ExprPool, x: ExprId, bit: usize, set: bool| {
        let field = pool.extract(15, 8, x).unwrap();
        let ab = pool.bv_const(w(0xab), Width::BYTE).unwrap();
        let path = pool.eq(field, ab).unwrap();
        let mask = pool.word(U256::from(1u8) << bit);
        let masked = pool.bin(BinOp::And, x, mask).unwrap();
        let value = pool.word(if set {
            U256::from(1u8) << bit
        } else {
            U256::ZERO
        });
        (path, pool.eq(masked, value).unwrap())
    };
    let (pool, path, cond) = backward(|pool, x| byte_and_bit(pool, x, 8, false));
    assert_infeasible(&pool, &[path], cond);
    let (pool, path, cond) = backward(|pool, x| byte_and_bit(pool, x, 10, true));
    assert_infeasible(&pool, &[path], cond);
    let (pool, path, cond) = backward(|pool, x| byte_and_bit(pool, x, 8, true));
    feasible_model(&pool, &[path], &Model::new(), cond);
}

/// `x & mask < bound` constrains a masked copy of `x`, so evaluating it only sees what the
/// path's facts already say about `x`'s bits.
fn masked_below(pool: &mut ExprPool, x: ExprId, mask: U256, bound: U256) -> ExprId {
    let mask = pool.word(mask);
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    let bound = pool.word(bound);
    pool.ult(masked, bound).unwrap()
}

#[test]
fn a_selector_bounds_a_masked_copy_of_the_word() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let k = pool.word(w(224));
    let selector = pool.bin(BinOp::Shr, k, x).unwrap();
    let transfer = pool.word(w(0xa905_9cbb));
    let path = pool.eq(selector, transfer).unwrap();
    let top = w(u64::from(u32::MAX)) << 224;
    let cond = masked_below(&mut pool, x, top, U256::from(1u8) << 224);
    assert_infeasible(&pool, &[path], cond);
}

#[test]
fn an_extracted_byte_bounds_a_masked_copy_of_the_word() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let field = pool.extract(15, 8, x).unwrap();
    let ab = pool.bv_const(w(0xab), Width::BYTE).unwrap();
    let path = pool.eq(field, ab).unwrap();
    let cond = masked_below(&mut pool, x, w(0xff00), w(0x100));
    assert_infeasible(&pool, &[path], cond);
    // 0xab has bit 2 clear, so bit 10 of x is clear and x & 0x400 is 0.
    let bit = pool.word(w(0x400));
    let masked = pool.bin(BinOp::And, x, bit).unwrap();
    let below = pool.word(w(0x3ff));
    let set = pool.ult(below, masked).unwrap();
    assert_infeasible(&pool, &[path], set);
}

#[test]
fn a_disequality_rules_out_equality() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let equal = pool.eq(x, y).unwrap();
    let differ = pool.not(equal).unwrap();
    assert_infeasible(&pool, &[differ], equal);
}

#[test]
fn known_low_bits_rule_out_odd_values() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(w(1));
    let low = pool.bin(BinOp::And, x, one).unwrap();
    let zero = pool.word(U256::ZERO);
    let even = pool.eq(low, zero).unwrap();
    let seven = pool.word(w(7));
    let is_seven = pool.eq(x, seven).unwrap();
    assert_infeasible(&pool, &[even], is_seven);
}

#[test]
fn known_bools_decide_an_equality_inside_a_disjunction() {
    // Facts don't split an Or that holds, so only evaluation sees that p == q is false.
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    let q = pool.var("q", Sort::Bool).unwrap();
    let r = pool.var("r", Sort::Bool).unwrap();
    let not_q = pool.not(q).unwrap();
    let not_r = pool.not(r).unwrap();
    let same = pool.eq(p, q).unwrap();
    let cond = pool.or(same, r).unwrap();
    assert_infeasible(&pool, &[p, not_q, not_r], cond);
}

#[test]
fn a_known_disequality_decides_an_equality_inside_a_disjunction() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let r = pool.var("r", Sort::Bool).unwrap();
    let same = pool.eq(x, y).unwrap();
    let differ = pool.not(same).unwrap();
    let not_r = pool.not(r).unwrap();
    let cond = pool.or(same, r).unwrap();
    assert_infeasible(&pool, &[differ, not_r], cond);
}

#[test]
fn a_disequality_says_nothing_about_other_pairs() {
    // x != z doesn't rule out x == y.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let r = pool.var("r", Sort::Bool).unwrap();
    let x_is_z = pool.eq(x, z).unwrap();
    let x_not_z = pool.not(x_is_z).unwrap();
    let not_r = pool.not(r).unwrap();
    let same = pool.eq(x, y).unwrap();
    let cond = pool.or(same, r).unwrap();
    feasible_model(&pool, &[x_not_z, not_r], &Model::new(), cond);
}

#[test]
fn a_bool_variable_is_not_assumed_true() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    let not_p = pool.not(p).unwrap();
    let mut witness = Model::new();
    let Node::Var(var) = *pool.node(p) else {
        unreachable!()
    };
    witness.assign(&pool, var, Value::Bool(true)).unwrap();
    feasible_model(&pool, &[], &witness, not_p);
}

#[test]
fn a_bare_bool_variable_can_be_the_condition() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", Sort::Bool).unwrap();
    feasible_model(&pool, &[], &Model::new(), p);
}

#[test]
fn a_witness_that_satisfies_the_condition_is_returned() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let five = pool.word(w(5));
    let below = pool.ult(x, five).unwrap();
    let mut witness = Model::new();
    let Node::Var(var) = *pool.node(x) else {
        unreachable!()
    };
    witness.assign(&pool, var, Value::word(w(3))).unwrap();
    let model = feasible_model(&pool, &[], &witness, below);
    assert_eq!(model.var(var), Some(&Value::word(w(3))));
}

#[test]
fn repair_hits_an_equality_target() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let target = pool.word(w(0x1234));
    let cond = pool.eq(x, target).unwrap();
    feasible_model(&pool, &[], &Model::new(), cond);
}

#[test]
fn repair_inverts_a_selector_shift() {
    let mut pool = ExprPool::new();
    let calldata = pool.var("calldata0", WORD).unwrap();
    let k = pool.word(w(224));
    let selector = pool.bin(BinOp::Shr, k, calldata).unwrap();
    let transfer = pool.word(w(0xa905_9cbb));
    let cond = pool.eq(selector, transfer).unwrap();
    feasible_model(&pool, &[], &Model::new(), cond);
}

const CALLDATA: Sort = Sort::Array {
    index: Width::WORD,
    value: Width::BYTE,
};

/// The word at `offset` of calldata `bytes` of size `size`, read as the engine reads it:
/// each byte is `ite(i < size, bytes[i], 0)`, concatenated most significant first.
fn calldata_word(pool: &mut ExprPool, bytes: ExprId, size: ExprId, offset: u64) -> ExprId {
    let zero = pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
    let mut word = None;
    for i in offset..offset + 32 {
        let index = pool.word(w(i));
        let in_range = pool.ult(index, size).unwrap();
        let read = pool.select(bytes, index).unwrap();
        let byte = pool.ite(in_range, read, zero).unwrap();
        word = Some(match word {
            None => byte,
            Some(high) => pool.concat(high, byte).unwrap(),
        });
    }
    word.unwrap()
}

fn var_of(pool: &ExprPool, id: ExprId) -> ouroboros_expr::VarId {
    let Node::Var(var) = *pool.node(id) else {
        unreachable!()
    };
    var
}

#[test]
fn repair_changes_the_calldata_bytes_a_selector_is_read_from() {
    let mut pool = ExprPool::new();
    let bytes = pool.var("calldata", CALLDATA).unwrap();
    let size = pool.var("calldatasize", WORD).unwrap();
    let word = calldata_word(&mut pool, bytes, size, 0);
    let k = pool.word(w(224));
    let selector = pool.bin(BinOp::Shr, k, word).unwrap();
    let transfer = pool.word(w(0xa905_9cbb));
    let cond = pool.eq(selector, transfer).unwrap();
    let mut witness = Model::new();
    witness
        .assign(&pool, var_of(&pool, size), Value::word(w(36)))
        .unwrap();
    let model = feasible_model(&pool, &[], &witness, cond);
    assert_eq!(model.var(var_of(&pool, size)), Some(&Value::word(w(36))));
}

#[test]
fn repair_widens_the_calldata_before_changing_bytes_past_its_size() {
    // With a size of 0 every byte reads the constant 0, so no byte can change alone: a new
    // size first, then the bytes, solved for under it. Stage 2B would pick a size too, so it
    // is off.
    let mut pool = ExprPool::new();
    let bytes = pool.var("calldata", CALLDATA).unwrap();
    let size = pool.var("calldatasize", WORD).unwrap();
    let word = calldata_word(&mut pool, bytes, size, 0);
    let k = pool.word(w(224));
    let selector = pool.bin(BinOp::Shr, k, word).unwrap();
    let transfer = pool.word(w(0xa905_9cbb));
    let cond = pool.eq(selector, transfer).unwrap();
    let Feasibility::Feasible(model) = check(&pool, &[], &Model::new(), cond, STAGE_1) else {
        panic!("expected a repaired model");
    };
    assert!(satisfies(&pool, &model, &[], cond));
    let Some(Value::Bv { value, width: _ }) = model.var(var_of(&pool, size)) else {
        panic!("no size in {model:?}");
    };
    assert!(*value >= w(4), "{value}");
}

#[test]
fn repair_keeps_a_constant_half_that_matches() {
    let mut pool = ExprPool::new();
    let bytes = pool.var("calldata", CALLDATA).unwrap();
    let high = pool.bv_const(w(0xab), Width::BYTE).unwrap();
    let index = pool.word(w(0));
    let low = pool.select(bytes, index).unwrap();
    let both = pool.concat(high, low).unwrap();
    let wide = pool.zero_extend(256 - 16, both).unwrap();
    let target = pool.word(w(0xab12));
    let cond = pool.eq(wide, target).unwrap();
    feasible_model(&pool, &[], &Model::new(), cond);
}

#[test]
fn repair_cant_change_a_constant_half() {
    let mut pool = ExprPool::new();
    let bytes = pool.var("calldata", CALLDATA).unwrap();
    let high = pool.bv_const(w(0xab), Width::BYTE).unwrap();
    let index = pool.word(w(0));
    let low = pool.select(bytes, index).unwrap();
    let both = pool.concat(high, low).unwrap();
    let wide = pool.zero_extend(256 - 16, both).unwrap();
    let target = pool.word(w(0xcd12));
    let cond = pool.eq(wide, target).unwrap();
    match check(&pool, &[], &Model::new(), cond, Budget::default()) {
        Feasibility::Infeasible | Feasibility::Inconclusive => {}
        Feasibility::Feasible(model) => panic!("0xab00 | byte is never 0xcd12: {model:?}"),
    }
}

#[test]
fn repair_inverts_masks_and_offsets() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mask = pool.word(address_mask());
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    let four = pool.word(w(4));
    let shifted = pool.bin(BinOp::Add, masked, four).unwrap();
    let target = pool.word(w(0xdead));
    let cond = pool.eq(shifted, target).unwrap();
    feasible_model(&pool, &[], &Model::new(), cond);
}

#[test]
fn repair_fixes_one_variable_at_a_time() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let one = pool.word(w(1));
    let two = pool.word(w(2));
    let x_one = pool.eq(x, one).unwrap();
    let y_two = pool.eq(y, two).unwrap();
    let cond = pool.and(x_one, y_two).unwrap();
    feasible_model(&pool, &[], &Model::new(), cond);
}

#[test]
fn repair_keeps_the_path_true() {
    // The witness has x = 0; the path needs x > 10 and the condition x < 20.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let ten = pool.word(w(10));
    let twenty = pool.word(w(20));
    let above = pool.ult(ten, x).unwrap();
    let below = pool.ult(x, twenty).unwrap();
    feasible_model(&pool, &[above], &Model::new(), below);
}

#[test]
fn repair_respects_its_budget() {
    // Two words with nothing bounding them, so enumeration doesn't apply either, and stage 2B,
    // which would solve the sum, is off.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let sum = pool.bin(BinOp::Add, x, y).unwrap();
    let target = pool.word(w(0x1234));
    let cond = pool.eq(sum, target).unwrap();
    let result = check(
        &pool,
        &[],
        &Model::new(),
        cond,
        Budget {
            repairs: 0,
            ..STAGE_1
        },
    );
    assert!(is_inconclusive(&result), "{result:?}");
}

#[test]
fn a_witness_that_breaks_unrelated_constraints_gives_no_model() {
    // y + z == 5 shares nothing with the condition, and the witness has y = z = 0, so a
    // repaired x would not give a model of the whole path. Unbounded, y and z are too many
    // values to enumerate. Stage 2B, off here, would solve the whole path instead
    // (`with_a_broken_witness_stage_2b_solves_the_whole_path`).
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let five = pool.word(w(5));
    let three = pool.word(w(3));
    let sum = pool.bin(BinOp::Add, y, z).unwrap();
    let y_five = pool.eq(sum, five).unwrap();
    let cond = pool.eq(x, three).unwrap();
    let result = check(&pool, &[y_five], &Model::new(), cond, STAGE_1);
    assert!(is_inconclusive(&result), "{result:?}");
}

#[test]
fn constraints_on_other_variables_still_count_when_they_are_linked() {
    // y == 5 and x == y: the condition x == 3 is infeasible through y.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let five = pool.word(w(5));
    let three = pool.word(w(3));
    let y_five = pool.eq(y, five).unwrap();
    let linked = pool.eq(x, y).unwrap();
    let cond = pool.eq(x, three).unwrap();
    assert_infeasible(&pool, &[y_five, linked], cond);
}

// ---- The cases halmos's quick branch check couldn't refute (halmos PR 574) ----

/// `x == 0` against `x <s 0`: halmos's `x >= 0` on a bitvector is signed.
#[test]
fn zero_is_not_negative() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(x, zero).unwrap();
    let negative = pool.slt(x, zero).unwrap();
    assert_infeasible(&pool, &[is_zero], negative);
    let below_zero = pool.ult(x, zero).unwrap();
    assert_infeasible(&pool, &[is_zero], below_zero);
}

/// `x == 2` and `map[2] == 1` against `map[x] == 0`: congruence through a select.
#[test]
fn equal_indices_read_equal_values() {
    let mut pool = ExprPool::new();
    let map = (pool.var(
        "map",
        Sort::Array {
            index: Width::WORD,
            value: Width::WORD,
        },
    ))
    .unwrap();
    let x = pool.var("x", WORD).unwrap();
    let (zero, one, two) = (pool.word(w(0)), pool.word(w(1)), pool.word(w(2)));
    let x_two = pool.eq(x, two).unwrap();
    let at_two = pool.select(map, two).unwrap();
    let at_two_one = pool.eq(at_two, one).unwrap();
    let at_x = pool.select(map, x).unwrap();
    let cond = pool.eq(at_x, zero).unwrap();
    assert_infeasible(&pool, &[x_two, at_two_one], cond);
    assert_infeasible(&pool, &[at_two_one, x_two], cond);
}

/// A nonzero 32-bit `x` whose bits 0 to 30 are all clear has bit 31 set.
#[test]
fn a_nonzero_value_with_its_low_bits_clear_has_its_top_bit_set() {
    let mut pool = ExprPool::new();
    let x = pool
        .var("x", Sort::BitVec(Width::new(32).unwrap()))
        .unwrap();
    let bit = Width::new(1).unwrap();
    let clear = pool.bv_const(U256::ZERO, bit).unwrap();
    let zero = pool.bv_const(U256::ZERO, Width::new(32).unwrap()).unwrap();
    let is_zero = pool.eq(x, zero).unwrap();
    let mut path = vec![pool.not(is_zero).unwrap()];
    for i in 0..=30 {
        let low = pool.extract(i, i, x).unwrap();
        path.push(pool.eq(low, clear).unwrap());
    }
    let top = pool.extract(31, 31, x).unwrap();
    let cond = pool.eq(top, clear).unwrap();
    assert_infeasible(&pool, &path, cond);
}

// ---- Repair through invertible operators ----

#[derive(Clone, Debug)]
enum Invertible {
    Add(U256),
    SubFrom(U256),
    SubConst(U256),
    Xor(U256),
    And(U256),
    Or(U256),
    Not,
    Shr(u8),
    Shl(u8),
    Address,
    LowByte,
    SecondByte,
}

/// Operators with an exact inverse: every target has exactly one preimage.
fn bijective() -> impl Strategy<Value = Invertible> {
    let k = || any::<[u64; 4]>().prop_map(U256::from_limbs);
    prop_oneof![
        k().prop_map(Invertible::Add),
        k().prop_map(Invertible::SubFrom),
        k().prop_map(Invertible::SubConst),
        k().prop_map(Invertible::Xor),
        Just(Invertible::Not),
    ]
}

/// Operators that drop bits; repair keeps the witness's value in the dropped ones.
fn lossy() -> impl Strategy<Value = Invertible> {
    let k = || any::<[u64; 4]>().prop_map(U256::from_limbs);
    prop_oneof![
        k().prop_map(Invertible::And),
        k().prop_map(Invertible::Or),
        any::<u8>().prop_map(Invertible::Shr),
        any::<u8>().prop_map(Invertible::Shl),
        Just(Invertible::Address),
        Just(Invertible::LowByte),
        Just(Invertible::SecondByte),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// `f(x) == f(v)` always has a solution, and repair finds one from any witness when
    /// the operators that drop bits are applied last. With one inside an addition, the
    /// witness's dropped bits can carry into bits an inner operator needs, so one pass of
    /// inversion may miss.
    #[test]
    fn repair_inverts_chains_of_invertible_operators(
        inner in prop::collection::vec(bijective(), 0..3),
        outer in prop::collection::vec(lossy(), 0..3),
        v in any::<[u64; 4]>().prop_map(U256::from_limbs),
        start in any::<[u64; 4]>().prop_map(U256::from_limbs),
    ) {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let mut term = x;
        for op in inner.iter().chain(&outer) {
            term = match op {
                Invertible::Add(k) => { let k = pool.word(*k); pool.bin(BinOp::Add, term, k).unwrap() }
                Invertible::SubFrom(k) => { let k = pool.word(*k); pool.bin(BinOp::Sub, k, term).unwrap() }
                Invertible::SubConst(k) => { let k = pool.word(*k); pool.bin(BinOp::Sub, term, k).unwrap() }
                Invertible::Xor(k) => { let k = pool.word(*k); pool.bin(BinOp::Xor, term, k).unwrap() }
                Invertible::And(k) => { let k = pool.word(*k); pool.bin(BinOp::And, term, k).unwrap() }
                Invertible::Or(k) => { let k = pool.word(*k); pool.bin(BinOp::Or, term, k).unwrap() }
                Invertible::Not => pool.bv_not(term).unwrap(),
                Invertible::Shr(s) => { let s = pool.word(U256::from(*s)); pool.bin(BinOp::Shr, s, term).unwrap() }
                Invertible::Shl(s) => { let s = pool.word(U256::from(*s)); pool.bin(BinOp::Shl, s, term).unwrap() }
                Invertible::Address => { let low = pool.extract(159, 0, term).unwrap(); pool.zero_extend(96, low).unwrap() }
                Invertible::LowByte => { let low = pool.extract(7, 0, term).unwrap(); pool.zero_extend(248, low).unwrap() }
                Invertible::SecondByte => { let byte = pool.extract(15, 8, term).unwrap(); pool.zero_extend(248, byte).unwrap() }
            };
        }
        let Node::Var(var) = *pool.node(x) else { unreachable!() };
        let mut at_v = Model::new();
        at_v.assign(&pool, var, Value::word(v)).unwrap();
        let Value::Bv { value: target, width: _ } = eval(&pool, &at_v, term) else { unreachable!() };
        let target = pool.word(target);
        let cond = pool.eq(term, target).unwrap();
        let mut witness = Model::new();
        witness.assign(&pool, var, Value::word(start)).unwrap();
        match check(&pool, &[], &witness, cond, Budget::default()) {
            Feasibility::Feasible(model) => prop_assert!(satisfies(&pool, &model, &[], cond)),
            other @ (Feasibility::Infeasible | Feasibility::Inconclusive) => {
                return Err(TestCaseError::fail(format!("{other:?}")));
            }
        }
    }
}

// ---- Random EVM-like paths ----

const VARS: usize = 4;

#[derive(Clone, Debug)]
enum Step {
    Bin(BinOp, usize, usize),
    BinConst(BinOp, usize, U256),
    ConstBin(BinOp, U256, usize),
    Not(usize),
    Address(usize),
    LowByte(usize),
    Hash(usize),
    Ite(Cmp, usize, usize),
}

#[derive(Clone, Debug)]
enum Rhs {
    Term(usize),
    Const(U256),
}

#[derive(Clone, Debug)]
enum CmpKind {
    Eq,
    Ult,
    Slt,
}

#[derive(Clone, Debug)]
struct Cmp {
    kind: CmpKind,
    lhs: usize,
    rhs: Rhs,
    flip: bool,
}

#[derive(Clone, Debug)]
enum CondChoice {
    Fresh(Cmp),
    NegatePath(usize),
    RepeatPath(usize),
    /// `term == value(term) + delta` under the witness.
    NearWitness(usize, u8),
}

#[derive(Clone, Debug)]
struct Case {
    steps: Vec<Step>,
    path: Vec<Cmp>,
    /// Terms the path fixes to their value under the witness, as `term == value`.
    pins: Vec<usize>,
    cond: CondChoice,
    witness: [U256; VARS],
}

fn constant() -> impl Strategy<Value = U256> {
    prop_oneof![
        prop::sample::select(vec![
            U256::ZERO,
            w(1),
            w(2),
            w(31),
            w(32),
            w(0xff),
            w(224),
            w(0xa905_9cbb),
            address_mask(),
            U256::from(1u8) << 255,
            (U256::from(1u8) << 255) - w(1),
            U256::MAX,
        ]),
        (0u64..1000).prop_map(w),
    ]
}

fn word() -> impl Strategy<Value = U256> {
    prop_oneof![
        constant(),
        any::<[u64; 4]>().prop_map(U256::from_limbs),
        (0u64..1u64 << 32).prop_map(|sel| w(sel) << 224),
    ]
}

fn op() -> impl Strategy<Value = BinOp> {
    prop::sample::select(vec![
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::And,
        BinOp::Or,
        BinOp::Xor,
        BinOp::Div,
        BinOp::Mod,
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Exp,
    ])
}

fn cmp() -> impl Strategy<Value = Cmp> {
    (
        prop_oneof![Just(CmpKind::Eq), Just(CmpKind::Ult), Just(CmpKind::Slt)],
        any::<usize>(),
        prop_oneof![
            any::<usize>().prop_map(Rhs::Term),
            constant().prop_map(Rhs::Const)
        ],
        any::<bool>(),
    )
        .prop_map(|(kind, lhs, rhs, flip)| Cmp {
            kind,
            lhs,
            rhs,
            flip,
        })
}

fn step() -> impl Strategy<Value = Step> {
    let i = any::<usize>;
    prop_oneof![
        (op(), i(), i()).prop_map(|(o, a, b)| Step::Bin(o, a, b)),
        (op(), i(), constant()).prop_map(|(o, a, k)| Step::BinConst(o, a, k)),
        (op(), constant(), i()).prop_map(|(o, k, b)| Step::ConstBin(o, k, b)),
        i().prop_map(Step::Not),
        i().prop_map(Step::Address),
        i().prop_map(Step::LowByte),
        i().prop_map(Step::Hash),
        (cmp(), i(), i()).prop_map(|(c, a, b)| Step::Ite(c, a, b)),
    ]
}

fn case() -> impl Strategy<Value = Case> {
    (
        prop::collection::vec(step(), 0..8),
        prop::collection::vec(cmp(), 0..6),
        prop::collection::vec(any::<usize>(), 0..3),
        prop_oneof![
            cmp().prop_map(CondChoice::Fresh),
            any::<usize>().prop_map(CondChoice::NegatePath),
            any::<usize>().prop_map(CondChoice::RepeatPath),
            (any::<usize>(), 0u8..3).prop_map(|(t, d)| CondChoice::NearWitness(t, d)),
        ],
        prop::array::uniform4(word()),
    )
        .prop_map(|(steps, path, pins, cond, witness)| Case {
            steps,
            path,
            pins,
            cond,
            witness,
        })
}

struct Built {
    pool: ExprPool,
    path: Vec<ExprId>,
    cond: ExprId,
    witness: Model,
}

fn build_cmp(pool: &mut ExprPool, terms: &[ExprId], cmp: &Cmp) -> ExprId {
    let lhs = terms[cmp.lhs % terms.len()];
    let rhs = match cmp.rhs {
        Rhs::Term(i) => terms[i % terms.len()],
        Rhs::Const(k) => pool.word(k),
    };
    let (lhs, rhs) = if cmp.flip { (rhs, lhs) } else { (lhs, rhs) };
    match cmp.kind {
        CmpKind::Eq => pool.eq(lhs, rhs).unwrap(),
        CmpKind::Ult => pool.ult(lhs, rhs).unwrap(),
        CmpKind::Slt => pool.slt(lhs, rhs).unwrap(),
    }
}

fn build(case: &Case) -> Built {
    let mut pool = ExprPool::new();
    let keccak = pool.declare_fun("keccak", vec![WORD], WORD).unwrap();
    let mut witness = Model::new();
    let mut terms = Vec::new();
    for (i, value) in case.witness.iter().enumerate() {
        let x = pool.var(&format!("x{i}"), WORD).unwrap();
        let Node::Var(var) = *pool.node(x) else {
            unreachable!()
        };
        witness.assign(&pool, var, Value::word(*value)).unwrap();
        terms.push(x);
    }
    let pick = |terms: &[ExprId], i: usize| terms[i % terms.len()];
    for step in &case.steps {
        let term = match step {
            Step::Bin(op, a, b) => pool.bin(*op, pick(&terms, *a), pick(&terms, *b)).unwrap(),
            Step::BinConst(op, a, k) => {
                let k = pool.word(*k);
                pool.bin(*op, pick(&terms, *a), k).unwrap()
            }
            Step::ConstBin(op, k, b) => {
                let k = pool.word(*k);
                pool.bin(*op, k, pick(&terms, *b)).unwrap()
            }
            Step::Not(a) => pool.bv_not(pick(&terms, *a)).unwrap(),
            Step::Address(a) => {
                let low = pool.extract(159, 0, pick(&terms, *a)).unwrap();
                pool.zero_extend(96, low).unwrap()
            }
            Step::LowByte(a) => {
                let low = pool.extract(7, 0, pick(&terms, *a)).unwrap();
                pool.zero_extend(248, low).unwrap()
            }
            Step::Hash(a) => pool.apply(keccak, &[pick(&terms, *a)]).unwrap(),
            Step::Ite(c, a, b) => {
                let c = build_cmp(&mut pool, &terms, c);
                pool.ite(c, pick(&terms, *a), pick(&terms, *b)).unwrap()
            }
        };
        terms.push(term);
    }
    // Keep each path comparison in whichever polarity the witness satisfies.
    let mut path = Vec::new();
    for cmp in &case.path {
        let c = build_cmp(&mut pool, &terms, cmp);
        let c = if eval(&pool, &witness, c) == Value::Bool(true) {
            c
        } else {
            pool.not(c).unwrap()
        };
        path.push(c);
    }
    for &pin in &case.pins {
        let term = pick(&terms, pin);
        let value = eval(&pool, &witness, term);
        let Value::Bv { value, width: _ } = value else {
            unreachable!()
        };
        let value = pool.word(value);
        path.push(pool.eq(term, value).unwrap());
    }
    let fresh = |pool: &mut ExprPool| {
        let zero = pool.word(U256::ZERO);
        pool.eq(terms[0], zero).unwrap()
    };
    let cond = match &case.cond {
        CondChoice::Fresh(cmp) => build_cmp(&mut pool, &terms, cmp),
        CondChoice::NegatePath(i) if !path.is_empty() => pool.not(path[i % path.len()]).unwrap(),
        CondChoice::RepeatPath(i) if !path.is_empty() => path[i % path.len()],
        CondChoice::NegatePath(_) | CondChoice::RepeatPath(_) => fresh(&mut pool),
        CondChoice::NearWitness(t, delta) => {
            let term = pick(&terms, *t);
            let Value::Bv { value, width: _ } = eval(&pool, &witness, term) else {
                unreachable!()
            };
            let near = pool.word(value.wrapping_add(U256::from(*delta)));
            pool.eq(term, near).unwrap()
        }
    };
    Built {
        pool,
        path,
        cond,
        witness,
    }
}

#[derive(Default, Debug)]
struct Tally {
    cases: u32,
    unsat: u32,
    caught: u32,
    sat_witness_fails: u32,
    repaired: u32,
    /// `Infeasible` claims Bitwuzla decided neither way within the time limit.
    undecided: u32,
    /// Stage 2B's queries and Unsat answers.
    exact: u64,
    exact_unsat: u64,
}

/// Saves a query Bitwuzla gave up on under the target directory, to look at later: a
/// slow encoding here could slow final queries too.
fn save_undecided(text: &str) -> std::path::PathBuf {
    let mut hasher = std::hash::DefaultHasher::new();
    text.hash(&mut hasher);
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("undecided");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{:016x}.smt2", hasher.finish()));
    std::fs::write(&path, text).unwrap();
    path
}

/// Checks one case against Bitwuzla and records how precise the checker was.
fn run(case: &Case, budget: Budget, tally: &mut Tally) -> Result<(), TestCaseError> {
    let Built {
        mut pool,
        path,
        cond,
        witness,
    } = build(case);
    let mut stage2 = Stage2::default();
    let result = check_counting(&pool, &path, &witness, cond, budget, &mut stage2);
    tally.exact += stage2.exact;
    tally.exact_unsat += stage2.exact_unsat;
    let all = conjunction(&mut pool, &path, cond);
    let verdict = solve(&pool, all);
    tally.cases += 1;
    let unsat = match verdict {
        Verdict::Unsat => true,
        Verdict::Sat(_) | Verdict::SatAbstracted(_) | Verdict::Unknown { reason: _ } => false,
    };
    tally.unsat += u32::from(unsat);
    let witness_works = satisfies(&pool, &witness, &path, cond);
    match &result {
        Feasibility::Infeasible => {
            tally.caught += 1;
            match verdict {
                Verdict::Unsat => {}
                Verdict::SatAbstracted(_) if print(&pool, all).unwrap().uses_exp() => {}
                // Neither confirmed nor refuted within the time limit.
                Verdict::Unknown { reason } => {
                    tally.undecided += 1;
                    let saved = save_undecided(print(&pool, all).unwrap().text());
                    // A failure to write the note doesn't change the test's outcome.
                    let _ = writeln!(
                        std::io::stderr(),
                        "Bitwuzla gave up ({reason}) on {}",
                        saved.display()
                    );
                }
                other @ (Verdict::Sat(_) | Verdict::SatAbstracted(_)) => {
                    return Err(TestCaseError::fail(format!(
                        "claimed infeasible, Bitwuzla says {other:?}"
                    )));
                }
            }
        }
        Feasibility::Feasible(model) => {
            prop_assert!(
                satisfies(&pool, model, &path, cond),
                "model fails: {model:?}"
            );
            if !witness_works {
                tally.repaired += 1;
            }
        }
        Feasibility::Inconclusive => {}
    }
    if !unsat && !witness_works {
        tally.sat_witness_fails += 1;
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn infeasible_means_unsat_and_models_replay(case in case()) {
        run(&case, Budget::default(), &mut Tally::default())?;
    }
}

/// How much stage 1 and stage 2B decide on a fixed sample, so changes to them show up as
/// numbers. Measured 2026-10-24: 331 of 347 Unsat cases caught, and 223 of 262 satisfiable
/// cases whose witness fails the condition repaired. Stage 2B ran on 11 sides and refuted
/// none: the sample's products are rare. The floors sit a little below.
#[test]
fn precision_on_a_fixed_sample() {
    let tally = fixed_sample(Budget::default());
    assert!(tally.caught * 100 >= tally.unsat * 90, "{tally:?}");
    assert!(
        tally.repaired * 100 >= tally.sat_witness_fails * 80,
        "{tally:?}"
    );
}

/// Stage 2B decides at least what stage 1 and enumeration do on the same sample.
#[test]
fn stage_2b_decides_at_least_what_stage_1_does() {
    let without = fixed_sample(STAGE_1);
    let with = fixed_sample(Budget::default());
    assert!(with.caught >= without.caught, "{without:?} {with:?}");
    assert!(with.repaired >= without.repaired, "{without:?} {with:?}");
}

/// Stage 1 and enumeration alone.
const STAGE_1: Budget = Budget {
    repairs: 64,
    exact: false,
    sweeps: true,
};

/// Runs the checker with `budget` on 1000 cases from a fixed seed.
fn fixed_sample(budget: Budget) -> Tally {
    let mut runner = TestRunner::new_with_rng(
        Config {
            cases: 1000,
            failure_persistence: None,
            ..Config::default()
        },
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let mut tally = Tally::default();
    let strategy = case();
    for _ in 0..1000 {
        let case = strategy.new_tree(&mut runner).unwrap().current();
        run(&case, budget, &mut tally).unwrap();
    }
    println!("{budget:?}: {tally:?}");
    // A Bitwuzla that gave up on most claims would leave them unchecked and the floors
    // met (as hevm #1159): most `Infeasible` claims must be confirmed.
    assert!(tally.undecided * 2 <= tally.caught, "{tally:?}");
    tally
}

/// 400 reads of one 4,000-store chain. Each conjunct reaches the whole chain, so walking
/// or evaluating it once per conjunct costs 400 times as much: 2.68 s in release before
/// the walks were shared, and well under a second after even in debug.
#[test]
fn long_paths_over_one_store_chain_check_in_near_linear_time() {
    let mut pool = ExprPool::new();
    let mem_sort = Sort::Array {
        index: Width::WORD,
        value: Width::BYTE,
    };
    let mut mem = pool.var("mem", mem_sort).unwrap();
    let one = pool.bv_const(w(1), Width::BYTE).unwrap();
    for i in 0..4_000 {
        let index = pool.word(w(i));
        mem = pool.store(mem, index, one).unwrap();
    }
    let x = pool.var("x", WORD).unwrap();
    let mut path = Vec::new();
    for i in 0..400 {
        let offset = pool.word(w(i));
        let index = pool.bin(BinOp::Add, x, offset).unwrap();
        let read = pool.select(mem, index).unwrap();
        path.push(pool.eq(read, one).unwrap());
    }
    let ten = pool.word(w(10));
    let cond = pool.ult(x, ten).unwrap();
    let start = std::time::Instant::now();
    let model = feasible_model(&pool, &path, &Model::new(), cond);
    let elapsed = start.elapsed();
    assert!(satisfies(&pool, &model, &path, cond));
    assert!(elapsed.as_secs() < 10, "400 conjuncts took {elapsed:?}");
}

fn witness_of(pool: &ExprPool, values: &[(ExprId, u64)]) -> Model {
    let mut model = Model::new();
    for &(id, value) in values {
        model
            .assign(pool, var_of(pool, id), Value::word(w(value)))
            .unwrap();
    }
    model
}

#[test]
fn repair_tries_one_above_a_comparison_bound() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let below = pool.ult(x, z).unwrap();
    let above = pool.ult(y, x).unwrap();
    let witness = witness_of(&pool, &[(y, 100), (z, 102)]);
    let model = feasible_model(&pool, &[below], &witness, above);
    assert_eq!(eval(&pool, &model, x), Value::word(w(101)));
}

#[test]
fn repair_tries_one_below_a_comparison_bound() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let above = pool.ult(z, x).unwrap();
    let below = pool.ult(x, y).unwrap();
    let witness = witness_of(&pool, &[(x, 200), (y, 100), (z, 98)]);
    let model = feasible_model(&pool, &[above], &witness, below);
    assert_eq!(eval(&pool, &model, x), Value::word(w(99)));
}

#[test]
fn repair_tries_the_constants_a_condition_mentions() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let seven = pool.word(w(7));
    let three = pool.word(w(3));
    let rem = pool.bin(BinOp::Mod, x, seven).unwrap();
    let cond = pool.eq(rem, three).unwrap();
    feasible_model(&pool, &[], &Model::new(), cond);
}

#[test]
fn repair_inverts_to_the_largest_value_of_a_width() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::BYTE)).unwrap();
    let one = pool.bv_const(w(1), Width::BYTE).unwrap();
    let zero = pool.bv_const(w(0), Width::BYTE).unwrap();
    let sum = pool.bin(BinOp::Add, x, one).unwrap();
    let cond = pool.eq(sum, zero).unwrap();
    let model = feasible_model(&pool, &[], &Model::new(), cond);
    assert_eq!(
        eval(&pool, &model, x),
        Value::Bv {
            value: w(0xff),
            width: Width::BYTE
        }
    );
}

#[test]
fn repair_sets_a_variable_read_twice_to_one_value() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::BYTE)).unwrap();
    let both = pool.concat(x, x).unwrap();
    let target = pool.bv_const(w(0x0505), Width::new(16).unwrap()).unwrap();
    let cond = pool.eq(both, target).unwrap();
    let model = feasible_model(&pool, &[], &Model::new(), cond);
    assert_eq!(
        eval(&pool, &model, x),
        Value::Bv {
            value: w(5),
            width: Width::BYTE
        }
    );
}

/// `x * 6 = target` with `x` and `y` in `(1, 2^32)`, so the product can't wrap, as a path's
/// bounds and a condition, and a witness that satisfies the bounds. The factor is a constant
/// because Z3 is given a product of two unknowns as an uninterpreted function, and even
/// because repair divides by an odd one.
fn sixes(pool: &mut ExprPool, target: u64) -> (Vec<ExprId>, ExprId, Model) {
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (one, bound) = (pool.word(w(1)), pool.word(w(1 << 32)));
    let mut path = Vec::new();
    for var in [x, y] {
        path.push(pool.ult(one, var).unwrap());
        path.push(pool.ult(var, bound).unwrap());
    }
    let six = pool.word(w(6));
    let product = pool.bin(BinOp::Mul, x, six).unwrap();
    let target = pool.word(w(target));
    let cond = pool.eq(product, target).unwrap();
    let mut witness = Model::new();
    for var in [x, y] {
        let Node::Var(var) = pool.node(var) else {
            unreachable!()
        };
        witness.assign(pool, *var, Value::word(w(2))).unwrap();
    }
    (path, cond, witness)
}

fn counted(
    pool: &ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    budget: Budget,
) -> (Feasibility, Stage2) {
    let mut stage2 = Stage2::default();
    let result = check_counting(pool, path, witness, cond, budget, &mut stage2);
    (result, stage2)
}

/// 40 levels of `t = t + t` over `x`, compared with `x·2^40`, which it always equals: the
/// lifting keeps one sum of `x` and each level's wrap count. When adding a sum to itself
/// didn't merge like terms, each level doubled the sum's terms, and hevm PR #1151's port
/// (`SharedDagTest.check_dag_over_keccak_twin`, 32 levels) grew past 13 GB.
#[test]
fn a_sum_added_to_itself_stays_one_term_per_variable() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let mut t = x;
    for _ in 0..40 {
        t = pool.bin(BinOp::Add, t, t).unwrap();
    }
    let scale = pool.word(w(1) << 40usize);
    let scaled = pool.bin(BinOp::Mul, x, scale).unwrap();
    let equal = pool.eq(t, scaled).unwrap();
    let cond = pool.not(equal).unwrap();
    let mut witness = Model::new();
    let Node::Var(var) = pool.node(x) else {
        unreachable!()
    };
    witness.assign(&pool, *var, Value::word(w(3))).unwrap();
    let (result, stage2) = counted(&pool, &[], &witness, cond, Budget::default());
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
    assert_eq!(stage2.exact_unsat, 1, "{stage2:?}");
}

/// 10004 is even but no multiple of 6 below `6·2^32`: stage 1 can't show that, stage 2B can.
#[test]
fn stage_2b_proves_what_stage_1_cannot() {
    let mut pool = ExprPool::new();
    let (path, cond, witness) = sixes(&mut pool, 10_004);
    let (result, stage2) = counted(&pool, &path, &witness, cond, STAGE_1);
    assert!(is_inconclusive(&result), "{result:?}");
    assert_eq!(
        (stage2.exact, stage2.exact_unsat, stage2.exact_sat),
        (0, 0, 0),
        "no stage 2B when it is off"
    );
    let (result, stage2) = counted(&pool, &path, &witness, cond, Budget::default());
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
    assert_eq!((stage2.exact, stage2.exact_unsat), (1, 1), "{stage2:?}");
}

/// `x * x == 1009^2`: repair holds one factor at the witness's value and finds no whole
/// value for the other, while stage 2B solves the square.
#[test]
fn stage_2b_finds_a_model_stage_1_cannot() {
    let mut pool = ExprPool::new();
    let (path, _, witness) = sixes(&mut pool, 0);
    let x = pool.var("x", WORD).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let target = pool.word(w(1_009 * 1_009));
    let cond = pool.eq(square, target).unwrap();
    assert!(is_inconclusive(&check(
        &pool, &path, &witness, cond, STAGE_1
    )));
    let (result, stage2) = counted(&pool, &path, &witness, cond, Budget::default());
    let Feasibility::Feasible(model) = result else {
        panic!("expected feasible, got {result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
    assert_eq!((stage2.exact, stage2.exact_sat), (1, 1), "{stage2:?}");
}

/// The lifting may give a hash any value, which the real Keccak doesn't: the side stays
/// inconclusive rather than feasible under a model that fails. Its four bytes are too many
/// to enumerate.
#[test]
fn a_model_that_needs_a_wrong_hash_stays_inconclusive() {
    let mut pool = ExprPool::new();
    let bytes: Vec<ExprId> = (0..4)
        .map(|i| {
            pool.var(&format!("b{i}"), Sort::BitVec(Width::BYTE))
                .unwrap()
        })
        .collect();
    let hash = pool.keccak(&bytes).unwrap();
    let five = pool.word(w(5));
    let cond = pool.eq(hash, five).unwrap();
    let (result, stage2) = counted(&pool, &[], &Model::new(), cond, Budget::default());
    assert!(is_inconclusive(&result), "{result:?}");
    assert_eq!((stage2.exact, stage2.exact_sat), (1, 0), "{stage2:?}");
}

/// No byte hashes to 5: enumeration evaluates the real Keccak at all 256 and drops the
/// side before any solver.
#[test]
fn a_hash_no_byte_has_is_infeasible_by_enumeration() {
    let mut pool = ExprPool::new();
    let byte = pool.var("b", Sort::BitVec(Width::BYTE)).unwrap();
    let hash = pool.keccak(&[byte]).unwrap();
    let five = pool.word(w(5));
    let cond = pool.eq(hash, five).unwrap();
    let (result, stage2) = counted(&pool, &[], &Model::new(), cond, Budget::default());
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
    assert_eq!((stage2.enumerated, stage2.exact), (1, 0), "{stage2:?}");
}

/// A witness that breaks `z = 3` gets no repair, so the whole path is enumerated: `z` has
/// one value within its bounds, and `b·b = 49` holds at `b = 7`.
#[test]
fn enumeration_gives_a_model_of_the_whole_path() {
    let mut pool = ExprPool::new();
    let b = pool.var("b", Sort::BitVec(Width::BYTE)).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let three = pool.word(w(3));
    let path = [pool.eq(z, three).unwrap()];
    let square = pool.bin(BinOp::Mul, b, b).unwrap();
    let forty_nine = pool.bv_const(U256::from(49), Width::BYTE).unwrap();
    let cond = pool.eq(square, forty_nine).unwrap();
    let (result, stage2) = counted(&pool, &path, &Model::new(), cond, Budget::default());
    let Feasibility::Feasible(model) = result else {
        panic!("expected feasible, got {result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
    assert_eq!((stage2.enumerated, stage2.exact), (1, 0), "{stage2:?}");
}

/// `x·y / y ≠ x` where the product can't wrap: stage 1 has no algebra for it, and the
/// in-house solver refutes it.
#[test]
fn stage_2b_s_in_house_solver_refutes_a_quotient() {
    let mut pool = ExprPool::new();
    let (path, x, y) = factors(&mut pool, 7);
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let quotient = pool.bin(BinOp::Div, product, y).unwrap();
    let same = pool.eq(quotient, x).unwrap();
    let cond = pool.not(same).unwrap();
    let (result, stage2) = counted(&pool, &path, &Model::new(), cond, Budget::default());
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
    assert_eq!((stage2.exact, stage2.exact_unsat), (1, 1), "{stage2:?}");
}

/// `x·y = 64` with both above 7 and `z = 3` broken by the witness, so there is no repair:
/// the in-house solver's model, 8 by 8, becomes the side's witness. (It finds no model for
/// 391 = 17·23 within its limits: factoring is search it doesn't do.)
#[test]
fn stage_2b_s_model_that_holds_is_the_witness() {
    let mut pool = ExprPool::new();
    let (mut path, x, y) = factors(&mut pool, 7);
    let z = pool.var("z", WORD).unwrap();
    let three = pool.word(w(3));
    path.push(pool.eq(z, three).unwrap());
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let target = pool.word(w(64));
    let cond = pool.eq(product, target).unwrap();
    let (result, stage2) = counted(&pool, &path, &Model::new(), cond, Budget::default());
    let Feasibility::Feasible(model) = result else {
        panic!("expected feasible, got {result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
    assert_eq!((stage2.exact, stage2.exact_sat), (1, 1), "{stage2:?}");
}

/// `x·y = 391` with both above 7 and `z = 3` broken by the witness: the in-house solver runs
/// out of limits factoring it, and the side stays inconclusive.
#[test]
fn what_the_in_house_solver_cannot_decide_is_inconclusive() {
    let mut pool = ExprPool::new();
    let (mut path, x, y) = factors(&mut pool, 7);
    let z = pool.var("z", WORD).unwrap();
    let three = pool.word(w(3));
    path.push(pool.eq(z, three).unwrap());
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let target = pool.word(w(391));
    let cond = pool.eq(product, target).unwrap();
    let (result, stage2) = counted(&pool, &path, &Model::new(), cond, Budget::default());
    assert!(is_inconclusive(&result), "{result:?}");
    assert_eq!(
        (stage2.exact, stage2.exact_unsat, stage2.exact_sat),
        (1, 0, 0),
        "{stage2:?}"
    );
}

/// `byte(y, x) > 10` for `x ≤ 10`: the lifting's byte is a fresh value whose model the query
/// rejects.
#[test]
fn a_spurious_model_is_inconclusive() {
    let mut pool = ExprPool::new();
    let (x, y) = (pool.var("x", WORD).unwrap(), pool.var("y", WORD).unwrap());
    let (ten, eleven) = (pool.word(w(10)), pool.word(w(11)));
    let path = [pool.ult(x, eleven).unwrap()];
    let byte = pool.bin(BinOp::Byte, y, x).unwrap();
    let cond = pool.ult(ten, byte).unwrap();
    let (result, stage2) = counted(&pool, &path, &Model::new(), cond, Budget::default());
    assert!(matches!(result, Feasibility::Inconclusive), "{result:?}");
    assert_eq!((stage2.exact, stage2.exact_sat), (1, 0), "{stage2:?}");
}

/// Two words `x` and `y` in `(low, 2^32)`.
fn factors(pool: &mut ExprPool, low: u64) -> (Vec<ExprId>, ExprId, ExprId) {
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (low, bound) = (pool.word(w(low)), pool.word(w(1 << 32)));
    let mut path = Vec::new();
    for var in [x, y] {
        path.push(pool.ult(low, var).unwrap());
        path.push(pool.ult(var, bound).unwrap());
    }
    (path, x, y)
}

/// A witness that breaks constraints outside the slice: stage 2B gets the whole path, so
/// its model satisfies those too.
#[test]
fn with_a_broken_witness_stage_2b_solves_the_whole_path() {
    let mut pool = ExprPool::new();
    let (mut path, cond, witness) = sixes(&mut pool, 6 * 1_009);
    let z = pool.var("z", WORD).unwrap();
    let three = pool.word(w(3));
    path.push(pool.eq(z, three).unwrap());
    assert_eq!(eval(&pool, &witness, path[4]), Value::Bool(false));
    let (result, stage2) = counted(&pool, &path, &witness, cond, Budget::default());
    let Feasibility::Feasible(model) = result else {
        panic!("expected feasible, got {result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
    assert_eq!(stage2.exact_sat, 1, "{stage2:?}");
}

/// Feasible by witness repair alone, from the all-zero witness: stage 2B is off.
fn repaired(pool: &ExprPool, path: &[ExprId], cond: ExprId) {
    match check(pool, path, &Model::new(), cond, STAGE_1) {
        Feasibility::Feasible(model) => assert!(satisfies(pool, &model, path, cond)),
        other @ (Feasibility::Infeasible | Feasibility::Inconclusive) => {
            panic!("expected a repaired model, got {other:?}")
        }
    }
}

/// Test78's `x ** 4 != 0` failure as the engine leaves it, under `x != 0`: the low bit of
/// `x * x`, squared, is zero. Any even `x` other than zero is a model.
#[test]
fn repair_finds_an_even_nonzero_word() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(zero, x).unwrap();
    let nonzero = pool.not(is_zero).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let low = pool.extract(0, 0, square).unwrap();
    let fourth = pool.bin(BinOp::Mul, low, low).unwrap();
    let wide = pool.zero_extend(255, fourth).unwrap();
    let cond = pool.eq(zero, wide).unwrap();
    repaired(&pool, &[nonzero], cond);
}

/// TestTypeRendering's `check_dirty_int8`: a word that isn't the sign extension of its low
/// byte, so some bit above bit 7 differs from bit 7.
#[test]
fn repair_finds_a_word_with_dirty_high_bits() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let extended = pool.bin(BinOp::SignExtend, zero, x).unwrap();
    let clean = pool.eq(x, extended).unwrap();
    let cond = pool.not(clean).unwrap();
    repaired(&pool, &[], cond);
}

/// `x * 3 == c` for a `c` no small `x` hits: 3 is odd, so repair divides by it.
#[test]
fn repair_divides_a_product_by_an_odd_factor() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let three = pool.word(w(3));
    let product = pool.bin(BinOp::Mul, x, three).unwrap();
    let target = pool.word(w(0x1234_5679));
    let cond = pool.eq(product, target).unwrap();
    repaired(&pool, &[], cond);
}

/// A storage read at `keccak(w % 5, 4) + 1` against the slots of keys 1 and 3, with `4 < w` on
/// the path: no `w` reads 8. Plain enumeration has a word to count, and stage 2B is off, so
/// only enumerating `w % 5`'s five values proves it (Aave's account splits, corpus d108e671).
#[test]
fn a_read_at_a_hashed_small_key_is_decided_without_stage_2b() {
    let mut pool = ExprPool::new();
    let wv = pool.var("w", WORD).unwrap();
    let five = pool.word(w(5));
    let key = pool.bin(BinOp::Mod, wv, five).unwrap();
    let slot_of = |pool: &mut ExprPool, key: ExprId| {
        let four = pool.word(w(4));
        let bytes: Vec<ExprId> = [key, four]
            .iter()
            .flat_map(|&word| {
                (0..32u16)
                    .rev()
                    .map(|byte| pool.extract(byte * 8 + 7, byte * 8, word).unwrap())
                    .collect::<Vec<_>>()
            })
            .collect();
        let hash = pool.keccak(&bytes).unwrap();
        let one = pool.word(w(1));
        pool.bin(BinOp::Add, hash, one).unwrap()
    };
    let slot = slot_of(&mut pool, key);
    let (one, three) = (pool.word(w(1)), pool.word(w(3)));
    let (at_one, at_three) = (slot_of(&mut pool, one), slot_of(&mut pool, three));
    let (seven, nine, zero, eight) = (
        pool.word(w(7)),
        pool.word(w(9)),
        pool.word(w(0)),
        pool.word(w(8)),
    );
    let is_three = pool.eq(slot, at_three).unwrap();
    let inner = pool.ite(is_three, nine, zero).unwrap();
    let is_one = pool.eq(slot, at_one).unwrap();
    let read = pool.ite(is_one, seven, inner).unwrap();
    let four = pool.word(w(4));
    let path = [pool.ult(four, wv).unwrap()];
    let reads_eight = pool.eq(read, eight).unwrap();
    let mut witness = Model::new();
    let Node::Var(var) = *pool.node(wv) else {
        unreachable!("a variable")
    };
    witness
        .assign(
            &pool,
            var,
            Value::Bv {
                value: w(8),
                width: Width::WORD,
            },
        )
        .unwrap();
    let stage_1 = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &path, &witness, reads_eight, stage_1);
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
}

/// Feasible by witness repair alone, from `witness`: stage 2B is off.
fn repaired_from(pool: &ExprPool, path: &[ExprId], witness: &Model, cond: ExprId) -> Model {
    match check(pool, path, witness, cond, STAGE_1) {
        Feasibility::Feasible(model) => {
            assert!(satisfies(pool, &model, path, cond));
            model
        }
        other @ (Feasibility::Infeasible | Feasibility::Inconclusive) => {
            panic!("expected a repaired model, got {other:?}")
        }
    }
}

/// A WAD ratio `1e18 * debt / deposits` and the window Liquity's stability pool tests it
/// against: `1e18 - 1 - ratio < 1e9`, with the path keeping `debt` in `[1e21, deposits)`
/// and the ratio below `1e18 - 1`. Only debts within about a billionth of the deposits
/// land in it, which no constant or bound of the conditions names.
fn wad_ratio_window(pool: &mut ExprPool, debt: ExprId, deposits: ExprId) -> (Vec<ExprId>, ExprId) {
    let wad = pool.word(U256::from(10u8).pow(U256::from(18u8)));
    let floor = pool.word(U256::from(10u8).pow(U256::from(21u8)));
    let below_wad = pool.word(U256::from(10u8).pow(U256::from(18u8)) - w(1));
    let billion = pool.word(w(1_000_000_000));
    let scaled = pool.bin(BinOp::Mul, wad, debt).unwrap();
    let ratio = pool.bin(BinOp::Div, scaled, deposits).unwrap();
    let under_deposits = pool.ult(debt, deposits).unwrap();
    let too_small = pool.ult(debt, floor).unwrap();
    let at_least_floor = pool.not(too_small).unwrap();
    let below_one = pool.ult(ratio, below_wad).unwrap();
    let gap = pool.bin(BinOp::Sub, below_wad, ratio).unwrap();
    let cond = pool.ult(gap, billion).unwrap();
    (vec![under_deposits, at_least_floor, below_one], cond)
}

/// The zero witness most paths start with: `x * y` moves with neither factor alone, so one
/// becomes 1. forge's `checkMaxExceedsValue` is this over `10 ** decimals`.
#[test]
fn repair_lifts_a_product_whose_factors_are_both_zero() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let d = pool.var("d", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let quotient = pool.bin(BinOp::Div, product, d).unwrap();
    let (two, four) = (pool.word(w(2)), pool.word(w(4)));
    let zero = pool.word(w(0));
    let no_divisor = pool.eq(d, zero).unwrap();
    let path = [pool.not(no_divisor).unwrap()];
    let above = pool.ult(two, quotient).unwrap();
    let below = pool.ult(quotient, four).unwrap();
    let cond = pool.and(above, below).unwrap();
    let witness = witness_of(&pool, &[(x, 0), (y, 0), (d, 7)]);
    let model = repaired_from(&pool, &path, &witness, cond);
    let value = ouroboros_expr::eval(&pool, &model, quotient);
    assert_eq!(value, Value::word(w(3)));
}

/// The same over `10 ** n`, one `ite` for each exponent: their comparisons come after the
/// condition's own, so they don't take the whole budget.
#[test]
fn repair_tries_a_conditions_own_comparison_before_a_powers() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let n = pool.var("n", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, x, y).unwrap();
    let mut power = pool.word(w(0));
    for exponent in (0..77u64).rev() {
        let this = pool.word(w(exponent));
        let value = pool.word(w(10).pow(w(exponent)));
        let is_this = pool.eq(n, this).unwrap();
        power = pool.ite(is_this, value, power).unwrap();
    }
    let quotient = pool.bin(BinOp::Div, product, power).unwrap();
    let two = pool.word(w(2));
    let cond = pool.ult(two, quotient).unwrap();
    let witness = witness_of(&pool, &[(x, 0), (y, 0), (n, 0)]);
    repaired_from(&pool, &[], &witness, cond);
}

/// A remainder of a product, as Solidity writes it and as `%`, is hit through the other
/// factor's inverse modulo the divisor, near the factor's own value so its bound holds.
#[test]
fn repair_solves_a_products_remainder_for_a_factor() {
    for written_out in [false, true] {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let y = pool.var("y", WORD).unwrap();
        let d = pool.var("d", WORD).unwrap();
        let bound = pool.word(w(1_000_000_000));
        let path = [pool.ult(bound, x).unwrap(), pool.ult(bound, y).unwrap()];
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let rest = if written_out {
            let quotient = pool.bin(BinOp::Div, product, d).unwrap();
            let floor = pool.bin(BinOp::Mul, quotient, d).unwrap();
            pool.bin(BinOp::Sub, product, floor).unwrap()
        } else {
            pool.bin(BinOp::Mod, product, d).unwrap()
        };
        let target = pool.word(w(12_345));
        let cond = pool.eq(rest, target).unwrap();
        let start = [(x, 1_000_000_001), (y, 1_000_000_001), (d, 1_000_001)];
        let witness = witness_of(&pool, &start);
        repaired_from(&pool, &path, &witness, cond);
    }
}

/// `2 * x` is never odd modulo an even divisor, so its remainder has no solution in `x`,
/// and a divisor of 1 leaves no remainder but zero.
#[test]
fn repair_finds_no_factor_for_a_remainder_out_of_reach() {
    for (divisor, target) in [(10, 3), (1, 1)] {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let y = pool.var("y", WORD).unwrap();
        let d = pool.word(w(divisor));
        let two = pool.word(w(2));
        let limit = pool.word(w(1_000));
        let path = [pool.eq(y, two).unwrap(), pool.ult(x, limit).unwrap()];
        let product = pool.bin(BinOp::Mul, x, y).unwrap();
        let rest = pool.bin(BinOp::Mod, product, d).unwrap();
        let target = pool.word(w(target));
        let cond = pool.eq(rest, target).unwrap();
        let witness = witness_of(&pool, &[(x, 5), (y, 2)]);
        let answer = check(&pool, &path, &witness, cond, REPAIR_ONLY);
        assert!(!matches!(answer, Feasibility::Feasible(_)), "{answer:?}");
    }
}

#[test]
fn repair_moves_a_dividend_into_a_quotients_window() {
    let mut pool = ExprPool::new();
    let debt = pool.var("debt", WORD).unwrap();
    let deposits = pool.var("deposits", WORD).unwrap();
    let (path, cond) = wad_ratio_window(&mut pool, debt, deposits);
    let mut witness = Model::new();
    let e21 = U256::from(10u8).pow(U256::from(21u8));
    witness
        .assign(&pool, var_of(&pool, debt), Value::word(e21))
        .unwrap();
    witness
        .assign(&pool, var_of(&pool, deposits), Value::word(e21 * w(2)))
        .unwrap();
    repaired_from(&pool, &path, &witness, cond);
}

/// The same window with the debt pinned: only the divisor can move, and the quotient falls
/// as it grows.
#[test]
fn repair_moves_a_divisor_into_a_quotients_window() {
    let mut pool = ExprPool::new();
    let debt = pool.var("debt", WORD).unwrap();
    let deposits = pool.var("deposits", WORD).unwrap();
    let (mut path, cond) = wad_ratio_window(&mut pool, debt, deposits);
    let e21 = U256::from(10u8).pow(U256::from(21u8));
    let pinned = pool.word(e21);
    path.push(pool.eq(debt, pinned).unwrap());
    let mut witness = Model::new();
    witness
        .assign(&pool, var_of(&pool, debt), Value::word(e21))
        .unwrap();
    witness
        .assign(&pool, var_of(&pool, deposits), Value::word(e21 * w(2)))
        .unwrap();
    let model = repaired_from(&pool, &path, &witness, cond);
    assert_eq!(eval(&pool, &model, debt), Value::word(e21));
}

/// The window over `uint80` inputs, as the engine reads them: zero-extended to words.
#[test]
fn repair_reaches_a_quotients_window_through_extensions() {
    let mut pool = ExprPool::new();
    let narrow = Sort::BitVec(Width::new(80).unwrap());
    let debt_in = pool.var("debt", narrow).unwrap();
    let deposits_in = pool.var("deposits", narrow).unwrap();
    let debt = pool.zero_extend(176, debt_in).unwrap();
    let deposits = pool.zero_extend(176, deposits_in).unwrap();
    let wad = pool.word(U256::from(10u8).pow(U256::from(18u8)));
    let scaled = pool.bin(BinOp::Mul, wad, debt).unwrap();
    let ratio = pool.bin(BinOp::Div, scaled, deposits).unwrap();
    let floor = pool.word(U256::from(10u8).pow(U256::from(21u8)));
    let below_wad = pool.word(U256::from(10u8).pow(U256::from(18u8)) - w(1));
    let billion = pool.word(w(1_000_000_000));
    let under_deposits = pool.ult(debt, deposits).unwrap();
    let too_small = pool.ult(debt, floor).unwrap();
    let at_least_floor = pool.not(too_small).unwrap();
    let below_one = pool.ult(ratio, below_wad).unwrap();
    let gap = pool.bin(BinOp::Sub, below_wad, ratio).unwrap();
    let cond = pool.ult(gap, billion).unwrap();
    let e21 = U256::from(10u8).pow(U256::from(21u8));
    let mut witness = Model::new();
    for (var, value) in [(debt_in, e21), (deposits_in, e21 * w(2))] {
        witness
            .assign(
                &pool,
                var_of(&pool, var),
                Value::Bv {
                    value,
                    width: Width::new(80).unwrap(),
                },
            )
            .unwrap();
    }
    repaired_from(
        &pool,
        &[under_deposits, at_least_floor, below_one],
        &witness,
        cond,
    );
}

/// The window with the deposits pinned, so only the debt can move: through the quotient's
/// dividend, then the product by 1e18, which is even. The path rules out the window's edge,
/// so the value nearest the witness's is no model and the window's middle is.
#[test]
fn repair_moves_a_dividend_into_the_middle_of_a_quotients_window() {
    let mut pool = ExprPool::new();
    let debt = pool.var("debt", WORD).unwrap();
    let deposits = pool.var("deposits", WORD).unwrap();
    let (mut path, cond) = wad_ratio_window(&mut pool, debt, deposits);
    let e21 = U256::from(10u8).pow(U256::from(21u8));
    let pinned = pool.word(e21 * w(2));
    path.push(pool.eq(deposits, pinned).unwrap());
    let Node::Ult(gap, _) = *pool.node(cond) else {
        unreachable!()
    };
    let edge = pool.word(w(999_999_999));
    let at_edge = pool.eq(gap, edge).unwrap();
    path.push(pool.not(at_edge).unwrap());
    let mut witness = Model::new();
    witness
        .assign(&pool, var_of(&pool, debt), Value::word(e21))
        .unwrap();
    witness
        .assign(&pool, var_of(&pool, deposits), Value::word(e21 * w(2)))
        .unwrap();
    let model = repaired_from(&pool, &path, &witness, cond);
    assert_eq!(eval(&pool, &model, deposits), Value::word(e21 * w(2)));
}
/// Test73's shape: from the all-zero witness, `i := 30` breaks `f == i + a * t`, which
/// re-inverting for `f` mends, so the change counts with that re-inversion.
#[test]
fn repair_follows_a_change_through_the_equality_it_breaks() {
    let mut pool = ExprPool::new();
    let i = pool.var("i", WORD).unwrap();
    let f = pool.var("f", WORD).unwrap();
    let a = pool.var("a", WORD).unwrap();
    let t = pool.var("t", WORD).unwrap();
    let at = pool.bin(BinOp::Mul, a, t).unwrap();
    let sum = pool.bin(BinOp::Add, i, at).unwrap();
    let motion = pool.eq(f, sum).unwrap();
    let thirty = pool.word(w(30));
    let cond = pool.eq(i, thirty).unwrap();
    repaired(&pool, &[motion], cond);
}

/// Test48's shape: `p * q == C` for an odd `C` needs `q` odd before `p = C / q` exists,
/// two changes neither of which helps alone.
#[test]
fn repair_makes_a_factor_odd_then_divides_by_it() {
    let mut pool = ExprPool::new();
    let p = pool.var("p", WORD).unwrap();
    let q = pool.var("q", WORD).unwrap();
    let product = pool.bin(BinOp::Mul, p, q).unwrap();
    let target = pool.word((U256::from(1u8) << 254usize) | w(0x1234_5679));
    let cond = pool.eq(product, target).unwrap();
    repaired(&pool, &[], cond);
}

/// `i + 5 == f`, which the witness `f = 5` satisfies and `i := 30` breaks, would be solved
/// for `i` first, undoing the change: the follow-up must change another variable.
#[test]
fn repair_follows_a_change_without_undoing_it() {
    let mut pool = ExprPool::new();
    let i = pool.var("i", WORD).unwrap();
    let five = pool.word(w(5));
    let sum = pool.bin(BinOp::Add, i, five).unwrap();
    // Made after the sum, so the equality's first side is the sum.
    let f = pool.var("f", WORD).unwrap();
    let shifted = pool.eq(sum, f).unwrap();
    let thirty = pool.word(w(30));
    let cond = pool.eq(i, thirty).unwrap();
    let mut witness = Model::new();
    witness
        .assign(&pool, var_of(&pool, f), Value::word(w(5)))
        .unwrap();
    let Feasibility::Feasible(model) = check(&pool, &[shifted], &witness, cond, STAGE_1) else {
        panic!("expected a repaired model");
    };
    assert_eq!(model.var(var_of(&pool, f)), Some(&Value::word(w(35))));
}

/// `i := 30` breaks both `f == i + a * t` and `e == 3 * i`: the follow-up solves each
/// equality the change leaves failing, not only the first.
#[test]
fn repair_follows_a_change_through_every_equality_it_breaks() {
    let mut pool = ExprPool::new();
    let i = pool.var("i", WORD).unwrap();
    let f = pool.var("f", WORD).unwrap();
    let a = pool.var("a", WORD).unwrap();
    let t = pool.var("t", WORD).unwrap();
    let e = pool.var("e", WORD).unwrap();
    let at = pool.bin(BinOp::Mul, a, t).unwrap();
    let sum = pool.bin(BinOp::Add, i, at).unwrap();
    let motion = pool.eq(f, sum).unwrap();
    let three = pool.word(w(3));
    let tripled = pool.bin(BinOp::Mul, three, i).unwrap();
    let scaled = pool.eq(e, tripled).unwrap();
    let thirty = pool.word(w(30));
    let cond = pool.eq(i, thirty).unwrap();
    let path = [motion, scaled];
    let Feasibility::Feasible(model) = check(&pool, &path, &Model::new(), cond, REPAIR_ONLY) else {
        panic!("i = 30 with f and e solved for is a repair");
    };
    assert!(satisfies(&pool, &model, &path, cond));
}

/// The follow-up carries unknown functions' values to new arguments, after the first change
/// (`g(i)` at `i = 30`) and after each follow-up (`h(f)` at `f = 30`): without that the
/// reads past 4 would fall to an unset entry and the repair would break them.
#[test]
fn repair_follows_a_change_with_unknown_reads_carried() {
    let mut pool = ExprPool::new();
    let g = pool.declare_fun("g", vec![WORD], WORD).unwrap();
    let h = pool.declare_fun("h", vec![WORD], WORD).unwrap();
    let i = pool.var("i", WORD).unwrap();
    let f = pool.var("f", WORD).unwrap();
    let a = pool.var("a", WORD).unwrap();
    let t = pool.var("t", WORD).unwrap();
    let at = pool.bin(BinOp::Mul, a, t).unwrap();
    let sum = pool.bin(BinOp::Add, i, at).unwrap();
    let motion = pool.eq(f, sum).unwrap();
    let four = pool.word(w(4));
    let gi = pool.apply(g, &[i]).unwrap();
    let hf = pool.apply(h, &[f]).unwrap();
    let path = [
        motion,
        pool.ult(four, gi).unwrap(),
        pool.ult(four, hf).unwrap(),
    ];
    let thirty = pool.word(w(30));
    let cond = pool.eq(i, thirty).unwrap();
    let mut witness = Model::new();
    for fun in [g, h] {
        witness
            .define(
                &pool,
                fun,
                vec![Value::word(U256::ZERO)],
                Value::word(w(10)),
            )
            .unwrap();
    }
    let yes = pool.bool_const(true);
    assert!(satisfies(&pool, &witness, &path, yes));
    let Feasibility::Feasible(model) = check(&pool, &path, &witness, cond, REPAIR_ONLY) else {
        panic!("i = 30 with f solved for and the reads carried is a repair");
    };
    assert!(satisfies(&pool, &model, &path, cond));
}

/// Infeasible by the checker and Unsat by Bitwuzla, with what stage 2 did.
fn assert_infeasible_counting(pool: &mut ExprPool, path: &[ExprId], cond: ExprId) -> Stage2 {
    let mut stage2 = Stage2::default();
    let result = check_counting(
        pool,
        path,
        &Model::new(),
        cond,
        Budget::default(),
        &mut stage2,
    );
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
    let all = conjunction(pool, path, cond);
    let verdict = solve(pool, all);
    assert!(
        matches!(verdict, Verdict::Unsat),
        "Bitwuzla disagrees: {verdict:?}"
    );
    stage2
}

/// [`assert_infeasible_counting`], decided by stage 1 alone.
fn assert_stage_1_decides(pool: &mut ExprPool, path: &[ExprId], cond: ExprId) {
    assert_eq!(
        assert_infeasible_counting(pool, path, cond),
        Stage2::default()
    );
}

/// A model with each variable at its value.
fn model_of(pool: &ExprPool, values: &[(ExprId, u64)]) -> Model {
    let mut model = Model::new();
    for &(var, value) in values {
        for id in pool.free_vars(var) {
            model.assign(pool, id, Value::word(w(value))).unwrap();
        }
    }
    model
}

/// Not `Infeasible` from `witness`, which satisfies `path` but not `cond`, so the checker
/// can't answer from it alone; with `repairs`, how hard it may look for a model first.
fn assert_not_infeasible_from(
    pool: &mut ExprPool,
    path: &[ExprId],
    witness: &Model,
    cond: ExprId,
    repairs: u32,
) {
    let truth = pool.bool_const(true);
    assert!(satisfies(pool, witness, path, truth));
    assert!(
        !satisfies(pool, witness, &[], cond),
        "the witness already satisfies the condition"
    );
    let budget = Budget {
        repairs,
        ..Budget::default()
    };
    let result = check(pool, path, witness, cond, budget);
    assert!(!matches!(result, Feasibility::Infeasible), "{result:?}");
}

#[test]
fn stage_2_counts_add_field_by_field() {
    let mut sum = Stage2 {
        bisected: 1,
        enumerated: 2,
        exact: 3,
        exact_unsat: 4,
        exact_sat: 5,
        sweeps: 6,
    };
    sum += Stage2 {
        bisected: 10,
        enumerated: 20,
        exact: 30,
        exact_unsat: 40,
        exact_sat: 50,
        sweeps: 60,
    };
    assert_eq!(
        sum,
        Stage2 {
            bisected: 11,
            enumerated: 22,
            exact: 33,
            exact_unsat: 44,
            exact_sat: 55,
            sweeps: 66,
        }
    );
}

/// `x` in `lo..hi`, and whether `x * 7 / x < 7`.
fn quotient_below(pool: &mut ExprPool, lo: u64, hi: U256) -> (ExprId, Vec<ExprId>, ExprId) {
    let x = pool.var("x", WORD).unwrap();
    let seven = pool.word(w(7));
    let product = pool.bin(BinOp::Mul, x, seven).unwrap();
    let quotient = pool.bin(BinOp::Div, product, x).unwrap();
    let below = pool.ult(quotient, seven).unwrap();
    let hi = pool.word(hi);
    let mut path = vec![pool.ult(x, hi).unwrap()];
    if lo > 0 {
        let lo = pool.word(w(lo - 1));
        path.push(pool.ult(lo, x).unwrap());
    }
    (x, path, below)
}

#[test]
fn a_product_that_cannot_wrap_divided_by_a_factor_is_the_other_factor() {
    // Solidity's checked multiplication: `x * 7 / x == 7` unless the product wraps. Small,
    // since Bitwuzla, which must agree, times out on this division for x up to 2^200.
    let mut pool = ExprPool::new();
    let (_, path, below) = quotient_below(&mut pool, 1, U256::from(256));
    assert_stage_1_decides(&mut pool, &path, below);
}

#[test]
fn a_product_that_can_wrap_or_a_factor_that_can_be_zero_proves_nothing() {
    // x up to 2^255 lets the product wrap: x = 2^254 gives 2^254 * 7 mod 2^256 / x = 3.
    let mut pool = ExprPool::new();
    let (x, path, below) = quotient_below(&mut pool, 1, U256::from(1) << 255);
    let witness = model_of(&pool, &[(x, 50)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, below, 0);
    // x = 0 divides by zero, which gives 0.
    let mut pool = ExprPool::new();
    let (x, path, below) = quotient_below(&mut pool, 0, U256::from(100));
    let witness = model_of(&pool, &[(x, 50)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, below, 0);
}

#[test]
fn a_product_divided_by_a_third_term_proves_nothing() {
    // x * 7 / y for x and y in 1..=100 exceeds 100 at x = 100, y = 1.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let seven = pool.word(w(7));
    let product = pool.bin(BinOp::Mul, x, seven).unwrap();
    let quotient = pool.bin(BinOp::Div, product, y).unwrap();
    let (zero, hundred, limit) = (pool.word(U256::ZERO), pool.word(w(100)), pool.word(w(101)));
    let mut path = Vec::new();
    for v in [x, y] {
        path.push(pool.ult(zero, v).unwrap());
        path.push(pool.ult(v, limit).unwrap());
    }
    let above = pool.ult(hundred, quotient).unwrap();
    let witness = model_of(&pool, &[(x, 1), (y, 1)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, above, 0);
}

/// `x` in `lo..hi`, and whether `x & mask` can be below `lo`.
fn fitting_mask_below(pool: &mut ExprPool, lo: u64, hi: U256, mask: U256) -> (Vec<ExprId>, ExprId) {
    let x = pool.var("x", WORD).unwrap();
    let mask = pool.word(mask);
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    let lo = pool.word(w(lo));
    let hi = pool.word(hi);
    let above = pool.ult(lo, x).unwrap();
    let below = pool.ult(x, hi).unwrap();
    let low = pool.ult(masked, lo).unwrap();
    (vec![above, below], low)
}

#[test]
fn masking_a_value_that_fits_keeps_its_lower_bound() {
    let mut pool = ExprPool::new();
    let (path, low) = fitting_mask_below(&mut pool, 5, U256::from(1) << 100, address_mask());
    assert_stage_1_decides(&mut pool, &path, low);
}

#[test]
fn masking_a_value_that_may_not_fit_or_with_a_gap_proves_nothing() {
    // Up to 2^200, x = 2^160 masks to 0.
    let mut pool = ExprPool::new();
    let (path, low) = fitting_mask_below(&mut pool, 5, U256::from(1) << 200, address_mask());
    let x = pool.var("x", WORD).unwrap();
    let witness = model_of(&pool, &[(x, 10)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, low, 0);
    // 0b1010 isn't 2^k - 1: x = 5 masks to 0.
    let mut pool = ExprPool::new();
    let (path, low) = fitting_mask_below(&mut pool, 4, U256::from(11), w(0b1010));
    let x = pool.var("x", WORD).unwrap();
    let witness = model_of(&pool, &[(x, 10)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, low, 0);
}

/// `t` in `lo..=max`, `y` the product over `factors` of `factor` where `t & bit` is set,
/// and whether `y > threshold`.
fn bit_product_above(
    pool: &mut ExprPool,
    lo: u64,
    max: u64,
    factors: &[(u64, u64)],
    threshold: u64,
) -> (ExprId, Vec<ExprId>, ExprId) {
    // The constant first, so `t` isn't the first node: the cone of a term at position 0
    // would come out right even with its bit index taken wrongly.
    let mut y = pool.word(w(1));
    let t = pool.var("t", WORD).unwrap();
    for &(bit, factor) in factors {
        let mask = pool.word(w(bit));
        let tested = pool.bin(BinOp::And, t, mask).unwrap();
        let zero = pool.word(U256::ZERO);
        let clear = pool.eq(tested, zero).unwrap();
        let factor = pool.word(w(factor));
        let scaled = pool.bin(BinOp::Mul, y, factor).unwrap();
        y = pool.ite(clear, y, scaled).unwrap();
    }
    let mut path = vec![{
        let bound = pool.word(w(max + 1));
        pool.ult(t, bound).unwrap()
    }];
    if lo > 0 {
        let below = pool.word(w(lo - 1));
        path.push(pool.ult(below, t).unwrap());
    }
    let threshold = pool.word(w(threshold));
    let above = pool.ult(threshold, y).unwrap();
    (t, path, above)
}

const SMALL: [(u64, u64); 3] = [(1, 2), (2, 3), (4, 5)];

#[test]
fn bit_tests_merged_into_ites_are_decided_piece_by_piece() {
    // t <= 5: the most is 10, at 5; ranges alone allow 30, at 7.
    let mut pool = ExprPool::new();
    let (_, path, above) = bit_product_above(&mut pool, 0, 5, &SMALL, 10);
    assert_eq!(
        assert_infeasible_counting(&mut pool, &path, above).bisected,
        1
    );
    // [4, 6] and [5, 6] must split at bit 0 below their shared high bits: 15 at 6, 10 at 5.
    for lo in [0, 5] {
        let mut pool = ExprPool::new();
        let (_, path, above) = bit_product_above(&mut pool, lo, 6, &SMALL, 15);
        assert_eq!(
            assert_infeasible_counting(&mut pool, &path, above).bisected,
            1,
            "{lo}"
        );
    }
}

#[test]
fn bisection_finds_no_proof_where_a_value_reaches_the_threshold() {
    // t = 6 gives 15, with no repair to find it first.
    let mut pool = ExprPool::new();
    let (t, path, above) = bit_product_above(&mut pool, 0, 6, &SMALL, 10);
    let witness = model_of(&pool, &[(t, 0)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, above, 0);
}

#[test]
fn a_bound_with_a_long_run_of_low_bits_is_split_on_ranges_first() {
    // y = 2^popcount(t) for t <= 512: at most 512, at 511. Splitting the bound's range
    // first takes 3 passes; splitting on bits first would take over 500.
    let factors: Vec<(u64, u64)> = (0..10).map(|bit| (1 << bit, 2)).collect();
    let mut pool = ExprPool::new();
    let (_, path, above) = bit_product_above(&mut pool, 0, 512, &factors, 512);
    assert_eq!(
        assert_infeasible_counting(&mut pool, &path, above).bisected,
        1
    );
}

/// `x + 1e12 >= 8e18`, `x <= 8e18 + 1e12` and `x * x == 8e18 * 8e18`: the square has no inverse to repair
/// through, the window is too wide to enumerate, and only `x = 8e18` in it satisfies both,
/// a constant of the window's bounds that the witness, at the window's low end, already
/// meets.
fn square_hits_a_window_constant(pool: &mut ExprPool) -> (ExprId, Vec<ExprId>, ExprId) {
    let center = U256::from(8_000_000_000_000_000_000u64);
    let width = w(1_000_000_000_000);
    let x = pool.var("x", WORD).unwrap();
    // As the rung test assumes it: `x + width >= center && x <= center + width`.
    let (center_word, width_word) = (pool.word(center), pool.word(width));
    let shifted = pool.bin(BinOp::Add, x, width_word).unwrap();
    let below = pool.ult(shifted, center_word).unwrap();
    let high = pool.word(center + width);
    let above = pool.ult(high, x).unwrap();
    let path = vec![pool.not(below).unwrap(), pool.not(above).unwrap()];
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let target = pool.word(center.wrapping_mul(center));
    (x, path, pool.eq(square, target).unwrap())
}

#[test]
fn a_variable_set_to_a_constant_of_the_path_satisfies_what_repair_cannot() {
    let mut pool = ExprPool::new();
    let (x, path, cond) = square_hits_a_window_constant(&mut pool);
    let witness = model_of(&pool, &[(x, 7_999_999_000_000_000_000)]);
    let budget = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &path, &witness, cond, budget);
    let Feasibility::Feasible(model) = result else {
        panic!("{result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
}

#[test]
fn the_sweep_bisects_to_where_a_square_crosses_its_bound() {
    // 10^6 <= x * x <= 10^6 + 2000 holds only at x = 1000 and 1001: no constant or its
    // neighbour, but the edge where `10^6 <= x * x` flips, between 0 and 10^6 - 1.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let square = pool.bin(BinOp::Mul, x, x).unwrap();
    let (low, high) = (pool.word(w(1_000_000)), pool.word(w(1_002_000)));
    let below = pool.ult(square, low).unwrap();
    let above = pool.ult(high, square).unwrap();
    let path = vec![pool.not(below).unwrap()];
    let cond = pool.not(above).unwrap();
    let witness = model_of(&pool, &[(x, 5_000)]);
    let budget = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check(&pool, &path, &witness, cond, budget);
    let Feasibility::Feasible(model) = result else {
        panic!("{result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
}

/// `90 <= x <= 110` and `q = 1000 /s (x - 100)`, with the condition `threshold <s q`. The
/// divisor crosses zero, so `q`'s range over all of `x` is every word; on each piece of `x`
/// to one side of 100 the divisor keeps one sign, and `q` lies within [-1000, 1000].
fn quotient_by_a_divisor_crossing_zero(
    pool: &mut ExprPool,
    threshold: u64,
) -> (ExprId, Vec<ExprId>, ExprId) {
    let x = pool.var("x", WORD).unwrap();
    let (below, above) = (pool.word(w(89)), pool.word(w(111)));
    let path = vec![pool.ult(below, x).unwrap(), pool.ult(x, above).unwrap()];
    let hundred = pool.word(w(100));
    let divisor = pool.bin(BinOp::Sub, x, hundred).unwrap();
    let thousand = pool.word(w(1000));
    let q = pool.bin(BinOp::SDiv, thousand, divisor).unwrap();
    let threshold = pool.word(w(threshold));
    (x, path, pool.slt(threshold, q).unwrap())
}

#[test]
fn a_variable_under_a_divisor_crossing_zero_is_split_until_each_side_keeps_a_sign() {
    let mut pool = ExprPool::new();
    let (_, path, above) = quotient_by_a_divisor_crossing_zero(&mut pool, 1000);
    assert_eq!(
        assert_infeasible_counting(&mut pool, &path, above).bisected,
        1
    );
}

#[test]
fn a_side_a_split_refutes_is_never_swept() {
    let mut pool = ExprPool::new();
    let (_, path, above) = quotient_by_a_divisor_crossing_zero(&mut pool, 1000);
    let stage2 = assert_infeasible_counting(&mut pool, &path, above);
    assert_eq!((stage2.bisected, stage2.sweeps), (1, 0), "{stage2:?}");
}

#[test]
fn a_side_stage_2b_refutes_is_never_swept() {
    let mut pool = ExprPool::new();
    let (path, cond, witness) = sixes(&mut pool, 10_004);
    let (result, stage2) = counted(&pool, &path, &witness, cond, Budget::default());
    assert!(matches!(result, Feasibility::Infeasible), "{result:?}");
    assert_eq!((stage2.exact_unsat, stage2.sweeps), (1, 0), "{stage2:?}");
}

/// Stage 2B gives up on a fifth power that wraps, and the sweep still finds its model.
#[test]
fn a_side_stage_2b_leaves_open_is_swept() {
    let mut pool = ExprPool::new();
    let (x, path, _) = square_hits_a_window_constant(&mut pool);
    let center = U256::from(8_000_000_000_000_000_000u64);
    let (mut power, mut target) = (x, center);
    for _ in 0..4 {
        power = pool.bin(BinOp::Mul, power, x).unwrap();
        target = target.wrapping_mul(center);
    }
    let target = pool.word(target);
    let cond = pool.eq(power, target).unwrap();
    let witness = model_of(&pool, &[(x, 7_999_999_000_000_000_000)]);
    let (result, stage2) = counted(&pool, &path, &witness, cond, Budget::default());
    let Feasibility::Feasible(model) = result else {
        panic!("{result:?} {stage2:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
    assert_eq!((stage2.exact_sat, stage2.sweeps), (0, 1), "{stage2:?}");
}

#[test]
fn a_side_nothing_refutes_is_swept() {
    let mut pool = ExprPool::new();
    let (x, path, cond) = square_hits_a_window_constant(&mut pool);
    let witness = model_of(&pool, &[(x, 7_999_999_000_000_000_000)]);
    let mut stage2 = Stage2::default();
    let budget = Budget {
        exact: false,
        ..Budget::default()
    };
    let result = check_counting(&pool, &path, &witness, cond, budget, &mut stage2);
    let Feasibility::Feasible(model) = result else {
        panic!("{result:?}");
    };
    assert!(satisfies(&pool, &model, &path, cond));
    assert_eq!(stage2.sweeps, 1, "{stage2:?}");
}

#[test]
fn splitting_at_a_divisor_crossing_zero_finds_no_proof_where_the_quotient_reaches_past() {
    // x = 101 gives 1000.
    let mut pool = ExprPool::new();
    let (x, path, above) = quotient_by_a_divisor_crossing_zero(&mut pool, 999);
    let witness = model_of(&pool, &[(x, 90)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, above, 0);
}

/// `t < 2^20`; `y` is `g(8, 8, 2) * g(9, 16, 1)` times 2 for each of bits 10 to 19 set,
/// where `g(b, k, c)` is `k` if bit `b` of `t` is clear and `c` if set, written as TickMath
/// v4 writes its first factor: `k ^ ((t & 2^b) >> b) * (k ^ c)`, whose range and bits alone
/// lose its lower and upper bounds. Then whether `y > threshold`.
fn two_valued_factors_above(pool: &mut ExprPool, threshold: u64) -> (ExprId, Vec<ExprId>, ExprId) {
    let t = pool.var("t", WORD).unwrap();
    let mut y = pool.word(w(1));
    for (bit, k, c) in [(8u64, 8u64, 2u64), (9, 16, 1)] {
        let mask = pool.word(w(1 << bit));
        let tested = pool.bin(BinOp::And, t, mask).unwrap();
        let shift = pool.word(w(bit));
        let flag = pool.bin(BinOp::Shr, shift, tested).unwrap();
        let delta = pool.word(w(k ^ c));
        let scaled = pool.bin(BinOp::Mul, flag, delta).unwrap();
        let k = pool.word(w(k));
        let factor = pool.bin(BinOp::Xor, k, scaled).unwrap();
        y = pool.bin(BinOp::Mul, y, factor).unwrap();
    }
    for bit in 10..20 {
        let mask = pool.word(w(1 << bit));
        let tested = pool.bin(BinOp::And, t, mask).unwrap();
        let zero = pool.word(U256::ZERO);
        let clear = pool.eq(tested, zero).unwrap();
        let two = pool.word(w(2));
        let doubled = pool.bin(BinOp::Mul, y, two).unwrap();
        y = pool.ite(clear, y, doubled).unwrap();
    }
    let bound = pool.word(w(1 << 20));
    let within = pool.ult(t, bound).unwrap();
    let threshold = pool.word(w(threshold));
    let above = pool.ult(threshold, y).unwrap();
    (t, vec![within], above)
}

#[test]
fn a_term_with_two_values_is_fixed_by_its_tested_bits_one_at_a_time() {
    // At most 8 * 16 * 2^10 = 131072, with bits 8 and 9 clear. Bits 0 to 7 aren't tested:
    // splitting on them would run out of passes.
    let mut pool = ExprPool::new();
    let (_, path, above) = two_valued_factors_above(&mut pool, 131_072);
    assert_eq!(
        assert_infeasible_counting(&mut pool, &path, above).bisected,
        1
    );
}

#[test]
fn bisection_keeps_every_combination_of_the_bits_it_fixes() {
    // 131072 needs bits 8 and 9 clear and bits 10 to 19 set: no piece may drop it.
    let mut pool = ExprPool::new();
    let (t, path, above) = two_valued_factors_above(&mut pool, 131_071);
    let witness = model_of(&pool, &[(t, 0)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, above, 0);
}

/// `t < 2^20` and `y`, the product over bits 0 and 1 of `t` of `1 ^ b * 3` and `2 ^ b * 3`,
/// which are 1 and 2 in some order, so `y` is 4 for every `t`; ranges and bits allow 81.
fn xor_factors(pool: &mut ExprPool) -> (ExprId, ExprId) {
    let t = pool.var("t", WORD).unwrap();
    let mut y = pool.word(w(1));
    for bit in 0..2 {
        let mask = pool.word(w(1 << bit));
        let tested = pool.bin(BinOp::And, t, mask).unwrap();
        let shift = pool.word(w(bit));
        let flag = pool.bin(BinOp::Shr, shift, tested).unwrap();
        let three = pool.word(w(3));
        let scaled = pool.bin(BinOp::Mul, flag, three).unwrap();
        for k in [1, 2] {
            let k = pool.word(w(k));
            let factor = pool.bin(BinOp::Xor, k, scaled).unwrap();
            y = pool.bin(BinOp::Mul, y, factor).unwrap();
        }
    }
    let bound = pool.word(w(1 << 20));
    let within = pool.ult(t, bound).unwrap();
    (within, y)
}

#[test]
fn bisection_splits_on_tested_bits_below_untested_ones() {
    // Splitting on the two tested bits decides it in a few pieces; splitting t < 2^20 by
    // ranges would need a piece per value.
    let mut pool = ExprPool::new();
    let (within, y) = xor_factors(&mut pool);
    let four = pool.word(w(4));
    let above = pool.ult(four, y).unwrap();
    assert_eq!(
        assert_infeasible_counting(&mut pool, &[within], above),
        Stage2 {
            bisected: 1,
            ..Stage2::default()
        }
    );
}

/// `t` in `lo..hi`, `x = signextend(2, t)`, Solidity's `int24(t)`, and `sar(255, x)`, its
/// sign as 0 or all ones.
#[test]
fn bisection_offers_no_value_from_a_piece_its_tested_bits_have_decided() {
    // y > 3 holds for every t: once bits 0 and 1 are fixed, a piece is still 2^18 values that
    // stage 1 allows, and its lowest is no better a guess for the solver than any other.
    let mut pool = ExprPool::new();
    let (within, y) = xor_factors(&mut pool);
    let three = pool.word(w(3));
    let above = pool.ult(three, y).unwrap();
    assert_eq!(bisection_candidate(&pool, &[within, above]), None);
}

#[test]
fn bisection_offers_the_first_value_it_cannot_rule_out() {
    // t <= 6: y > 10 only at t = 6, where y = 3 * 5.
    let mut pool = ExprPool::new();
    let (t, mut path, above) = bit_product_above(&mut pool, 0, 6, &SMALL, 10);
    path.push(above);
    assert_eq!(bisection_candidate(&pool, &path), Some((t, w(6))));
    // t >= 1 changes nothing below 6: still t = 6, not the first value of the range.
    let mut pool = ExprPool::new();
    let (t, mut path, above) = bit_product_above(&mut pool, 1, 6, &SMALL, 10);
    path.push(above);
    assert_eq!(bisection_candidate(&pool, &path), Some((t, w(6))));
}

#[test]
fn bisection_offers_nothing_when_every_value_is_ruled_out() {
    // t <= 5: the most is 10.
    let mut pool = ExprPool::new();
    let (_, mut path, above) = bit_product_above(&mut pool, 0, 5, &SMALL, 10);
    path.push(above);
    assert_eq!(bisection_candidate(&pool, &path), None);
    // One bit test isn't enough to pick a term.
    let mut pool = ExprPool::new();
    let (_, mut path, above) = bit_product_above(&mut pool, 0, 6, &SMALL[..1], 1);
    path.push(above);
    assert_eq!(bisection_candidate(&pool, &path), None);
}

fn int24_sign(pool: &mut ExprPool, lo: u64, hi: u64) -> (ExprId, Vec<ExprId>, ExprId, ExprId) {
    let t = pool.var("t", WORD).unwrap();
    let two = pool.word(w(2));
    let x = pool.bin(BinOp::SignExtend, two, t).unwrap();
    let top = pool.word(w(255));
    let sign = pool.bin(BinOp::Sar, top, x).unwrap();
    let hi = pool.word(w(hi));
    let mut path = vec![pool.ult(t, hi).unwrap()];
    if lo > 0 {
        let lo = pool.word(w(lo - 1));
        path.push(pool.ult(lo, t).unwrap());
    }
    (t, path, x, sign)
}

#[test]
fn a_cast_to_int24_keeps_a_value_whose_sign_bit_is_clear() {
    let mut pool = ExprPool::new();
    let (_, path, x, _) = int24_sign(&mut pool, 0, 1 << 23);
    let limit = pool.word(w((1 << 23) - 1));
    let above = pool.ult(limit, x).unwrap();
    assert_stage_1_decides(&mut pool, &path, above);
}

#[test]
fn a_cast_to_int24_makes_a_value_with_its_sign_bit_set_negative() {
    let mut pool = ExprPool::new();
    let (_, path, x, _) = int24_sign(&mut pool, 1 << 23, 1 << 24);
    let half = pool.word(U256::from(1) << 255);
    let non_negative = pool.ult(x, half).unwrap();
    assert_stage_1_decides(&mut pool, &path, non_negative);
}

#[test]
fn the_sign_of_a_value_of_known_sign_is_exact() {
    // Non-negative: sar(255, x) is 0.
    let mut pool = ExprPool::new();
    let (_, path, _, sign) = int24_sign(&mut pool, 0, 1 << 23);
    let zero = pool.word(U256::ZERO);
    let above = pool.ult(zero, sign).unwrap();
    assert_stage_1_decides(&mut pool, &path, above);
    // Negative: all ones.
    let mut pool = ExprPool::new();
    let (_, path, _, sign) = int24_sign(&mut pool, 1 << 23, 1 << 24);
    let ones = pool.word(U256::MAX);
    let below = pool.ult(sign, ones).unwrap();
    assert_stage_1_decides(&mut pool, &path, below);
}

#[test]
fn the_sign_of_a_value_of_either_sign_proves_nothing() {
    // t = 2^23 is negative as an int24.
    let mut pool = ExprPool::new();
    let (t, path, _, sign) = int24_sign(&mut pool, 0, 1 << 24);
    let zero = pool.word(U256::ZERO);
    let above = pool.ult(zero, sign).unwrap();
    let witness = model_of(&pool, &[(t, 0)]);
    assert_not_infeasible_from(&mut pool, &path, &witness, above, 0);
}

/// The high word of `a * b` as OpenZeppelin's `mulDiv` computes it is nonzero, on a path that
/// keeps `a` and `b` below `2^bits`: the check's answer, and how many queries stage 2B refuted.
fn a_library_high_word_is_nonzero(bits: usize) -> (Feasibility, u64) {
    let mut pool = ExprPool::new();
    let [a, b] = ["a", "b"].map(|name| pool.var(name, WORD).unwrap());
    let limit = pool.word(U256::from(1u8) << bits);
    let path = [pool.ult(a, limit).unwrap(), pool.ult(b, limit).unwrap()];
    let max = pool.word(U256::MAX);
    let remainder = pool.mulmod(a, b, max).unwrap();
    let low = pool.bin(BinOp::Mul, a, b).unwrap();
    let below = pool.ult(remainder, low).unwrap();
    let (zero, one) = (pool.word(U256::ZERO), pool.word(w(1)));
    let borrow = pool.ite(below, one, zero).unwrap();
    let high = pool.bin(BinOp::Sub, remainder, low).unwrap();
    let high = pool.bin(BinOp::Sub, high, borrow).unwrap();
    let is_zero = pool.eq(high, zero).unwrap();
    let cond = pool.not(is_zero).unwrap();
    let mut index = PathIndex::default();
    index.catch_up(&mut pool, &path);
    let mut stage2 = Stage2::default();
    let answer = check_indexed(
        &mut pool,
        &index,
        &Model::new(),
        cond,
        Budget::default(),
        &mut stage2,
    );
    if let Feasibility::Feasible(model) = &answer {
        assert!(satisfies(&pool, model, &path, cond));
    }
    (answer, stage2.exact_unsat)
}

#[test]
fn a_branch_on_a_library_high_word_is_checked_as_the_product_it_computes() {
    let (answer, refuted) = a_library_high_word_is_nonzero(128);
    assert!(matches!(answer, Feasibility::Infeasible), "{answer:?}");
    assert_eq!(refuted, 1);
    // One bit more and the product can pass the word.
    let (answer, _) = a_library_high_word_is_nonzero(129);
    assert!(!matches!(answer, Feasibility::Infeasible), "{answer:?}");
}

/// One comparison of the key a mapping hashes, or of the hash, with an entry's.
#[derive(Clone, Copy, Debug)]
struct KeyFact {
    of: KeyTerm,
    entry: usize,
    holds: bool,
}

#[derive(Clone, Copy, Debug)]
enum KeyTerm {
    Key,
    /// The key cleaned to an address, as Solidity compares it.
    Masked,
    Hash,
}

const ENTRIES: [u64; 3] = [0x1111, 0x2222, 0x3333];

/// A mapping's slot under the key `x`, or its low 160 bits, and those of its entries.
struct Mapping {
    x: ExprId,
    masked: ExprId,
    hash: ExprId,
    hashes: [ExprId; 3],
}

fn mapping(pool: &mut ExprPool, masked_key: bool) -> Mapping {
    let x = pool.var("x", WORD).unwrap();
    let mask = pool.word((U256::from(1u8) << 160usize) - U256::from(1u8));
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    let slot = pool.word(U256::from(5u8));
    let mut bytes = Vec::new();
    for word in [if masked_key { masked } else { x }, slot] {
        for byte in (0..32u16).rev() {
            bytes.push(pool.extract(byte * 8 + 7, byte * 8, word).unwrap());
        }
    }
    let hash = pool.keccak(&bytes).unwrap();
    let hashes = ENTRIES.map(|entry| {
        let mut input = U256::from(entry).to_be_bytes::<32>().to_vec();
        input.extend(U256::from(5u8).to_be_bytes::<32>());
        let value = pool.keccak_bytes(&input);
        pool.word(value)
    });
    Mapping {
        x,
        masked,
        hash,
        hashes,
    }
}

/// The path found one of two entries, and the key is neither's.
#[test]
fn ruling_out_every_entry_a_flag_was_read_from_ends_the_path() {
    for masked_key in [false, true] {
        let mut pool = ExprPool::new();
        let Mapping {
            x,
            masked,
            hash,
            hashes: [first, second, _],
        } = mapping(&mut pool, masked_key);
        let key = if masked_key { masked } else { x };
        let [is_first, is_second] = [first, second].map(|entry| pool.eq(hash, entry).unwrap());
        let found = pool.or(is_first, is_second).unwrap();
        let [not_first, not_second] = [ENTRIES[0], ENTRIES[1]].map(|entry| {
            let entry = pool.word(U256::from(entry));
            let equal = pool.eq(key, entry).unwrap();
            pool.not(equal).unwrap()
        });
        let mut index = PathIndex::default();
        index.catch_up(&mut pool, &[found, not_first]);
        let answer = check_indexed(
            &mut pool,
            &index,
            &Model::new(),
            not_second,
            Budget::default(),
            &mut Stage2::default(),
        );
        assert!(matches!(answer, Feasibility::Infeasible), "{answer:?}");
    }
}

fn key_fact() -> impl Strategy<Value = KeyFact> {
    let of = prop_oneof![
        Just(KeyTerm::Key),
        Just(KeyTerm::Masked),
        Just(KeyTerm::Hash)
    ];
    (of, 0usize..3, any::<bool>()).prop_map(|(of, entry, holds)| KeyFact { of, entry, holds })
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(1024))]

    /// Ruling a mapping's entries in and out never rules out a key that is there: the
    /// entries' keys, another key, and each with bits above an address are all tried.
    #[test]
    fn eliminating_a_mappings_keys_keeps_every_real_one(
        found in prop::collection::vec(0usize..3, 0..3),
        facts in prop::collection::vec(key_fact(), 0..5),
        cond in key_fact(),
        masked_key in any::<bool>(),
        witness in 0usize..8,
    ) {
        let mut pool = ExprPool::new();
        let Mapping { x, masked, hash, hashes } = mapping(&mut pool, masked_key);
        let build = |pool: &mut ExprPool, fact: KeyFact| {
            let entry = pool.word(U256::from(ENTRIES[fact.entry]));
            let equal = match fact.of {
                KeyTerm::Key => pool.eq(x, entry),
                KeyTerm::Masked => pool.eq(masked, entry),
                KeyTerm::Hash => pool.eq(hash, hashes[fact.entry]),
            }
            .unwrap();
            if fact.holds { equal } else { pool.not(equal).unwrap() }
        };
        let mut path = Vec::new();
        // The entry a flag was read from: one of these.
        let mut any = None;
        for entry in found {
            let one = pool.eq(hash, hashes[entry]).unwrap();
            any = Some(any.map_or(one, |others| pool.or(others, one).unwrap()));
        }
        path.extend(any);
        path.extend(facts.into_iter().map(|fact| build(&mut pool, fact)));
        let cond = build(&mut pool, cond);
        path.retain(|&conjunct| pool.bool_value(conjunct) != Some(true));
        let high = U256::from(1u8) << 200usize;
        let keys: Vec<U256> = ENTRIES
            .iter()
            .chain([&0x4444u64])
            .flat_map(|&entry| [U256::from(entry), U256::from(entry) | high])
            .collect();
        let models: Vec<Model> = keys.iter().map(|&key| model_of_word(&pool, x, key)).collect();
        let mut index = PathIndex::default();
        index.catch_up(&mut pool, &path);
        let answer = check_indexed(
            &mut pool,
            &index,
            &models[witness],
            cond,
            Budget::default(),
            &mut Stage2::default(),
        );
        if matches!(answer, Feasibility::Infeasible) {
            for (key, model) in keys.iter().zip(&models) {
                prop_assert!(!satisfies(&pool, model, &path, cond), "{key:#x} is there");
            }
        }
    }
}

fn model_of_word(pool: &ExprPool, id: ExprId, value: U256) -> Model {
    let mut model = Model::new();
    let var = pool.free_vars(id).into_iter().next().unwrap();
    model.assign(pool, var, Value::word(value)).unwrap();
    model
}
