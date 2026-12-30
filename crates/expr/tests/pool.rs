#![allow(
    clippy::many_single_char_names,
    reason = "short names mirror the algebra under test"
)]

use Arg::{C, Max, X, Y};
use BinOp::{
    Add, And, Byte, Div, Exp, Mod, Mul, Or, SDiv, SMod, Sar, Shl, Shr, SignExtend, Sub, Xor,
};
use Expect::{Const, Kept, Operand};
use alloy_primitives::U256;
use ouroboros_expr::{
    ArrayValue, BinOp, ExprId, ExprPool, Model, Node, Positions, Sort, SortError, Value, VarId,
    Width, eval, evm,
};

const WORD: Sort = Sort::BitVec(Width::WORD);
const BYTE: Sort = Sort::BitVec(Width::BYTE);
const MEM: Sort = Sort::Array {
    index: Width::WORD,
    value: Width::BYTE,
};

fn w(x: u64) -> U256 {
    U256::from(x)
}

#[test]
fn equal_structure_gets_one_id() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    assert_eq!(pool.var("x", WORD).unwrap(), x);
    let a = pool.bin(BinOp::Add, x, y).unwrap();
    let b = pool.bin(BinOp::Add, y, x).unwrap();
    assert_eq!(a, b, "commutative operands are ordered");
    let c = pool.bin(BinOp::Sub, x, y).unwrap();
    let d = pool.bin(BinOp::Sub, y, x).unwrap();
    assert_ne!(c, d, "non-commutative operands keep their order");
    let len = pool.len();
    pool.bin(BinOp::Add, x, y).unwrap();
    assert_eq!(pool.len(), len, "rebuilding allocates nothing");
}

#[test]
fn identities_fold_without_new_nodes() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let zero = pool.word(U256::ZERO);
    let one = pool.word(w(1));
    assert_eq!(pool.bin(BinOp::Add, x, zero).unwrap(), x);
    assert_eq!(pool.bin(BinOp::Mul, one, x).unwrap(), x);
    let diff = pool.bin(BinOp::Sub, x, x).unwrap();
    assert_eq!(pool.const_value(diff), Some(U256::ZERO));
    let quotient = pool.bin(BinOp::Div, x, zero).unwrap();
    assert_eq!(pool.const_value(quotient), Some(U256::ZERO));
    let big = pool.word(w(256));
    let shifted = pool.bin(BinOp::Shl, big, x).unwrap();
    assert_eq!(pool.const_value(shifted), Some(U256::ZERO));
    let not_not = pool.bv_not(x).and_then(|n| pool.bv_not(n)).unwrap();
    assert_eq!(not_not, x);
}

#[test]
fn boolean_simplifications() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let c = pool.ult(x, y).unwrap();
    let not_c = pool.not(c).unwrap();
    assert_eq!(pool.not(not_c).unwrap(), c);
    let both = pool.and(c, not_c).unwrap();
    assert_eq!(pool.bool_value(both), Some(false));
    let either = pool.or(c, not_c).unwrap();
    assert_eq!(pool.bool_value(either), Some(true));
    let t = pool.bool_const(true);
    let f = pool.bool_const(false);
    assert_eq!(pool.eq(t, f).unwrap(), f);
    assert_eq!(pool.ite(c, t, f).unwrap(), c);
    assert_eq!(pool.ite(c, f, t).unwrap(), not_c);
    assert_eq!(pool.ite(c, x, x).unwrap(), x);
    assert_eq!(pool.ite(not_c, x, y).unwrap(), pool.ite(c, y, x).unwrap());
    let less = pool.ult(x, x).unwrap();
    assert_eq!(pool.bool_value(less), Some(false));
    let same = pool.eq(x, x).unwrap();
    assert_eq!(pool.bool_value(same), Some(true));
}

/// A choice inside an arm of a choice on the same condition takes that arm's side, also
/// when written on the negation: merging `a && b` tests `a` again inside `a`'s arm, and
/// the folded form is what lets `ite(a, 0, ite(b, 0, 1)) != 0` become `!(a || b)`.
#[test]
fn a_choice_on_the_same_condition_inside_an_arm_folds() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let c = pool.ult(x, y).unwrap();
    let not_c = pool.not(c).unwrap();
    let inner = pool.ite(c, x, y).unwrap();
    let on_negation = pool.ite(not_c, y, x).unwrap();
    let flat = pool.ite(c, x, z).unwrap();
    for inner in [inner, on_negation] {
        assert_eq!(pool.ite(c, inner, z).unwrap(), flat);
    }
    let flat = pool.ite(c, z, y).unwrap();
    assert_eq!(pool.ite(c, z, inner).unwrap(), flat);
    let zero = pool.word(U256::ZERO);
    let one = pool.word(U256::from(1u8));
    let d = pool.ult(y, x).unwrap();
    let then = pool.ite(c, zero, one).unwrap();
    let other = pool.ite(d, zero, one).unwrap();
    let merged = pool.ite(c, then, other).unwrap();
    let holds = pool.eq(zero, merged).and_then(|e| pool.not(e)).unwrap();
    let neither = pool.or(c, d).and_then(|e| pool.not(e)).unwrap();
    assert_eq!(holds, neither, "{:?}", pool.node(holds));
}

#[test]
fn select_skips_provably_different_stores() {
    let mut pool = ExprPool::new();
    let mem = pool.var("mem", MEM).unwrap();
    let a = pool.var("a", BYTE).unwrap();
    let b = pool.var("b", BYTE).unwrap();
    let i = pool.var("i", WORD).unwrap();
    let (one, two) = (pool.word(w(1)), pool.word(w(2)));
    let stored = pool.store(mem, one, a).unwrap();
    let stored = pool.store(stored, two, b).unwrap();
    assert_eq!(pool.select(stored, one).unwrap(), a);
    assert_eq!(pool.select(stored, two).unwrap(), b);
    let three = pool.word(w(3));
    let past = pool.select(stored, three).unwrap();
    assert_eq!(
        *pool.node(past),
        Node::Select {
            array: mem,
            index: three
        }
    );
    let symbolic = pool.select(stored, i).unwrap();
    assert_eq!(
        *pool.node(symbolic),
        Node::Select {
            array: stored,
            index: i
        }
    );

    let overwritten = pool.store(stored, two, a).unwrap();
    let Node::Store {
        array,
        index: _,
        value: _,
    } = *pool.node(overwritten)
    else {
        panic!("store builds a store");
    };
    assert_eq!(
        *pool.node(array),
        Node::Store {
            array: mem,
            index: one,
            value: a
        }
    );

    let zero_byte = pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
    let blank = pool.const_array(Width::WORD, zero_byte).unwrap();
    assert_eq!(pool.select(blank, i).unwrap(), zero_byte);
}

#[test]
fn extract_sees_through_concat_and_zero_extend() {
    let mut pool = ExprPool::new();
    let hi = pool.var("hi", BYTE).unwrap();
    let lo = pool.var("lo", BYTE).unwrap();
    let both = pool.concat(hi, lo).unwrap();
    assert_eq!(pool.extract(15, 8, both).unwrap(), hi);
    assert_eq!(pool.extract(7, 0, both).unwrap(), lo);
    let wide = pool.zero_extend(248, lo).unwrap();
    assert_eq!(pool.extract(7, 0, wide).unwrap(), lo);
    let top = pool.extract(255, 8, wide).unwrap();
    assert_eq!(pool.const_value(top), Some(U256::ZERO));
    let inner = pool.extract(11, 4, both).unwrap();
    let nested = pool.extract(3, 0, inner).unwrap();
    assert_eq!(pool.extract(7, 4, lo).unwrap(), nested);
}

#[test]
fn extract_sees_through_a_mask_that_keeps_its_bits() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", Sort::BitVec(Width::WORD)).unwrap();
    let owner = pool
        .var("owner", Sort::BitVec(Width::new(32).unwrap()))
        .unwrap();
    // `x` written four bytes past a word boundary, over another argument's low bytes.
    let high = pool.extract(255, 32, x).unwrap();
    let written = pool.concat(owner, high).unwrap();
    let mask = pool.word((U256::from(1u8) << 224) - U256::from(1u8));
    let masked = pool.bin(BinOp::And, written, mask).unwrap();
    let read = pool.extract(223, 0, masked).unwrap();
    let low = pool.extract(31, 0, x).unwrap();
    assert_eq!(pool.concat(read, low), Ok(x));
    // One bit past the mask is 0, whatever `owner` holds.
    let past = pool.extract(224, 0, masked).unwrap();
    let unmasked = pool.extract(224, 0, written).unwrap();
    assert_ne!(past, unmasked);
}

#[test]
fn extract_sees_known_zero_bits_through_masked_merges() {
    let mut pool = ExprPool::new();
    let old = pool.var("old", WORD).unwrap();
    // As solc writes a selector over a word of memory holding a symbolic argument.
    let thirty_two = pool.word(w(32));
    let shifted = pool.bin(BinOp::Shr, thirty_two, old).unwrap();
    let low = pool.word((U256::from(1u8) << 224usize) - U256::from(1u8));
    let kept = pool.bin(BinOp::And, shifted, low).unwrap();
    let selector = pool.word(U256::from(0x1234_5678_u32) << 224usize);
    let merged = pool.bin(BinOp::Or, kept, selector).unwrap();
    for (byte, expected) in [0x12u64, 0x34, 0x56, 0x78].into_iter().enumerate() {
        let hi = 255 - 8 * u16::try_from(byte).unwrap();
        let extracted = pool.extract(hi, hi - 7, merged).unwrap();
        assert_eq!(
            pool.const_value(extracted),
            Some(w(expected)),
            "byte {byte}"
        );
    }
    // Below the selector, the old word's bits are still there.
    let below = pool.extract(223, 216, merged).unwrap();
    assert_eq!(pool.const_value(below), None);
    // A mask clearing the range clears it; one that doesn't, doesn't.
    let high = pool.word(U256::MAX << 128usize);
    let top = pool.bin(BinOp::And, old, high).unwrap();
    let cleared = pool.extract(127, 0, top).unwrap();
    assert_eq!(pool.const_value(cleared), Some(U256::ZERO));
    let kept_top = pool.extract(255, 120, top).unwrap();
    assert_eq!(pool.const_value(kept_top), None);
    // Shifted-in bits are zero: shl clears the low ones, shr the high ones.
    let left = pool.bin(BinOp::Shl, thirty_two, old).unwrap();
    let low_byte = pool.extract(31, 24, left).unwrap();
    assert_eq!(pool.const_value(low_byte), Some(U256::ZERO));
    let not_shifted_in = pool.extract(32, 25, left).unwrap();
    assert_eq!(pool.const_value(not_shifted_in), None);
    let right_top = pool.extract(255, 224, shifted).unwrap();
    assert_eq!(pool.const_value(right_top), Some(U256::ZERO));
    let right_next = pool.extract(224, 223, shifted).unwrap();
    assert_eq!(pool.const_value(right_next), None);
    // Known zeros a few nodes down: a merge of two masked words, masked again.
    let y = pool.var("y", WORD).unwrap();
    let masked_y = pool.bin(BinOp::And, y, low).unwrap();
    let both = pool.bin(BinOp::Or, kept, masked_y).unwrap();
    let z = pool.var("z", WORD).unwrap();
    let deep = pool.bin(BinOp::And, both, z).unwrap();
    let deep_top = pool.extract(255, 248, deep).unwrap();
    assert_eq!(pool.const_value(deep_top), Some(U256::ZERO));
    // Concatenations, at the boundary between their halves.
    let short = Sort::BitVec(Width::new(16).unwrap());
    let x8 = pool.var("x8", BYTE).unwrap();
    let zero8 = pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
    let low_zero = pool.concat(x8, zero8).unwrap();
    let straddling = pool.extract(8, 1, low_zero).unwrap();
    assert_eq!(pool.const_value(straddling), None, "bit 8 is x8's");
    let below_x8 = pool.extract(7, 0, low_zero).unwrap();
    assert_eq!(pool.const_value(below_x8), Some(U256::ZERO));
    let high_nibble = pool.bv_const(w(0xf0), Width::BYTE).unwrap();
    let upper_const = pool.concat(high_nibble, x8).unwrap();
    let y16 = pool.var("y16", short).unwrap();
    let masked16 = pool.bin(BinOp::And, upper_const, y16).unwrap();
    let low_nibble_of_upper = pool.extract(11, 8, masked16).unwrap();
    assert_eq!(pool.const_value(low_nibble_of_upper), Some(U256::ZERO));
    let high_nibble_of_upper = pool.extract(15, 12, masked16).unwrap();
    assert_eq!(pool.const_value(high_nibble_of_upper), None);
}

#[test]
fn a_masked_word_stored_byte_by_byte_reads_back_as_itself() {
    let mut pool = ExprPool::new();
    let v = pool.var("v", WORD).unwrap();
    let byte_mask = pool.word(w(0xff));
    let masked = pool.bin(BinOp::And, v, byte_mask).unwrap();
    // As memory stores the word, one byte at a time, and a load joins them.
    let mut word = None;
    for hi in (7..256u16).rev().step_by(8) {
        let byte = pool.extract(hi, hi - 7, masked).unwrap();
        word = Some(match word {
            None => byte,
            Some(high) => pool.concat(high, byte).unwrap(),
        });
    }
    assert_eq!(word, Some(masked));
    // Without known zeros above, the low slice stays an extension.
    let low = pool.extract(7, 0, v).unwrap();
    let extended = pool.zero_extend(248, low).unwrap();
    assert_ne!(extended, v);
    // Known zeros above only some of the bits aren't enough.
    let wide_mask = pool.word(w(0xffff));
    let wider = pool.bin(BinOp::And, v, wide_mask).unwrap();
    let low = pool.extract(7, 0, wider).unwrap();
    let extended = pool.zero_extend(248, low).unwrap();
    assert_ne!(extended, wider);
}

#[test]
fn adjacent_slices_concatenate_back() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut word = pool.extract(255, 248, x).unwrap();
    for byte in 1..32u16 {
        let hi = 255 - 8 * byte;
        let next = pool.extract(hi, hi - 7, x).unwrap();
        word = pool.concat(word, next).unwrap();
    }
    assert_eq!(word, x);

    // Slices that aren't adjacent, or come from different values, stay a concat.
    let y = pool.var("y", WORD).unwrap();
    let top = pool.extract(255, 248, x).unwrap();
    let gap = pool.extract(239, 232, x).unwrap();
    let other = pool.extract(247, 240, y).unwrap();
    let swapped = pool.extract(247, 240, x).unwrap();
    for (hi, lo) in [(top, gap), (top, other), (swapped, top)] {
        let joined = pool.concat(hi, lo).unwrap();
        assert_eq!(*pool.node(joined), Node::Concat(hi, lo));
    }
}

#[test]
fn sort_errors() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let b = pool.var("b", BYTE).unwrap();
    let c = pool.var("c", Sort::Bool).unwrap();
    let mem = pool.var("mem", MEM).unwrap();
    assert!(matches!(
        pool.bin(BinOp::Add, x, b),
        Err(SortError::Mismatch { .. })
    ));
    assert!(matches!(
        pool.bin(BinOp::Div, b, b),
        Err(SortError::Expected { .. })
    ));
    assert!(matches!(pool.and(x, c), Err(SortError::Expected { .. })));
    assert!(matches!(pool.ite(c, x, b), Err(SortError::Mismatch { .. })));
    assert!(matches!(pool.ite(x, x, x), Err(SortError::Expected { .. })));
    assert!(matches!(pool.eq(mem, mem), Err(SortError::Expected { .. })));
    assert!(matches!(
        pool.var("x", BYTE),
        Err(SortError::VarRedeclared { .. })
    ));
    assert!(matches!(
        pool.bv_const(w(256), Width::BYTE),
        Err(SortError::ConstTooWide { .. })
    ));
    assert!(matches!(
        pool.extract(256, 0, x),
        Err(SortError::Extract { .. })
    ));
    assert!(matches!(
        pool.extract(3, 4, x),
        Err(SortError::Extract { .. })
    ));
    assert!(matches!(
        pool.concat(x, b),
        Err(SortError::Width { bits: 264 })
    ));
    assert!(matches!(
        pool.zero_extend(1, x),
        Err(SortError::Width { bits: 257 })
    ));
    assert!(matches!(
        pool.select(mem, b),
        Err(SortError::Mismatch { .. })
    ));
    assert!(matches!(
        pool.store(mem, x, x),
        Err(SortError::Mismatch { .. })
    ));
    assert!(matches!(pool.select(x, x), Err(SortError::Expected { .. })));
    let f = pool.declare_fun("f", vec![WORD], WORD).unwrap();
    assert!(matches!(
        pool.apply(f, &[x, x]),
        Err(SortError::Arity { .. })
    ));
    assert!(matches!(
        pool.apply(f, &[b]),
        Err(SortError::Mismatch { .. })
    ));

    let var = pool.free_vars(x)[0];
    let mut model = Model::new();
    assert!(model.assign(&pool, var, Value::Bool(true)).is_err());
    assert!(
        model
            .assign(
                &pool,
                var,
                Value::Bv {
                    value: w(1),
                    width: Width::BYTE
                }
            )
            .is_err()
    );
    let byte_var = pool.free_vars(b)[0];
    assert!(matches!(
        model.assign(
            &pool,
            byte_var,
            Value::Bv {
                value: w(256),
                width: Width::BYTE
            }
        ),
        Err(SortError::ConstTooWide { .. })
    ));
    assert!(model.define(&pool, f, vec![], Value::word(w(1))).is_err());
}

#[test]
fn deep_chains_do_not_overflow_the_stack() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(w(1));
    let mut chain = x;
    for _ in 0..1_000_000 {
        chain = pool.bin(BinOp::Add, chain, one).unwrap();
    }
    let mut model = Model::new();
    model
        .assign(&pool, pool.free_vars(x)[0], Value::word(w(5)))
        .unwrap();
    assert_eq!(eval(&pool, &model, chain), Value::word(w(1_000_005)));
    assert_eq!(pool.free_vars(chain).len(), 1);
}

#[test]
fn shared_subterms_are_visited_once() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mut doubled = x;
    for _ in 0..10_000 {
        doubled = pool.bin(BinOp::Add, doubled, doubled).unwrap();
    }
    assert_eq!(pool.reachable(doubled).len(), 10_001);

    let mut small = x;
    for _ in 0..100 {
        small = pool.bin(BinOp::Add, small, small).unwrap();
    }
    let mut model = Model::new();
    model
        .assign(&pool, pool.free_vars(x)[0], Value::word(w(3)))
        .unwrap();
    assert_eq!(eval(&pool, &model, small), Value::word(w(3) << 100));
    assert_eq!(eval(&pool, &model, doubled), Value::word(U256::ZERO));
}

#[test]
fn unassigned_inputs_evaluate_to_zero() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mem = pool.var("mem", MEM).unwrap();
    let f = pool.declare_fun("f", vec![WORD], WORD).unwrap();
    let fx = pool.apply(f, &[x]).unwrap();
    let read = pool.select(mem, x).unwrap();
    let model = Model::new();
    assert_eq!(eval(&pool, &model, fx), Value::word(U256::ZERO));
    assert_eq!(
        eval(&pool, &model, read),
        Value::Bv {
            value: U256::ZERO,
            width: Width::BYTE
        }
    );
}

#[test]
fn a_new_pool_is_empty_and_counts_nodes() {
    let mut pool = ExprPool::new();
    assert!(pool.is_empty());
    assert_eq!(pool.len(), 0);
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    pool.bin(BinOp::Add, x, y).unwrap();
    assert!(!pool.is_empty());
    assert_eq!(pool.len(), 3);
    let var = pool.free_vars(x)[0];
    assert_eq!(pool.var_name(var), "x");
}

#[test]
fn sorts_display_their_widths() {
    assert_eq!(Sort::Bool.to_string(), "Bool");
    assert_eq!(WORD.to_string(), "BitVec(256)");
    assert_eq!(MEM.to_string(), "Array(256 -> 8)");
}

/// What a simplification must produce: one of its operands, a constant, or a new node.
enum Expect {
    Operand(usize),
    Const(U256),
    Kept,
}

/// An operand of a simplification case: one of two variables, or a constant.
#[derive(Clone, Copy)]
enum Arg {
    X,
    Y,
    C(u64),
    Max,
}

#[test]
fn each_simplification_rule_fires_only_on_its_pattern() {
    let cases: &[(BinOp, Arg, Arg, Expect)] = &[
        (Add, C(0), X, Operand(1)),
        (Shl, C(0), X, Operand(1)),
        (Shr, C(0), X, Operand(1)),
        (Sar, C(0), X, Operand(1)),
        (Sub, C(0), X, Kept),
        (Add, X, C(0), Operand(0)),
        (Sub, X, C(0), Operand(0)),
        (Xor, X, C(0), Operand(0)),
        (Or, X, C(0), Operand(0)),
        (Sub, X, X, Const(U256::ZERO)),
        (Xor, X, X, Const(U256::ZERO)),
        (Sub, X, Y, Kept),
        (Xor, X, Y, Kept),
        (Mul, C(0), X, Const(U256::ZERO)),
        (Mul, X, C(0), Const(U256::ZERO)),
        (And, C(0), X, Const(U256::ZERO)),
        (And, X, C(0), Const(U256::ZERO)),
        (Mul, C(1), X, Operand(1)),
        (Mul, X, C(1), Operand(0)),
        (Div, X, C(1), Operand(0)),
        (SDiv, X, C(1), Operand(0)),
        (Div, C(1), X, Kept),
        (Mul, C(2), X, Kept),
        (And, Max, X, Operand(1)),
        (And, X, Max, Operand(0)),
        (And, X, X, Operand(0)),
        (Or, X, X, Operand(0)),
        (And, X, Y, Kept),
        (Or, X, Y, Kept),
        (Or, C(0), X, Operand(1)),
        (Xor, C(0), X, Operand(1)),
        (Or, Max, X, Const(U256::MAX)),
        (Or, X, Max, Const(U256::MAX)),
        (Or, C(1), X, Kept),
        (Div, C(0), X, Const(U256::ZERO)),
        (Div, X, C(0), Const(U256::ZERO)),
        (SDiv, C(0), X, Const(U256::ZERO)),
        (SDiv, X, C(0), Const(U256::ZERO)),
        (Mod, C(0), X, Const(U256::ZERO)),
        (Mod, X, C(0), Const(U256::ZERO)),
        (SMod, C(0), X, Const(U256::ZERO)),
        (SMod, X, C(0), Const(U256::ZERO)),
        (Mod, X, C(1), Const(U256::ZERO)),
        (Mod, C(1), X, Kept),
        (Mod, X, C(2), Kept),
        (Mod, X, X, Const(U256::ZERO)),
        (SMod, X, X, Const(U256::ZERO)),
        (Div, X, X, Kept),
        (Mod, X, Y, Kept),
        (Exp, X, C(0), Const(w(1))),
        (Exp, C(1), X, Const(w(1))),
        (Exp, X, C(1), Operand(0)),
        (Exp, C(0), X, Kept),
        (Exp, X, C(2), Kept),
        (Shl, C(256), X, Const(U256::ZERO)),
        (Shr, C(300), X, Const(U256::ZERO)),
        (Shl, C(255), X, Kept),
        (Shr, C(255), X, Kept),
        (Sar, C(256), X, Kept),
        (Shl, X, C(0), Const(U256::ZERO)),
        (Shr, X, C(0), Const(U256::ZERO)),
        (Sar, X, C(0), Const(U256::ZERO)),
        (Byte, X, C(0), Const(U256::ZERO)),
        (Shl, X, C(1), Kept),
        (Byte, C(32), X, Const(U256::ZERO)),
        (Byte, C(31), X, Kept),
        (SignExtend, C(31), X, Operand(1)),
        (SignExtend, C(30), X, Kept),
        (SignExtend, X, C(0), Kept),
    ];
    for (op, a, b, expect) in cases {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let y = pool.var("y", WORD).unwrap();
        let mut arg = |arg: Arg| match arg {
            X => x,
            Y => y,
            C(c) => pool.word(w(c)),
            Max => pool.word(U256::MAX),
        };
        let (a, b) = (arg(*a), arg(*b));
        let result = pool.bin(*op, a, b).unwrap();
        let operands = [a, b];
        match expect {
            Operand(i) => assert_eq!(result, operands[*i], "{op:?}"),
            Const(c) => assert_eq!(pool.const_value(result), Some(*c), "{op:?}"),
            Kept => assert!(
                pool.const_value(result).is_none() && result != a && result != b,
                "{op:?} should not simplify"
            ),
        }
    }
}

#[test]
fn narrow_all_ones_is_the_width_mask() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", BYTE).unwrap();
    let ones = pool.bv_const(w(0xff), Width::BYTE).unwrap();
    assert_eq!(pool.bin(BinOp::And, ones, x).unwrap(), x);
    assert_eq!(pool.bin(BinOp::Or, x, ones).unwrap(), ones);
    assert_eq!(pool.ult(ones, x).unwrap(), pool.bool_const(false));
    let below = pool.bv_const(w(0xfe), Width::BYTE).unwrap();
    let kept = pool.ult(below, x).unwrap();
    assert_eq!(pool.bool_value(kept), None);
}

#[test]
fn ult_folds_only_impossible_comparisons() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let (zero, max) = (pool.word(U256::ZERO), pool.word(U256::MAX));
    let no = pool.bool_const(false);
    assert_eq!(pool.ult(x, zero).unwrap(), no);
    assert_eq!(pool.ult(max, x).unwrap(), no);
    assert_eq!(pool.ult(x, x).unwrap(), no);
    for (a, b) in [(zero, x), (x, max)] {
        let kept = pool.ult(a, b).unwrap();
        assert_eq!(pool.bool_value(kept), None);
    }
}

#[test]
fn upper_bounds_follow_the_operators() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let b = pool.var("b", BYTE).unwrap();
    let c = pool.var("c", Sort::Bool).unwrap();
    let [k3, k8, k300] = [3, 8, 300].map(|k| pool.word(w(k)));
    assert_eq!(pool.upper_bound(x), U256::MAX);
    assert_eq!(pool.upper_bound(b), w(0xff));
    let masked = pool.bin(BinOp::And, x, k300).unwrap();
    let wide = pool.zero_extend(248, b).unwrap();
    let two_bits = pool.extract(1, 0, k3).unwrap();
    let low_half = pool.extract(15, 0, masked).unwrap();
    let cases = [
        (masked, w(300)),
        (pool.bin(BinOp::Add, masked, k8).unwrap(), w(308)),
        (pool.bin(BinOp::Add, masked, x).unwrap(), U256::MAX),
        (pool.bin(BinOp::Div, masked, y).unwrap(), w(300)),
        (pool.bin(BinOp::Mod, x, k8).unwrap(), w(7)),
        (pool.bin(BinOp::Mod, masked, y).unwrap(), w(300)),
        (pool.bin(BinOp::Shr, x, masked).unwrap(), w(300)),
        (pool.bin(BinOp::Byte, x, y).unwrap(), w(0xff)),
        (pool.bin(BinOp::Sub, masked, k3).unwrap(), U256::MAX),
        (pool.bin(BinOp::Mul, masked, k8).unwrap(), w(2400)),
        (pool.bin(BinOp::Mul, masked, x).unwrap(), U256::MAX),
        (pool.bin(BinOp::Mul, b, b).unwrap(), w(0xff)),
        (pool.clz(x).unwrap(), w(256)),
        (pool.ite(c, masked, k8).unwrap(), w(300)),
        (wide, w(0xff)),
        (pool.extract(7, 0, masked).unwrap(), w(0xff)),
        (pool.extract(15, 8, masked).unwrap(), w(0xff)),
        (pool.concat(b, b).unwrap(), w(0xffff)),
        (pool.concat(two_bits, b).unwrap(), w(0x3ff)),
        (pool.concat(low_half, b).unwrap(), w(0x12cff)),
    ];
    for (expr, bound) in cases {
        assert_eq!(pool.upper_bound(expr), bound, "{:?}", pool.node(expr));
    }
}

#[test]
fn a_sum_of_bounded_addends_is_never_below_either() {
    let mut pool = ExprPool::new();
    let width = Width::new(8).unwrap();
    let v = pool.var("v", Sort::BitVec(width)).unwrap();
    let w = pool.var("w", Sort::BitVec(width)).unwrap();
    let low = pool.bv_const(U256::from(0x7fu8), width).unwrap();
    // At most 127 each: the sum fits in 8 bits.
    let x = pool.bin(BinOp::And, v, low).unwrap();
    let y = pool.bin(BinOp::And, w, low).unwrap();
    let sum = pool.bin(BinOp::Add, x, y).unwrap();
    let no = pool.bool_const(false);
    assert_eq!(pool.ult(sum, x).unwrap(), no);
    assert_eq!(pool.ult(sum, y).unwrap(), no);
    // One more and it can wrap: 128 + 128 is 0.
    let high = pool.bv_const(U256::from(0x80u8), width).unwrap();
    let z = pool.bin(BinOp::And, w, high).unwrap();
    let z = pool.bin(BinOp::Or, z, high).unwrap();
    let wraps = pool.bin(BinOp::Add, v, z).unwrap();
    let kept = pool.ult(wraps, v).unwrap();
    assert!(matches!(pool.node(kept), Node::Ult(a, b) if *a == wraps && *b == v));
    // Unbounded addends are kept too.
    let free = pool.bin(BinOp::Add, v, w).unwrap();
    let kept = pool.ult(free, v).unwrap();
    assert!(matches!(pool.node(kept), Node::Ult(_, _)));
}

#[test]
fn a_mask_drops_the_side_of_an_or_with_no_bit_under_it() {
    let mut pool = ExprPool::new();
    let word = Sort::BitVec(Width::WORD);
    let v = pool.var("v", word).unwrap();
    let w = pool.var("w", word).unwrap();
    let low = pool.bv_const(U256::from(u128::MAX), Width::WORD).unwrap();
    let k128 = pool.bv_const(U256::from(128u8), Width::WORD).unwrap();
    // A packed slot: `v` in the low half, `w` shifted into the high half.
    let v_low = pool.bin(BinOp::And, v, low).unwrap();
    let w_high = pool.bin(BinOp::Shl, k128, w).unwrap();
    for op in [BinOp::Or, BinOp::Xor] {
        for (x, y) in [(v_low, w_high), (w_high, v_low)] {
            let slot = pool.bin(op, x, y).unwrap();
            assert_eq!(pool.bin(BinOp::And, low, slot).unwrap(), v_low);
            assert_eq!(pool.bin(BinOp::And, slot, low).unwrap(), v_low);
        }
    }
    // A field masked to bits the mask doesn't keep drops out too.
    let high = pool
        .bv_const(U256::from(u128::MAX) << 128, Width::WORD)
        .unwrap();
    let w_masked = pool.bin(BinOp::And, w, high).unwrap();
    let slot = pool.bin(BinOp::Or, v, w_masked).unwrap();
    assert_eq!(pool.bin(BinOp::And, low, slot).unwrap(), v_low);
    // A side with one bit under the mask stays.
    let k127 = pool.bv_const(U256::from(127u8), Width::WORD).unwrap();
    let w_overlap = pool.bin(BinOp::Shl, k127, w).unwrap();
    let slot = pool.bin(BinOp::Or, v_low, w_overlap).unwrap();
    let kept = pool.bin(BinOp::And, low, slot).unwrap();
    assert!(matches!(pool.node(kept), Node::Bin(BinOp::And, _, _)));
    assert_ne!(kept, v_low);
}

#[test]
fn a_subtraction_wrapping_above_its_minuend_compares_the_operands() {
    let mut pool = ExprPool::new();
    let width = Width::new(4).unwrap();
    let x = pool.var("x", Sort::BitVec(width)).unwrap();
    let y = pool.var("y", Sort::BitVec(width)).unwrap();
    let z = pool.var("z", Sort::BitVec(width)).unwrap();
    let difference = pool.bin(BinOp::Sub, x, y).unwrap();
    let wraps = pool.ult(x, difference).unwrap();
    assert_eq!(wraps, pool.ult(x, y).unwrap());
    let other = pool.bin(BinOp::Sub, z, y).unwrap();
    let kept = pool.ult(x, other).unwrap();
    assert!(matches!(pool.node(kept), Node::Ult(_, b) if *b == other));
    let &Node::Var(x_var) = pool.node(x) else {
        unreachable!()
    };
    let &Node::Var(y_var) = pool.node(y) else {
        unreachable!()
    };
    for a in 0u8..16 {
        for b in 0u8..16 {
            let mut model = Model::new();
            for (var, value) in [(x_var, a), (y_var, b)] {
                let value = Value::Bv {
                    value: U256::from(value),
                    width,
                };
                model.assign(&pool, var, value).unwrap();
            }
            let expected = a.wrapping_sub(b) & 0xf > a;
            assert_eq!(
                eval(&pool, &model, wraps),
                Value::Bool(expected),
                "{a} - {b}"
            );
        }
    }
}

#[test]
fn ult_folds_when_a_bound_decides_it() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let b = pool.var("b", BYTE).unwrap();
    let byte = pool.zero_extend(248, b).unwrap();
    let [k255, k256] = [255, 256].map(|k| pool.word(w(k)));
    let (yes, no) = (pool.bool_const(true), pool.bool_const(false));
    assert_eq!(pool.ult(byte, k256).unwrap(), yes);
    assert_eq!(pool.ult(k255, byte).unwrap(), no);
    for (a, b) in [(byte, k255), (k256, x), (x, k256)] {
        let kept = pool.ult(a, b).unwrap();
        assert_eq!(pool.bool_value(kept), None);
    }
}

#[test]
fn differences_of_offsets_from_one_base_fold() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let [k3, k5] = [3, 5].map(|k| pool.word(w(k)));
    let x3 = pool.bin(BinOp::Add, x, k3).unwrap();
    let x5 = pool.bin(BinOp::Add, k5, x).unwrap();
    let cases = [
        (x5, x3, w(2)),
        (x3, x5, U256::MAX - w(1)),
        (x5, x, w(5)),
        (x, x5, U256::MAX - w(4)),
        (x, x, U256::ZERO),
    ];
    for (a, b, difference) in cases {
        let folded = pool.bin(BinOp::Sub, a, b).unwrap();
        assert_eq!(pool.const_value(folded), Some(difference));
    }
    let y3 = pool.bin(BinOp::Add, y, k3).unwrap();
    let kept = pool.bin(BinOp::Sub, x3, y3).unwrap();
    assert_eq!(pool.const_value(kept), None);
    let b = pool.var("b", BYTE).unwrap();
    let one = pool.bv_const(w(1), Width::BYTE).unwrap();
    let b1 = pool.bin(BinOp::Add, b, one).unwrap();
    let wrapped = pool.bin(BinOp::Sub, b, b1).unwrap();
    assert_eq!(pool.const_value(wrapped), Some(w(0xff)));
}

/// solc's ABI decoder and a cast each sign-extend an `int24`: the second changes nothing.
#[test]
fn sign_extending_again_from_the_same_or_a_higher_byte_folds() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let [k1, k2, k5] = [1, 2, 5].map(|k| pool.word(w(k)));
    let once = pool.bin(BinOp::SignExtend, k2, x).unwrap();
    for byte in [k2, k5] {
        let again = pool.bin(BinOp::SignExtend, byte, once).unwrap();
        assert_eq!(again, once);
    }
    for byte in [k1, y] {
        let lower = pool.bin(BinOp::SignExtend, byte, once).unwrap();
        assert_ne!(lower, once);
    }
}

#[test]
fn differences_of_offsets_added_one_at_a_time_fold() {
    // Like a field past a field past a symbolic free memory pointer: `(x + 3) + 5`.
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let [k3, k5] = [3, 5].map(|k| pool.word(w(k)));
    let x3 = pool.bin(BinOp::Add, x, k3).unwrap();
    let x35 = pool.bin(BinOp::Add, k5, x3).unwrap();
    let x5 = pool.bin(BinOp::Add, x, k5).unwrap();
    let xy = pool.bin(BinOp::Add, x, y).unwrap();
    let xy3 = pool.bin(BinOp::Add, xy, k3).unwrap();
    let xy35 = pool.bin(BinOp::Add, xy3, k5).unwrap();
    let cases = [
        (x35, x3, w(5)),
        (x35, x, w(8)),
        (x35, x5, w(3)),
        (x3, x35, U256::MAX - w(4)),
        (xy35, xy, w(8)),
    ];
    for (a, b, difference) in cases {
        let folded = pool.bin(BinOp::Sub, a, b).unwrap();
        assert_eq!(pool.const_value(folded), Some(difference));
    }
    // The offsets wrap at the operands' width.
    let b = pool.var("b", BYTE).unwrap();
    let [ff, two] = [0xff, 2].map(|k| pool.bv_const(w(k), Width::BYTE).unwrap());
    let bff = pool.bin(BinOp::Add, b, ff).unwrap();
    let bff2 = pool.bin(BinOp::Add, bff, two).unwrap();
    let wrapped = pool.bin(BinOp::Sub, bff2, b).unwrap();
    assert_eq!(pool.const_value(wrapped), Some(w(1)));
}

#[test]
fn bits_known_through_masks_merges_and_shifts_fold() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let [one, eight, ff, ones_7, length_31, shift_255] =
        [1, 8, 0xff, 0x7f, 62, 255].map(|k| pool.word(w(k)));
    let not_ff = pool.word(U256::MAX ^ w(0xff));
    let not_one = pool.word(U256::MAX ^ w(1));
    // solc's short `bytes` of 31 symbolic bytes: the data over the low byte, which holds
    // twice the length. Both the length and the "long" flag fold.
    let data = pool.bin(BinOp::And, x, not_ff).unwrap();
    let slot = pool.bin(BinOp::Or, data, length_31).unwrap();
    let halved = pool.bin(BinOp::Shr, one, slot).unwrap();
    let length = pool.bin(BinOp::And, halved, ones_7).unwrap();
    assert_eq!(pool.const_value(length), Some(w(31)));
    let long = pool.bin(BinOp::And, slot, one).unwrap();
    assert_eq!(pool.const_value(long), Some(U256::ZERO));
    // A shift clears the bits it shifts in.
    let shifted = pool.bin(BinOp::Shl, eight, x).unwrap();
    let low = pool.bin(BinOp::And, shifted, ff).unwrap();
    assert_eq!(pool.const_value(low), Some(U256::ZERO));
    let halved_x = pool.bin(BinOp::Shr, one, x).unwrap();
    let top = pool.bin(BinOp::Shr, shift_255, halved_x).unwrap();
    assert_eq!(pool.const_value(top), Some(U256::ZERO));
    // Xor and not keep the bits both sides know.
    let [x_odd, y_odd] = [x, y].map(|v| pool.bin(BinOp::Or, v, one).unwrap());
    let both_odd = pool.bin(BinOp::Xor, x_odd, y_odd).unwrap();
    let parity = pool.bin(BinOp::And, both_odd, one).unwrap();
    assert_eq!(pool.const_value(parity), Some(U256::ZERO));
    let even = pool.bin(BinOp::And, x, not_one).unwrap();
    let flipped = pool.bv_not(even).unwrap();
    let low_bit = pool.bin(BinOp::And, flipped, one).unwrap();
    assert_eq!(pool.const_value(low_bit), Some(w(1)));
    // With a bit unknown, nothing folds.
    let unknown = pool.bin(BinOp::And, halved_x, ones_7).unwrap();
    assert_eq!(pool.const_value(unknown), None);
}

#[test]
fn modular_shortcuts() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let [zero, one, two] = [0, 1, 2].map(|c| pool.word(w(c)));
    for n in [zero, one] {
        assert_eq!(pool.addmod(x, y, n).unwrap(), zero);
        assert_eq!(pool.mulmod(x, y, n).unwrap(), zero);
    }
    assert_eq!(pool.mulmod(zero, y, x).unwrap(), zero);
    assert_eq!(pool.mulmod(x, zero, y).unwrap(), zero);
    for result in [
        pool.addmod(x, y, two).unwrap(),
        pool.mulmod(x, y, two).unwrap(),
        pool.addmod(zero, y, x).unwrap(),
        pool.mulmod(one, y, x).unwrap(),
    ] {
        assert_eq!(pool.const_value(result), None);
    }
}

#[test]
fn models_reject_arrays_wider_than_their_sort() {
    let mut pool = ExprPool::new();
    let narrow = Sort::Array {
        index: Width::BYTE,
        value: Width::BYTE,
    };
    let a = pool.var("a", narrow).unwrap();
    let var = pool.free_vars(a)[0];
    let mut model = Model::new();
    let array = |default: u64, entry: Option<(u64, u64)>| {
        let mut array = ArrayValue::constant(Width::BYTE, Width::BYTE, w(default));
        if let Some((k, v)) = entry {
            array.set(w(k), w(v));
        }
        Value::Array(array)
    };
    assert!(
        model
            .assign(&pool, var, array(0xff, Some((0xff, 1))))
            .is_ok()
    );
    for too_wide in [
        array(0x100, None),
        array(0, Some((0x100, 1))),
        array(0, Some((1, 0x100))),
    ] {
        let Err(SortError::Expected { expected: _, found }) = model.assign(&pool, var, too_wide)
        else {
            panic!("an array value wider than its sort was accepted");
        };
        assert_eq!(found, narrow);
    }
}

/// Each store used to clone the whole array below it: 16,000 stores took 26 s in release,
/// and 20,000 ran for minutes here in debug. Shared structure takes well under a second,
/// so a 20 s bound separates the two without tripping on a loaded machine.
#[test]
fn long_store_chains_evaluate_in_near_linear_time() {
    let mut pool = ExprPool::new();
    let mut mem = pool.var("mem", MEM).unwrap();
    let one = pool.bv_const(w(1), Width::BYTE).unwrap();
    for i in 0..20_000 {
        let index = pool.word(w(i));
        mem = pool.store(mem, index, one).unwrap();
    }
    // A symbolic index keeps select() from resolving the read while building it.
    let x = pool.var("x", WORD).unwrap();
    let read = pool.select(mem, x).unwrap();
    let mut model = Model::new();
    model
        .assign(&pool, pool.free_vars(x)[0], Value::word(w(19_999)))
        .unwrap();
    let start = std::time::Instant::now();
    assert_eq!(
        eval(&pool, &model, read),
        Value::Bv {
            value: w(1),
            width: Width::BYTE
        }
    );
    let elapsed = start.elapsed();
    assert!(elapsed.as_secs() < 20, "20,000 stores took {elapsed:?}");
}

#[test]
fn functions_are_declared_once_per_name() {
    let mut pool = ExprPool::new();
    let f = pool.declare_fun("keccak", vec![WORD], WORD).unwrap();
    assert_eq!(pool.declare_fun("keccak", vec![WORD], WORD).unwrap(), f);
    let x = pool.word(w(1));
    let (a, b) = (pool.apply(f, &[x]).unwrap(), pool.apply(f, &[x]).unwrap());
    assert_eq!(a, b);
    for (domain, range) in [(vec![WORD, WORD], WORD), (vec![WORD], BYTE)] {
        assert_eq!(
            pool.declare_fun("keccak", domain.clone(), range),
            Err(SortError::FunRedeclared {
                name: "keccak".to_owned(),
                existing_domain: vec![WORD],
                existing_range: WORD,
                requested_domain: domain,
                requested_range: range,
            })
        );
    }
    let err = pool
        .declare_fun("keccak", vec![WORD, WORD], BYTE)
        .unwrap_err();
    assert_eq!(
        err.to_string(),
        "function keccak already declared as (BitVec(256)) -> BitVec(256), \
         requested (BitVec(256), BitVec(256)) -> BitVec(8)"
    );
}

#[test]
fn fresh_variables_never_alias() {
    let mut pool = ExprPool::new();
    let a = pool.fresh_var("gas", WORD);
    let b = pool.fresh_var("gas", WORD);
    assert_ne!(a, b);
    let a_var = pool.free_vars(a)[0];
    assert_eq!(pool.var_name(a_var), "gas#0");
    assert_eq!(pool.var_sort(a_var), WORD);
    // Asking by the display name gives a new variable, not the fresh one.
    let named = pool.var("gas#0", WORD).unwrap();
    assert_ne!(named, a);
    assert_eq!(pool.var("gas#0", WORD).unwrap(), named);
    let c = pool.fresh_var("gas", BYTE);
    assert_eq!(pool.sort(c), BYTE);
    assert_ne!(c, named);
}

#[test]
fn keccak_of_constants_folds_to_the_hash() {
    let mut pool = ExprPool::new();
    let bytes: Vec<_> = b"abc"
        .iter()
        .map(|&b| pool.bv_const(U256::from(b), Width::BYTE).unwrap())
        .collect();
    let hash = pool.keccak(&bytes).unwrap();
    let expected = U256::from_be_bytes(alloy_primitives::keccak256(b"abc").0);
    assert_eq!(pool.const_value(hash), Some(expected));
    let empty = pool.keccak(&[]).unwrap();
    let expected = U256::from_be_bytes(alloy_primitives::keccak256([]).0);
    assert_eq!(pool.const_value(empty), Some(expected));
}

#[test]
fn keccak_of_symbolic_bytes_evaluates_to_the_hash() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", BYTE).unwrap();
    // 33 bytes: a full word and one more, so two arguments.
    let mut bytes = vec![pool.bv_const(U256::from(7u8), Width::BYTE).unwrap(); 32];
    bytes.push(x);
    let hash = pool.keccak(&bytes).unwrap();
    assert_eq!(pool.const_value(hash), None);
    assert_eq!(
        pool.keccak(&bytes).unwrap(),
        hash,
        "equal inputs give one term"
    );
    let mut model = Model::new();
    let Node::Var(var) = *pool.node(x) else {
        panic!("x is a variable");
    };
    model
        .assign(
            &pool,
            var,
            Value::Bv {
                value: w(9),
                width: Width::BYTE,
            },
        )
        .unwrap();
    let mut input = [7u8; 33];
    input[32] = 9;
    let expected = U256::from_be_bytes(alloy_primitives::keccak256(input).0);
    assert_eq!(eval(&pool, &model, hash), Value::word(expected));
    // Another length is another function.
    let shorter = pool.keccak(&bytes[1..]).unwrap();
    let (Node::Apply { fun: long, .. }, Node::Apply { fun: short, .. }) =
        (*pool.node(hash), *pool.node(shorter))
    else {
        panic!("symbolic hashes are applications");
    };
    assert_ne!(long, short);
}

#[test]
fn keccak_takes_only_bytes() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    assert!(matches!(pool.keccak(&[x]), Err(SortError::Mismatch { .. })));
}

#[test]
fn a_create2_address_stays_one_when_a_path_learns_part_of_its_salt() {
    let mut pool = ExprPool::new();
    let salt = pool.var("salt", WORD).unwrap();
    let known = pool.var("known", WORD).unwrap();
    let bytes = [salt, known].map(|word| pool.extract(7, 0, word).unwrap());
    let hash = pool.keccak(&bytes).unwrap();
    let address = pool.created_address(hash).unwrap();
    let (key, zero) = (pool.word(w(0xbeef)), pool.word(U256::ZERO));
    let mut image = |of: &[ExprId]| {
        let vars = of.iter().map(|&var| {
            let &Node::Var(var) = pool.node(var) else {
                panic!("a variable")
            };
            (var, zero)
        });
        let vars = vars.collect();
        pool.substitute(&[address], &vars).unwrap()[&address]
    };
    let (partly, whole) = (image(&[known]), image(&[known, salt]));
    assert_ne!(partly, address);
    let same = pool.eq(partly, key).unwrap();
    assert_eq!(pool.bool_value(same), Some(false));
    assert!(
        pool.created_addresses()
            .iter()
            .any(|&(made, _)| made == partly)
    );
    // With all of it known the address is a constant, and may be compared as one.
    assert!(pool.const_value(whole).is_some());
}

#[test]
fn a_create2_address_reads_past_writes_at_constants() {
    let mut pool = ExprPool::new();
    let salt = pool.var("salt", WORD).unwrap();
    let byte = pool.extract(7, 0, salt).unwrap();
    let hash = pool.keccak(&[byte]).unwrap();
    let address = pool.created_address(hash).unwrap();
    let zero = pool.word(U256::ZERO);
    let empty = pool.const_array(Width::WORD, zero).unwrap();
    let (key, value) = (pool.word(w(0xbeef)), pool.word(w(7)));
    let balances = pool.store(empty, key, value).unwrap();
    assert_eq!(pool.select(balances, address).unwrap(), zero);
    // Another symbolic key may be the address, so its write stays.
    let other = pool.var("other", WORD).unwrap();
    let written = pool.store(balances, other, value).unwrap();
    assert_ne!(pool.select(written, address).unwrap(), zero);
    let key_eq = pool.eq(address, key).unwrap();
    assert_eq!(pool.bool_value(key_eq), Some(false));
    // Only an address the pool made folds.
    let plain = pool.var("plain", WORD).unwrap();
    let plain_eq = pool.eq(plain, key).unwrap();
    assert_eq!(pool.bool_value(plain_eq), None);
}

/// solc's overflow check for `x * c`, `c == (x * c) / x`, becomes a bound on `x`, with no
/// product or quotient left.
#[test]
fn an_overflow_check_becomes_a_bound() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let c = pool.word(w(1_000_000));
    let product = pool.bin(BinOp::Mul, x, c).unwrap();
    let quotient = pool.bin(BinOp::Div, product, x).unwrap();
    let check = pool.eq(c, quotient).unwrap();
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(x, zero).unwrap();
    let nonzero = pool.not(is_zero).unwrap();
    let limit = pool.word(U256::MAX / w(1_000_000));
    let wraps = pool.ult(limit, x).unwrap();
    let fits = pool.not(wraps).unwrap();
    assert_eq!(check, pool.and(nonzero, fits).unwrap());
    assert_eq!(pool.eq(quotient, c).unwrap(), check, "either side");
}

/// Checked `x * 1` divides `x` by itself, as the product folds first: `1 == x / x` is
/// `x != 0`, so solc's guard `x == 0 || 1 == x / x` is true, and `2 == x / x` is false.
#[test]
fn an_overflow_check_of_a_product_by_one_is_that_the_factor_is_nonzero() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(w(1));
    let product = pool.bin(BinOp::Mul, x, one).unwrap();
    let quotient = pool.bin(BinOp::Div, product, x).unwrap();
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(x, zero).unwrap();
    let check = pool.eq(one, quotient).unwrap();
    assert_eq!(check, pool.not(is_zero).unwrap());
    let guard = pool.or(is_zero, check).unwrap();
    assert_eq!(pool.bool_value(guard), Some(true));
    let two = pool.word(w(2));
    let wrong = pool.eq(two, quotient).unwrap();
    assert_eq!(pool.bool_value(wrong), Some(false));
}

/// With a factor known to fit in 128 bits, a product of it and 10^36 can't wrap, so
/// dividing back gives the factor, and the overflow check is that it isn't zero.
#[test]
fn a_product_that_cant_wrap_divides_back_to_its_factor() {
    let mut pool = ExprPool::new();
    let wide = pool.var("x", WORD).unwrap();
    let low = pool.extract(127, 0, wide).unwrap();
    let x = pool.zero_extend(128, low).unwrap();
    let scale = pool.word(U256::from(10u8).pow(U256::from(36u8)));
    let product = pool.bin(BinOp::Mul, x, scale).unwrap();
    assert_eq!(pool.bin(BinOp::Div, product, scale).unwrap(), x);
    let quotient = pool.bin(BinOp::Div, product, x).unwrap();
    let zero = pool.word(U256::ZERO);
    let is_zero = pool.eq(x, zero).unwrap();
    assert_eq!(
        pool.eq(scale, quotient).unwrap(),
        pool.not(is_zero).unwrap()
    );
    let unbounded = pool.bin(BinOp::Mul, wide, scale).unwrap();
    let divided = pool.bin(BinOp::Div, unbounded, scale).unwrap();
    assert!(
        matches!(pool.node(divided), Node::Bin(BinOp::Div, _, _)),
        "a product that can wrap stays a division"
    );
}

/// solc's checked `acc *= byte` on an `acc` that is itself a product of bytes: the bounds
/// multiply, so each check divides back to its factor, with no division of two unknowns.
#[test]
fn a_product_of_bounded_products_divides_back() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let mask = pool.word(w(0xff));
    let eight = pool.word(w(8));
    let low = pool.bin(BinOp::And, x, mask).unwrap();
    let shifted = pool.bin(BinOp::Shr, eight, x).unwrap();
    let next = pool.bin(BinOp::And, mask, shifted).unwrap();
    let prime = pool.word(w(43));
    let acc = pool.bin(BinOp::Mul, low, prime).unwrap();
    let product = pool.bin(BinOp::Mul, next, acc).unwrap();
    let wider = pool.bin(BinOp::Mul, low, product).unwrap();
    for (product, factor, other) in [(product, acc, next), (wider, product, low)] {
        let quotient = pool.bin(BinOp::Div, product, factor).unwrap();
        let zero = pool.word(U256::ZERO);
        let by_zero = pool.eq(factor, zero).unwrap();
        assert_eq!(quotient, pool.ite(by_zero, zero, other).unwrap());
    }
}

/// A constant compared with an `ite` of constants is the condition, its negation or a
/// constant.
#[test]
fn a_constant_against_constant_arms_is_the_condition() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let cond = pool.ult(x, y).unwrap();
    let (one, two, three) = (pool.word(w(1)), pool.word(w(2)), pool.word(w(3)));
    let ite = pool.ite(cond, one, two).unwrap();
    assert_eq!(pool.eq(one, ite).unwrap(), cond);
    assert_eq!(pool.eq(ite, two).unwrap(), pool.not(cond).unwrap());
    assert_eq!(pool.eq(three, ite).unwrap(), pool.bool_const(false));
}

/// An operation between a choice among constants and a constant applies to each arm, and
/// equal results share one.
#[test]
fn an_operation_with_a_constant_applies_to_each_arm_of_a_choice() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (c, d) = (pool.ult(x, y).unwrap(), pool.ult(y, x).unwrap());
    let [one, two, three, five] = [1, 2, 3, 5].map(|k| pool.word(w(k)));
    let inner = pool.ite(d, one, two).unwrap();
    let tree = pool.ite(c, inner, three).unwrap();
    let sum = pool.bin(BinOp::Add, tree, five).unwrap();
    let [six, seven, eight] = [6, 7, 8].map(|k| pool.word(w(k)));
    let inner_sum = pool.ite(d, six, seven).unwrap();
    assert_eq!(sum, pool.ite(c, inner_sum, eight).unwrap());
    let zero = pool.word(U256::ZERO);
    assert_eq!(pool.bin(BinOp::Mul, zero, tree).unwrap(), zero);
}

/// A comparison of a choice among constants with a constant is the conditions under which
/// it holds: `true` where every arm passes, so a merged word's assert needs no query.
#[test]
fn a_comparison_with_a_choice_of_constants_is_its_conditions() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (c, d) = (pool.ult(x, y).unwrap(), pool.ult(y, x).unwrap());
    let [zero, one, two] = [0, 1, 2].map(|k| pool.word(w(k)));
    let inner = pool.ite(d, one, two).unwrap();
    let tree = pool.ite(c, inner, one).unwrap();
    assert_eq!(pool.ult(zero, tree).unwrap(), pool.bool_const(true));
    assert_eq!(pool.slt(tree, zero).unwrap(), pool.bool_const(false));
    let not_c = pool.not(c).unwrap();
    assert_eq!(pool.eq(tree, one).unwrap(), pool.or(not_c, d).unwrap());
}

/// Two choices on one condition pair their arms: two words merged at one join.
#[test]
fn two_choices_on_one_condition_pair_their_arms() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let c = pool.ult(x, y).unwrap();
    let [one, two, ten, twenty] = [1, 2, 10, 20].map(|k| pool.word(w(k)));
    let small = pool.ite(c, one, two).unwrap();
    let large = pool.ite(c, ten, twenty).unwrap();
    let [eleven, twenty_two] = [11, 22].map(|k| pool.word(w(k)));
    assert_eq!(
        pool.bin(BinOp::Add, small, large).unwrap(),
        pool.ite(c, eleven, twenty_two).unwrap()
    );
}

/// Flags merged under two conditions combine into one choice on both, as solc's checked
/// `**` tests `1 & ite(i < 307, 1, 0) | ...`.
#[test]
fn flags_combine_into_one_choice_on_both_conditions() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let (c, d) = (pool.ult(x, y).unwrap(), pool.ult(y, x).unwrap());
    let [zero, one] = [0, 1].map(|k| pool.word(w(k)));
    let (left, right) = (
        pool.ite(c, one, zero).unwrap(),
        pool.ite(d, one, zero).unwrap(),
    );
    let both = pool.and(c, d).unwrap();
    let either = pool.or(c, d).unwrap();
    assert_eq!(
        pool.bin(BinOp::And, left, right).unwrap(),
        pool.ite(both, one, zero).unwrap()
    );
    assert_eq!(
        pool.bin(BinOp::Or, left, right).unwrap(),
        pool.ite(either, one, zero).unwrap()
    );
}

/// Past the leaf cap an operation on a choice stays one term.
#[test]
fn a_choice_past_the_leaf_cap_stays_one_term() {
    let mut pool = ExprPool::new();
    let mut tree = pool.word(U256::ZERO);
    for k in 1..=16u64 {
        let x = pool.var(&format!("x{k}"), WORD).unwrap();
        let zero = pool.word(U256::ZERO);
        let cond = pool.eq(x, zero).unwrap();
        let value = pool.word(w(k));
        tree = pool.ite(cond, value, tree).unwrap();
    }
    let one = pool.word(w(1));
    let sum = pool.bin(BinOp::Add, tree, one).unwrap();
    assert!(matches!(pool.node(sum), Node::Bin(BinOp::Add, _, _)));
}

/// A choice on `x == k` picks `k` where it would pick `x`, so a merged `x && y`, zero
/// against zero, is `x == 0 || y == 0`.
#[test]
fn a_choice_of_the_word_its_condition_pins_picks_the_constant() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let zero = pool.word(w(0));
    let pinned = pool.eq(zero, x).unwrap();
    let merged = pool.ite(pinned, x, y).unwrap();
    assert_eq!(merged, pool.ite(pinned, zero, y).unwrap());
    let unpinned = pool.not(pinned).unwrap();
    assert_eq!(pool.ite(unpinned, y, x).unwrap(), merged);
    let y_zero = pool.eq(y, zero).unwrap();
    let either = pool.or(pinned, y_zero).unwrap();
    assert_eq!(pool.eq(zero, merged).unwrap(), either);
}

/// The overflow check's bound is exact: at `x = MAX / c` the product fits, one more and it
/// wraps, for constants where the quotient past the wrap comes close to `c`.
#[test]
fn the_overflow_bound_is_exact_at_its_edge() {
    for c in [
        w(2),
        w(3),
        w(1_000_000),
        U256::from(10u8).pow(U256::from(36u8)),
        U256::MAX / w(2),
        U256::MAX,
    ] {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let constant = pool.word(c);
        let product = pool.bin(BinOp::Mul, x, constant).unwrap();
        let quotient = pool.bin(BinOp::Div, product, x).unwrap();
        let check = pool.eq(constant, quotient).unwrap();
        let edge = U256::MAX / c;
        for value in [U256::ZERO, w(1), edge - w(1), edge, edge + w(1), U256::MAX] {
            let Node::Var(var) = pool.node(x) else {
                unreachable!()
            };
            let mut model = Model::new();
            model.assign(&pool, *var, Value::word(value)).unwrap();
            let real = evm::bin(
                BinOp::Div,
                evm::bin(BinOp::Mul, value, c, Width::WORD),
                value,
                Width::WORD,
            ) == c;
            assert_eq!(
                eval(&pool, &model, check),
                Value::Bool(real),
                "c = {c}, x = {value}"
            );
        }
    }
}

/// The values of an offset into a small table: a remainder by a constant, scaled and
/// shifted, and a choice between two such offsets.
#[test]
fn a_tables_offsets_are_listed() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let four = pool.word(w(4));
    let pick = pool.bin(BinOp::Mod, x, four).unwrap();
    let thirty_two = pool.word(w(32));
    let scaled = pool.bin(BinOp::Mul, thirty_two, pick).unwrap();
    let base = pool.word(w(160));
    let offset = pool.bin(BinOp::Add, base, scaled).unwrap();
    assert_eq!(
        pool.values(offset, 16),
        Some(vec![w(160), w(192), w(224), w(256)])
    );
    let mask = pool.word(w(0x21));
    let masked = pool.bin(BinOp::And, x, mask).unwrap();
    assert_eq!(
        pool.values(masked, 16),
        Some(vec![w(0), w(1), w(0x20), w(0x21)])
    );
    let cond = pool.ult(x, four).unwrap();
    let either = pool.ite(cond, masked, base).unwrap();
    assert_eq!(
        pool.values(either, 16),
        Some(vec![w(0), w(1), w(0x20), w(0x21), w(160)])
    );
}

/// No set where a part's values are unknown or there are too many.
#[test]
fn a_set_is_refused_past_its_limit_or_without_one() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    assert_eq!(pool.values(x, 16), None);
    let seventeen = pool.word(w(17));
    let wide = pool.bin(BinOp::Mod, x, seventeen).unwrap();
    assert_eq!(pool.values(wide, 16), None);
    assert_eq!(pool.values(wide, 17).map(|v| v.len()), Some(17));
    let mask = pool.word(w(0x1f));
    let five_bits = pool.bin(BinOp::And, x, mask).unwrap();
    assert_eq!(pool.values(five_bits, 16), None);
    let zero = pool.word(w(0));
    let by_zero = pool.bin(BinOp::Mod, x, zero).unwrap();
    assert_eq!(pool.values(by_zero, 16), Some(vec![w(0)]));
    let one = pool.word(w(1));
    let shifted = pool.bin(BinOp::Add, x, one).unwrap();
    assert_eq!(pool.values(shifted, 16), None);
}

#[test]
fn a_term_added_and_subtracted_cancels() {
    let mut pool = ExprPool::new();
    let amount = pool.var("amount", Sort::BitVec(Width::WORD)).unwrap();
    let thousand = pool.word(U256::from(1000u16));
    let fee = pool.word(U256::from(1u8));
    let lent = pool.bin(BinOp::Sub, thousand, amount).unwrap();
    let repaid = pool.bin(BinOp::Add, amount, fee).unwrap();
    let balance = pool.bin(BinOp::Add, lent, repaid).unwrap();
    assert_eq!(pool.const_value(balance), Some(U256::from(1001u16)));
    let other = pool.var("other", Sort::BitVec(Width::WORD)).unwrap();
    let kept = pool.bin(BinOp::Add, other, amount).unwrap();
    let left = pool.bin(BinOp::Sub, kept, amount).unwrap();
    assert_eq!(left, other);
    let uncancelled = pool.bin(BinOp::Add, other, repaid).unwrap();
    assert!(pool.const_value(uncancelled).is_none());
    assert_ne!(uncancelled, other);
}

#[test]
fn a_hash_equals_only_constants_known_inputs_hash_to() {
    let mut pool = ExprPool::new();
    let byte = pool.var("b", Sort::BitVec(Width::BYTE)).unwrap();
    let input = vec![byte];
    let hash = pool.keccak(&input).unwrap();
    let unseen = pool.word(U256::from(0x1234_5678u32) << 200usize);
    let eq = pool.eq_tested(hash, unseen).unwrap();
    assert_eq!(pool.bool_value(eq), Some(false));
    assert!(pool.assumes_no_preimage(hash, unseen));
    let known = pool.keccak_bytes(b"a");
    let known = pool.word(known);
    let eq = pool.eq_tested(hash, known).unwrap();
    assert_eq!(pool.bool_value(eq), None);
    // A known input of another length can't be this hash's.
    let two = pool.keccak_bytes(b"ab");
    let two = pool.word(two);
    let eq = pool.eq_tested(hash, two).unwrap();
    assert_eq!(pool.bool_value(eq), Some(false));
    // That takes only the hash to have no collisions, not a preimage search.
    assert!(!pool.assumes_no_preimage(hash, two));
    let mut chosen = ExprPool::new();
    chosen.allow_chosen_preimages();
    let byte = chosen.var("b", Sort::BitVec(Width::BYTE)).unwrap();
    let hash = chosen.keccak(&[byte]).unwrap();
    let unseen = chosen.word(U256::from(0x1234_5678u32) << 200usize);
    let eq = chosen.eq_tested(hash, unseen).unwrap();
    assert_eq!(chosen.bool_value(eq), None);
    assert!(!chosen.assumes_no_preimage(hash, unseen));
}

#[test]
fn only_a_hash_the_program_compares_needs_a_known_input() {
    let mut pool = ExprPool::new();
    let key = pool.var("k", Sort::BitVec(Width::BYTE)).unwrap();
    let hash = pool.keccak(&[key]).unwrap();
    let unseen = pool.word(U256::from(0x1234_5678u32) << 200usize);
    // solc tests `hash != unseen` as `hash - unseen`, nonzero.
    let zero = pool.word(U256::ZERO);
    let difference = pool.bin(BinOp::Sub, hash, unseen).unwrap();
    let eq = pool.eq_tested(difference, zero).unwrap();
    assert_eq!(pool.bool_value(eq), Some(false));
    // A slot `unseen` written, then read at `hash`: whether they alias is storage's
    // question, not the program's. Testing what the read gives, as `ISZERO` then `JUMPI`
    // do, folds back to that equality and must leave it open.
    let alias = pool.eq(hash, unseen).unwrap();
    let two = pool.word(U256::from(2u8));
    let read = pool.ite(alias, two, zero).unwrap();
    let is_zero = pool.eq_tested(read, zero).unwrap();
    assert_eq!(pool.bool_value(is_zero), None);
    let one = pool.word(U256::from(1u8));
    let word = pool.ite(is_zero, one, zero).unwrap();
    let jumps = pool.eq_tested(word, zero).unwrap();
    assert_eq!(pool.bool_value(jumps), None);
}

#[test]
fn an_address_read_from_the_top_of_a_word_is_its_bytes_extended() {
    let mut pool = ExprPool::new();
    let v = pool.var("v", Sort::BitVec(Width::WORD)).unwrap();
    let low = pool.extract(159, 0, v).unwrap();
    let mut word = low;
    let zero = pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
    for _ in 0..12 {
        word = pool.concat(word, zero).unwrap();
    }
    let himask = pool.word(U256::MAX << 96usize);
    let masked = pool.bin(BinOp::And, himask, word).unwrap();
    let ninety_six = pool.word(U256::from(96u8));
    let shifted = pool.bin(BinOp::Shr, ninety_six, masked).unwrap();
    let lomask = pool.word((U256::from(1u8) << 160usize) - U256::from(1u8));
    let address = pool.bin(BinOp::And, lomask, shifted).unwrap();
    let extended = pool.zero_extend(96, low).unwrap();
    assert_eq!(address, extended);
}

#[test]
fn structure_hashes_follow_structure_not_ids_or_names() {
    let one = w(1);
    // Built in one order in one pool, with the constant made after the variable.
    let mut first = ExprPool::new();
    let x = first.var("x", WORD).unwrap();
    let c = first.word(one);
    let sum = first.bin(BinOp::Add, x, c).unwrap();
    let less = first.bin(BinOp::Sub, x, c).unwrap();
    let more = first.bin(BinOp::Sub, c, x).unwrap();
    let hashes = first.structure_hashes(&[sum, less, more]);
    let first_hashes = [hashes[&sum], hashes[&less], hashes[&more]];
    // In another, after unrelated expressions, with the constant first and the variable
    // named differently: the IDs and the sum's operand order differ.
    let mut second = ExprPool::new();
    let unrelated = second.var("unrelated", BYTE).unwrap();
    second.bv_not(unrelated).unwrap();
    let c = second.word(one);
    let y = second.var("y", WORD).unwrap();
    let sum = second.bin(BinOp::Add, c, y).unwrap();
    let less = second.bin(BinOp::Sub, y, c).unwrap();
    let more = second.bin(BinOp::Sub, c, y).unwrap();
    let hashes = second.structure_hashes(&[sum, less, more]);
    assert_eq!([hashes[&sum], hashes[&less], hashes[&more]], first_hashes);
    // A non-commutative operation's operand order counts, as do constants and sorts.
    assert_ne!(first_hashes[1], first_hashes[2]);
    let two = second.word(w(2));
    let other = second.bin(BinOp::Add, y, two).unwrap();
    let narrow = second.var("narrow", BYTE).unwrap();
    let hashes = second.structure_hashes(&[other, narrow, unrelated]);
    assert_ne!(hashes[&other], first_hashes[0]);
    let word = second.structure_hashes(&[y])[&y];
    assert_ne!(hashes[&narrow], word);
}

/// `ADDMOD`, `MULMOD` and a full product's quotient put their first two operands in ID order.
#[test]
fn structure_hashes_ignore_the_order_a_modular_operations_operands_were_made_in() {
    let hashes = |variable_first: bool, swap_modulus: bool| {
        let mut pool = ExprPool::new();
        let mut made = [None; 2];
        for at in if variable_first { [0, 1] } else { [1, 0] } {
            made[at] = Some(if at == 0 {
                pool.var("x", WORD).unwrap()
            } else {
                let y = pool.var("y", WORD).unwrap();
                pool.bv_not(y).unwrap()
            });
        }
        let [x, not_y] = made.map(Option::unwrap);
        let n = pool.word(w(1_000_003));
        let (b, n) = if swap_modulus { (n, not_y) } else { (not_y, n) };
        let terms = [
            pool.addmod(x, b, n).unwrap(),
            pool.mulmod(x, b, n).unwrap(),
            pool.mul_div(x, b, n).unwrap(),
        ];
        let hashes = pool.structure_hashes(&terms);
        terms.map(|term| hashes[&term])
    };
    let expected = hashes(true, false);
    assert_eq!(hashes(false, false), expected);
    // The modulus isn't one of the two.
    for (swapped, hash) in hashes(true, true).into_iter().zip(expected) {
        assert_ne!(swapped, hash);
    }
}

#[test]
fn equal_xors_cancel_their_shared_operand() {
    let mut pool = ExprPool::new();
    let key = pool.var("key", Sort::BitVec(Width::WORD)).unwrap();
    let amount = pool.var("amount", Sort::BitVec(Width::WORD)).unwrap();
    let cafe = pool.word(U256::from(0xcafe_babe_u32));
    let food = pool.word(U256::from(0x0bad_f00d_u32));
    let left = pool.bin(BinOp::Xor, key, cafe).unwrap();
    let right = pool.bin(BinOp::Xor, food, key).unwrap();
    let eq = pool.eq(left, right).unwrap();
    assert_eq!(pool.bool_value(eq), Some(false));
    let left = pool.bin(BinOp::Xor, key, amount).unwrap();
    let right = pool.bin(BinOp::Xor, key, cafe).unwrap();
    let eq = pool.eq(left, right).unwrap();
    let direct = pool.eq(amount, cafe).unwrap();
    assert_eq!(eq, direct);
    // `key ^ 0xcafebabe == 0x0badf00d` holds for one key only.
    let eq = pool.eq(right, food).unwrap();
    let key_is = pool.word(U256::from(0xcafe_babe_u32 ^ 0x0bad_f00d_u32));
    let direct = pool.eq(key, key_is).unwrap();
    assert_eq!(eq, direct);
}

/// solc's other test for `x * c`, `x == (x * c) / c`, becomes `x <= MAX / c`, exact at the
/// edge: past a wrap the quotient falls below `x`.
#[test]
fn a_check_dividing_by_the_constant_is_the_same_bound() {
    for c in [
        w(1),
        w(2),
        w(3),
        U256::from(10u8).pow(U256::from(18u8)),
        U256::MAX / w(2),
        U256::MAX,
    ] {
        let mut pool = ExprPool::new();
        let x = pool.var("x", WORD).unwrap();
        let constant = pool.word(c);
        let product = pool.bin(BinOp::Mul, x, constant).unwrap();
        let quotient = pool.bin(BinOp::Div, product, constant).unwrap();
        let check = pool.eq(x, quotient).unwrap();
        let limit = pool.word(U256::MAX / c);
        let wraps = pool.ult(limit, x).unwrap();
        assert_eq!(check, pool.not(wraps).unwrap(), "c = {c}");
        assert_eq!(pool.eq(quotient, x).unwrap(), check, "either side");
        let edge = U256::MAX / c;
        for value in [
            U256::ZERO,
            w(1),
            edge - w(1),
            edge,
            edge.saturating_add(w(1)),
            U256::MAX,
        ] {
            let Node::Var(var) = pool.node(x) else {
                unreachable!()
            };
            let mut model = Model::new();
            model.assign(&pool, *var, Value::word(value)).unwrap();
            let real = evm::bin(
                BinOp::Div,
                evm::bin(BinOp::Mul, value, c, Width::WORD),
                c,
                Width::WORD,
            ) == value;
            assert_eq!(
                eval(&pool, &model, check),
                Value::Bool(real),
                "c = {c}, x = {value}"
            );
        }
    }
}

/// The slot of `mapping(address => _)` at slot 3 for `key`: `keccak256(key . 3)`.
fn mapping_slot(
    pool: &mut ExprPool,
    key: ouroboros_expr::ExprId,
) -> Result<ouroboros_expr::ExprId, SortError> {
    let three = pool.word(w(3));
    let mut bytes = Vec::new();
    for word in [key, three] {
        for i in 0..32u16 {
            bytes.push(pool.extract(255 - 8 * i, 248 - 8 * i, word)?);
        }
    }
    pool.keccak(&bytes)
}

#[test]
fn a_pinned_account_reads_the_slot_of_its_constant() {
    let mut pool = ExprPool::new();
    let account = pool.var("account", Sort::BitVec(Width::ADDRESS)).unwrap();
    let word = pool.zero_extend(96, account).unwrap();
    let address = pool.word(w(0xB0B));
    let pin = pool.eq(word, address).unwrap();
    let storage = pool
        .var(
            "storage",
            Sort::Array {
                index: Width::WORD,
                value: Width::WORD,
            },
        )
        .unwrap();
    let slot = mapping_slot(&mut pool, word).unwrap();
    let read = pool.select(storage, slot).unwrap();
    let known_slot = mapping_slot(&mut pool, address).unwrap();
    assert!(
        pool.const_value(known_slot).is_some(),
        "a constant key hashes"
    );
    let known = pool.select(storage, known_slot).unwrap();
    let same = pool.eq(read, known).unwrap();
    let differs = pool.not(same).unwrap();
    let (conjuncts, terms) = pool
        .with_constants(&[pin, differs], &[read])
        .unwrap()
        .expect("the account is pinned");
    let no = pool.bool_const(false);
    assert_eq!(
        conjuncts,
        [pin, no],
        "the pin stays, so models keep the account"
    );
    assert_eq!(terms, [known]);
}

#[test]
fn nothing_is_substituted_without_a_pin() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let five = pool.word(w(5));
    let below = pool.ult(x, five).unwrap();
    assert_eq!(pool.with_constants(&[below], &[x]).unwrap(), None);
}

#[test]
fn pins_that_disagree_leave_a_false_conjunct() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let one = pool.word(w(1));
    let two = pool.word(w(2));
    let first = pool.eq(x, one).unwrap();
    let second = pool.eq(x, two).unwrap();
    let (conjuncts, terms) = pool
        .with_constants(&[first, second], &[x])
        .unwrap()
        .expect("x is pinned");
    let no = pool.bool_const(false);
    assert_eq!(conjuncts, [first, no]);
    assert_eq!(terms, [one]);
}

/// What `reachable_all` returns, by a plain walk: each node once, in ascending ID order.
fn reachable_reference(pool: &ExprPool, roots: &[ExprId]) -> Vec<ExprId> {
    let mut seen = std::collections::BTreeSet::new();
    let mut stack = roots.to_vec();
    while let Some(id) = stack.pop() {
        if seen.insert(id) {
            pool.for_each_child(id, |child| stack.push(child));
        }
    }
    seen.into_iter().collect()
}

/// What `vars_in_order` returns, by a plain walk: each root in turn, children left to right,
/// each node and variable once.
fn vars_in_order_reference(pool: &ExprPool, roots: &[ExprId]) -> Vec<VarId> {
    let (mut seen, mut order) = (std::collections::BTreeSet::new(), Vec::new());
    let mut stack: Vec<ExprId> = roots.iter().rev().copied().collect();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        if let &Node::Var(var) = pool.node(id)
            && !order.contains(&var)
        {
            order.push(var);
        }
        let mut children = Vec::new();
        pool.for_each_child(id, |child| children.push(child));
        stack.extend(children.into_iter().rev());
    }
    order
}

#[test]
fn a_walk_from_no_roots_reaches_nothing() {
    let pool = ExprPool::new();
    assert_eq!(pool.reachable_all(&[]), []);
}

/// Two nodes far apart in a large pool, in different words of the walk's table.
#[test]
fn a_sparse_walk_is_in_ascending_order() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let one = pool.word(w(1));
    let mut chain = y;
    for _ in 0..100_000 {
        chain = pool.bin(BinOp::Add, chain, one).unwrap();
    }
    let z = pool.var("z", WORD).unwrap();
    assert_eq!(pool.reachable_all(&[z, x, z]), vec![x, z]);
    // The table was cleared: walks after it find their nodes again.
    assert_eq!(pool.reachable_all(&[z]), vec![z]);
    assert_eq!(pool.reachable_all(&[x]), vec![x]);
}

proptest::proptest! {
    #[test]
    fn walks_match_a_plain_walk(
        ops in proptest::collection::vec((0u8..3, 0usize..64, 0usize..64), 1..200),
        picks in proptest::collection::vec(0usize..256, 0..12),
    ) {
        let mut pool = ExprPool::new();
        let mut built: Vec<ExprId> = (0..4)
            .map(|i| pool.var(&format!("v{i}"), WORD).unwrap())
            .collect();
        for (op, a, b) in ops {
            let op = [BinOp::Add, BinOp::Mul, BinOp::Xor][usize::from(op)];
            let (a, b) = (built[a % built.len()], built[b % built.len()]);
            built.push(pool.bin(op, a, b).unwrap());
        }
        let roots: Vec<ExprId> = picks.iter().map(|&pick| built[pick % built.len()]).collect();
        proptest::prop_assert_eq!(pool.reachable_all(&roots), reachable_reference(&pool, &roots));
        proptest::prop_assert_eq!(
            pool.vars_in_order(&roots),
            vars_in_order_reference(&pool, &roots)
        );
        // A second walk from other roots isn't confused by the first.
        let rest = &built[..built.len() / 2];
        proptest::prop_assert_eq!(pool.reachable_all(rest), reachable_reference(&pool, rest));
    }
}

#[test]
fn positions_list_only_the_nodes_of_their_own_list() {
    let mut pool = ExprPool::new();
    let ids: Vec<_> = (0..5u8).map(|i| pool.word(U256::from(i))).collect();
    let (first, second) = ids.split_at(3);
    {
        let positions = Positions::new(&pool, first);
        assert_eq!(
            first
                .iter()
                .map(|&id| positions.get(id))
                .collect::<Vec<_>>(),
            [Some(0), Some(1), Some(2)]
        );
        assert_eq!(positions.get(second[0]), None);
    }
    let positions = Positions::new(&pool, second);
    assert_eq!(
        first
            .iter()
            .map(|&id| positions.get(id))
            .collect::<Vec<_>>(),
        [None, None, None]
    );
    assert_eq!(
        second
            .iter()
            .map(|&id| positions.get(id))
            .collect::<Vec<_>>(),
        [Some(0), Some(1)]
    );
}
/// Angstrom's `fullMulX128`, Remco Bloemen's 512-bit product shifted down by 128 bits, and
/// Solady's `fullMulDiv(x, y, 2^128)` build the same term, so the equivalence check folds
/// without a solver.
#[test]
fn both_full_products_by_2_128_are_one_term() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let y = pool.var("y", WORD).unwrap();
    let two_128 = pool.word(U256::from(1u8) << 128);
    let k = pool.word(w(128));
    let max = pool.word(U256::MAX);
    let z = pool.bin(Mul, x, y).unwrap();
    let mm = pool.mulmod(x, y, max).unwrap();
    let below = pool.ult(mm, z).unwrap();
    let (one, zero) = (pool.word(w(1)), pool.word(U256::ZERO));
    let borrow = pool.ite(below, one, zero).unwrap();
    let low_and_borrow = pool.bin(Add, z, borrow).unwrap();
    let p1 = pool.bin(Sub, mm, low_and_borrow).unwrap();
    // fullMulX128: (z >> 128) + (p1 << 128).
    let down = pool.bin(Shr, k, z).unwrap();
    let up = pool.bin(Shl, k, p1).unwrap();
    let remco = pool.bin(Add, down, up).unwrap();
    // fullMulDiv by 2^128: r = mulmod(x, y, 2^128), (p1 - (z < r)) * 2^128 | (z - r) / 2^128.
    let r = pool.mulmod(x, y, two_128).unwrap();
    let under = pool.ult(z, r).unwrap();
    let carry = pool.ite(under, one, zero).unwrap();
    let high = pool.bin(Sub, p1, carry).unwrap();
    let high = pool.bin(Mul, two_128, high).unwrap();
    let rest = pool.bin(Sub, z, r).unwrap();
    let rest = pool.bin(Div, rest, two_128).unwrap();
    let solady = pool.bin(Or, high, rest).unwrap();
    assert_eq!(remco, solady);
}

/// Solady's `P256.normalized(s)`, `s ^ ((s ^ (N - s)) * (s > N / 2))`, is the choice
/// between `N - s` and `s`, and compared with either on its path it decides at once.
#[test]
fn normalized_is_a_choice_between_its_arms() {
    let mut pool = ExprPool::new();
    let s = pool.var("s", WORD).unwrap();
    let n = pool.word(U256::from(97u8));
    let half = pool.word(U256::from(48u8));
    let flip = pool.bin(Sub, n, s).unwrap();
    let both = pool.bin(Xor, flip, s).unwrap();
    let above = pool.ult(half, s).unwrap();
    let (one, zero) = (pool.word(w(1)), pool.word(U256::ZERO));
    let flag = pool.ite(above, one, zero).unwrap();
    let product = pool.bin(Mul, both, flag).unwrap();
    let normalized = pool.bin(Xor, s, product).unwrap();
    assert_eq!(normalized, pool.ite(above, flip, s).unwrap());
    let same = pool.eq(normalized, flip).unwrap();
    let rest = pool.eq(s, flip).unwrap();
    assert_eq!(same, pool.or(above, rest).unwrap());
}

/// The 32 bytes of the word `x`, most significant first, as Keccak-256 reads memory.
fn bytes_of(pool: &mut ExprPool, x: ExprId) -> Result<Vec<ExprId>, SortError> {
    (0..32u16)
        .rev()
        .map(|i| pool.extract(i * 8 + 7, i * 8, x))
        .collect()
}

/// Keccak-256 of the words `words`, concatenated.
fn hash_of(pool: &mut ExprPool, words: &[ExprId]) -> Result<ExprId, SortError> {
    let mut bytes = Vec::new();
    for &word in words {
        bytes.extend(bytes_of(pool, word)?);
    }
    pool.keccak(&bytes)
}

#[test]
fn hashes_are_equal_exactly_where_their_inputs_are() {
    let mut pool = ExprPool::new();
    let [x, y, z] = ["x", "y", "z"].map(|name| pool.var(name, WORD).unwrap());
    let three = pool.word(U256::from(3u8));
    let (hx, hy) = (
        hash_of(&mut pool, &[x]).unwrap(),
        hash_of(&mut pool, &[y]).unwrap(),
    );
    let same = pool.eq(hx, hy).unwrap();
    assert_eq!(same, pool.eq(x, y).unwrap());
    // A mapping entry's slot: the key and the slot number word by word.
    let (ex, ey) = (
        hash_of(&mut pool, &[x, three]).unwrap(),
        hash_of(&mut pool, &[y, three]).unwrap(),
    );
    assert_eq!(pool.eq(ex, ey).unwrap(), pool.eq(x, y).unwrap());
    // Inputs of different lengths never hash alike.
    let long = hash_of(&mut pool, &[x, z]).unwrap();
    assert_eq!(pool.eq(hx, long).unwrap(), pool.bool_const(false));
}

#[test]
fn hashes_of_hashes_compare_their_innermost_inputs() {
    let mut pool = ExprPool::new();
    let [k, j, l, m] = ["k", "j", "l", "m"].map(|name| pool.var(name, WORD).unwrap());
    // A mapping of mappings: `keccak(l . keccak(k . 0))`.
    let zero = pool.word(U256::ZERO);
    let inner_a = hash_of(&mut pool, &[k, zero]).unwrap();
    let inner_b = hash_of(&mut pool, &[j, zero]).unwrap();
    let outer_a = hash_of(&mut pool, &[l, inner_a]).unwrap();
    let outer_b = hash_of(&mut pool, &[m, inner_b]).unwrap();
    let same = pool.eq(outer_a, outer_b).unwrap();
    let keys = [pool.eq(l, m).unwrap(), pool.eq(k, j).unwrap()];
    let both = [
        pool.and(keys[0], keys[1]).unwrap(),
        pool.and(keys[1], keys[0]).unwrap(),
    ];
    assert!(both.contains(&same), "{:?}", pool.node(same));
}

#[test]
fn a_hash_against_a_constant_is_left_to_the_query() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let hx = hash_of(&mut pool, &[x]).unwrap();
    // The pool knows this constant's input, but a constant may also be the hash of an
    // input it never saw: only the final query's axioms weigh that.
    let known = pool.keccak_bytes(&[5u8; 32]);
    let constant = pool.word(known);
    let same = pool.eq(hx, constant).unwrap();
    assert!(
        matches!(pool.node(same), Node::Eq(..)),
        "{:?}",
        pool.node(same)
    );
}

/// Solar and solc write the same Uniswap TickMath arithmetic differently; each pair must
/// become one term, or a differential test of the two builds forks on their equality.
#[test]
fn solar_and_solc_forms_meet() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let lo = pool.var("lo", WORD).unwrap();
    let hi = pool.var("hi", WORD).unwrap();
    let word = |pool: &mut ExprPool, v: U256| pool.word(v);
    let zero = word(&mut pool, U256::ZERO);
    let one = word(&mut pool, w(1));
    let k128 = word(&mut pool, w(128));

    // MSB step: `gt(r, 2^128 - 1)` against Solar's `lt(0, shr(128, r))`.
    let below = word(&mut pool, U256::MAX >> 128);
    let solc = pool.ult(below, x).unwrap();
    let high = pool.bin(Shr, k128, x).unwrap();
    let solar = pool.ult(zero, high).unwrap();
    assert_eq!(solar, solc, "0 < x >> k is 2^k - 1 < x");

    // `uint160(v)`: solc's mask against Solar's shifts.
    let k96 = word(&mut pool, w(96));
    let low160 = word(&mut pool, U256::MAX >> 96);
    let solc = pool.bin(And, low160, x).unwrap();
    let up = pool.bin(Shl, k96, x).unwrap();
    let solar = pool.bin(Shr, k96, up).unwrap();
    assert_eq!(solar, solc, "(x << k) >> k is a mask");

    // `c ? hi : lo`: solc's choice against Solar's `lo + (hi - lo) * c`.
    let c = pool.ult(lo, hi).unwrap();
    let solc = pool.ite(c, hi, lo).unwrap();
    let flag = pool.ite(c, one, zero).unwrap();
    let delta = pool.bin(Sub, hi, lo).unwrap();
    let scaled = pool.bin(Mul, delta, flag).unwrap();
    let solar = pool.bin(Add, lo, scaled).unwrap();
    assert_eq!(solar, solc, "a branchless choice is a choice");

    // Rounding up: solc's `x % 2^32 == 0 ? 0 : 1` against Solar's `0 < x & (2^32 - 1)`.
    let power = word(&mut pool, w(1) << 32);
    let rem = pool.bin(Mod, x, power).unwrap();
    let exact = pool.eq(zero, rem).unwrap();
    let solc = pool.ite(exact, zero, one).unwrap();
    let low32 = word(&mut pool, (w(1) << 32) - w(1));
    let masked = pool.bin(And, x, low32).unwrap();
    let above = pool.ult(zero, masked).unwrap();
    let solar = pool.ite(above, one, zero).unwrap();
    assert_eq!(
        solar, solc,
        "a remainder by 2^k is a mask, and 0 < y is y != 0"
    );

    // `int24(c ? hi : lo)`: Solar masks each arm to 24 bits before extending.
    let two = word(&mut pool, w(2));
    let low24 = word(&mut pool, w(0xff_ffff));
    let choice = pool.ite(c, hi, lo).unwrap();
    let solc = pool.bin(SignExtend, two, choice).unwrap();
    let hi24 = pool.bin(And, low24, hi).unwrap();
    let lo24 = pool.bin(And, low24, lo).unwrap();
    let masked_choice = pool.ite(c, hi24, lo24).unwrap();
    let solar = pool.bin(SignExtend, two, masked_choice).unwrap();
    assert_eq!(
        solar, solc,
        "sign extension reads past no mask that keeps its bytes"
    );

    // log2's fraction step: solc's `shr(128, shr(127, r * r))` against Solar's `shr(255, ..)`.
    let square = pool.bin(Mul, x, x).unwrap();
    let k127 = word(&mut pool, w(127));
    let k255 = word(&mut pool, w(255));
    let inner = pool.bin(Shr, k127, square).unwrap();
    let solc = pool.bin(Shr, k128, inner).unwrap();
    let solar = pool.bin(Shr, k255, square).unwrap();
    assert_eq!(solar, solc, "two shifts the same way are one");
}

/// The near misses keep their meaning: different shift amounts, a mask that drops a byte
/// the extension reads, and shifts in opposite directions.
#[test]
fn solar_forms_near_misses_stay() {
    let mut pool = ExprPool::new();
    let x = pool.var("x", WORD).unwrap();
    let k96 = pool.word(w(96));
    let k95 = pool.word(w(95));
    let up = pool.bin(Shl, k95, x).unwrap();
    let down = pool.bin(Shr, k96, up).unwrap();
    assert!(matches!(pool.node(down), Node::Bin(Shr, _, _)));
    let two = pool.word(w(2));
    let low16 = pool.word(w(0xffff));
    let masked = pool.bin(And, low16, x).unwrap();
    let extended = pool.bin(SignExtend, two, masked).unwrap();
    assert!(matches!(pool.node(extended), &Node::Bin(SignExtend, _, m) if m == masked));
    let back = pool.bin(Shl, k96, down).unwrap();
    assert!(matches!(pool.node(back), Node::Bin(Shl, _, _)));
}

/// A name finds only a variable declared by it, so a fresh one is read by its ID.
#[test]
fn a_fresh_variable_is_read_by_its_id() {
    let mut pool = ExprPool::new();
    let fresh = pool.fresh_var("x", Sort::BitVec(Width::WORD));
    let &Node::Var(var) = pool.node(fresh) else {
        panic!("a variable");
    };
    assert_eq!(pool.var_expr(var), fresh);
    let name = pool.var_name(var).to_owned();
    let named = pool.var(&name, Sort::BitVec(Width::WORD)).unwrap();
    assert_ne!(named, fresh);
}

/// A choice compared with one of its own arms is the comparison of the arms, under the
/// condition: `max(v, 2) < v` is false without a solver, for any `v`.
#[test]
fn a_choice_compared_with_its_own_arm_folds() {
    let mut pool = ExprPool::new();
    let [v, w] = ["v", "w"].map(|name| pool.var(name, Sort::BitVec(Width::WORD)).unwrap());
    let two = pool.word(U256::from(2u8));
    for k in [two, w] {
        let above = pool.ult(k, v).unwrap();
        let max = pool.ite(above, v, k).unwrap();
        let min = pool.ite(above, k, v).unwrap();
        for never in [pool.ult(max, v), pool.ult(k, min)] {
            assert_eq!(pool.bool_value(never.unwrap()), Some(false));
        }
        assert_eq!(pool.ult(k, max), Ok(above));
        assert_eq!(pool.ult(min, v), Ok(above));
    }
}

/// Over every value of two 2-bit words and either condition, each comparison of a choice with
/// its own arm has the value it has unfolded.
#[test]
fn a_choice_compared_with_its_own_arm_keeps_its_value() {
    let mut pool = ExprPool::new();
    let width = Width::new(2).unwrap();
    let [x, y] = ["x", "y"].map(|name| pool.var(name, Sort::BitVec(width)).unwrap());
    let free = pool.var("c", Sort::Bool).unwrap();
    let conds = [
        free,
        pool.ult(x, y).unwrap(),
        pool.slt(y, x).unwrap(),
        pool.eq(x, y).unwrap(),
    ];
    let ids = [x, y, free].map(|id| {
        let &Node::Var(var) = pool.node(id) else {
            panic!("a variable");
        };
        var
    });
    for (cond, arm, swapped, op) in conds.into_iter().flat_map(|cond| {
        (0..12).map(move |case| (cond, case % 2 == 0, case / 2 % 2 == 0, case / 4))
    }) {
        let choice = pool.ite(cond, x, y).unwrap();
        let arm = if arm { x } else { y };
        let (a, b) = if swapped {
            (arm, choice)
        } else {
            (choice, arm)
        };
        let folded = match op {
            0 => pool.ult(a, b),
            1 => pool.slt(a, b),
            _ => pool.eq(a, b),
        }
        .unwrap();
        for input in 0..32u8 {
            let mut model = Model::new();
            for (var, value) in ids.into_iter().zip([input & 3, input >> 2 & 3]) {
                let value = U256::from(value);
                model
                    .assign(&pool, var, Value::Bv { value, width })
                    .unwrap();
            }
            model
                .assign(&pool, ids[2], Value::Bool(input >> 4 == 1))
                .unwrap();
            let word = |id| match eval(&pool, &model, id) {
                Value::Bv { value, width: _ } => value,
                other @ (Value::Bool(_) | Value::Array(_)) => panic!("{other:?}"),
            };
            let expected = match op {
                0 => evm::ult(word(a), word(b)),
                1 => evm::slt(word(a), word(b), width),
                _ => word(a) == word(b),
            };
            assert_eq!(eval(&pool, &model, folded), Value::Bool(expected));
        }
    }
}

/// The two words a condition swaps give a commutative operation the same operands either way;
/// others, and pairs swapped by different conditions, stay a choice.
#[test]
fn a_swapped_pair_combines_as_the_pair() {
    let mut pool = ExprPool::new();
    let [a, b] = ["a", "b"].map(|name| pool.var(name, WORD).unwrap());
    let above = pool.ult(b, a).unwrap();
    let other = pool.var("c", Sort::Bool).unwrap();
    let low = pool.ite(above, b, a).unwrap();
    let high = pool.ite(above, a, b).unwrap();
    for op in [Add, Mul, And, Or, Xor] {
        let pair = pool.bin(op, a, b).unwrap();
        assert_eq!(pool.bin(op, low, high), Ok(pair));
        assert_eq!(pool.bin(op, high, low), Ok(pair));
        let unrelated = pool.ite(other, a, b).unwrap();
        assert_ne!(pool.bin(op, low, unrelated), Ok(pair));
    }
    let pair = pool.bin(Sub, a, b).unwrap();
    assert_ne!(pool.bin(Sub, high, low), Ok(pair));
}
