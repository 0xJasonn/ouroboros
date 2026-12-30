//! Random expressions are built through the simplifying constructors, evaluated, and
//! compared with a direct interpretation of the same tree. This checks every folding
//! rule and identity against the semantics in `ouroboros_expr::evm` (which
//! `evm_vs_evm2.rs` checks against evm2), and the evaluator itself.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::U256;
use ouroboros_expr::{
    ArrayValue, BinOp, ExprId, ExprPool, FunId, Model, Node, Sort, Value, Width, eval, evm,
};
use proptest::prelude::*;

#[derive(Debug, Clone)]
enum W {
    Var(u8),
    Const(U256),
    Bin(BinOp, Box<W>, Box<W>),
    AddMod(Box<W>, Box<W>, Box<W>),
    MulMod(Box<W>, Box<W>, Box<W>),
    MulHigh(Box<W>, Box<W>),
    MulDiv(Box<W>, Box<W>, Box<W>),
    Not(Box<W>),
    Clz(Box<W>),
    Ite(Box<B>, Box<W>, Box<W>),
    FromBool(Box<B>),
    /// `zero_extend(extract(hi, lo, x))` back to 256 bits.
    Slice {
        hi: u16,
        lo: u16,
        x: Box<W>,
    },
    /// `concat(extract(127, 0, a), extract(127, 0, b))`.
    Halves(Box<W>, Box<W>),
    /// A word concatenated byte by byte, most significant first: byte `i` is byte `i` of
    /// `x` if `picks[i]` is 0 or 3, of `y` if it is 1 or 4, and zero otherwise; 3 and 4
    /// spell it as memory does, the low byte of `byte(i, _)`.
    Bytes {
        x: Box<W>,
        y: Box<W>,
        picks: [u8; 32],
    },
    /// `op` on the low bytes of both operands, at width 8, zero-extended.
    Narrow(BinOp, Box<W>, Box<W>),
    Load(Box<A>, Box<W>),
    Fun(Box<W>),
}

#[derive(Debug, Clone)]
enum B {
    Const(bool),
    Eq(W, W),
    Ult(W, W),
    Slt(W, W),
    /// Signed `<` on the low bytes, at width 8.
    Slt8(W, W),
    Not(Box<B>),
    And(Box<B>, Box<B>),
    Or(Box<B>, Box<B>),
}

#[derive(Debug, Clone)]
enum A {
    Mem,
    Const(W),
    Store(Box<A>, W, W),
}

const WORD_OPS: [BinOp; 16] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
    BinOp::Div,
    BinOp::SDiv,
    BinOp::Mod,
    BinOp::SMod,
    BinOp::Exp,
    BinOp::Shl,
    BinOp::Shr,
    BinOp::Sar,
    BinOp::Byte,
    BinOp::SignExtend,
];

const NARROW_OPS: [BinOp; 6] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
];

fn word() -> impl Strategy<Value = U256> {
    prop_oneof![
        prop::sample::select(vec![
            U256::ZERO,
            U256::from(1u8),
            U256::from(2u8),
            U256::from(31u8),
            U256::from(32u8),
            U256::from(256u16),
            U256::MAX,
            U256::from(1u8) << 255,
        ]),
        // Small negative numbers, near where unsigned values wrap.
        (0u16..300).prop_map(|k| U256::MAX - U256::from(k)),
        // Around 2^128 and 2^64, where products wrap.
        (0u8..3, prop::sample::select(vec![64usize, 128]))
            .prop_map(|(k, shift)| (U256::from(1u8) << shift) + U256::from(k) - U256::from(1u8)),
        any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ]
}

fn bool_ast(w: BoxedStrategy<W>) -> BoxedStrategy<B> {
    let leaf = prop_oneof![
        any::<bool>().prop_map(B::Const),
        (w.clone(), w.clone()).prop_map(|(x, y)| B::Eq(x, y)),
        (w.clone(), w.clone()).prop_map(|(x, y)| B::Ult(x, y)),
        (w.clone(), w.clone()).prop_map(|(x, y)| B::Slt(x, y)),
        (w.clone(), w).prop_map(|(x, y)| B::Slt8(x, y)),
    ];
    leaf.prop_recursive(2, 8, 2, |inner| {
        prop_oneof![
            inner.clone().prop_map(|b| B::Not(Box::new(b))),
            (inner.clone(), inner.clone()).prop_map(|(x, y)| B::And(Box::new(x), Box::new(y))),
            (inner.clone(), inner).prop_map(|(x, y)| B::Or(Box::new(x), Box::new(y))),
        ]
    })
    .boxed()
}

fn array_ast(w: BoxedStrategy<W>) -> BoxedStrategy<A> {
    let leaf = prop_oneof![Just(A::Mem), w.clone().prop_map(A::Const)];
    leaf.prop_recursive(3, 6, 1, move |inner| {
        (inner, w.clone(), w.clone()).prop_map(|(a, i, v)| A::Store(Box::new(a), i, v))
    })
    .boxed()
}

fn word_ast() -> impl Strategy<Value = W> {
    let leaf = prop_oneof![(0u8..3).prop_map(W::Var), word().prop_map(W::Const)];
    leaf.prop_recursive(4, 48, 3, |inner| {
        let inner = inner.boxed();
        let b = bool_ast(inner.clone());
        let a = array_ast(inner.clone());
        let bx = |w: W| Box::new(w);
        prop_oneof![
            4 => (prop::sample::select(WORD_OPS.to_vec()), inner.clone(), inner.clone())
                .prop_map(move |(op, x, y)| W::Bin(op, bx(x), bx(y))),
            1 => (inner.clone(), inner.clone(), inner.clone())
                .prop_map(move |(x, y, n)| W::AddMod(bx(x), bx(y), bx(n))),
            1 => (inner.clone(), inner.clone(), inner.clone())
                .prop_map(move |(x, y, n)| W::MulMod(bx(x), bx(y), bx(n))),
            1 => (inner.clone(), inner.clone()).prop_map(move |(x, y)| W::MulHigh(bx(x), bx(y))),
            1 => (inner.clone(), inner.clone(), inner.clone())
                .prop_map(move |(x, y, d)| W::MulDiv(bx(x), bx(y), bx(d))),
            1 => inner.clone().prop_map(move |x| W::Not(bx(x))),
            1 => inner.clone().prop_map(move |x| W::Clz(bx(x))),
            1 => (b.clone(), inner.clone(), inner.clone())
                .prop_map(move |(c, x, y)| W::Ite(Box::new(c), bx(x), bx(y))),
            1 => b.prop_map(|c| W::FromBool(Box::new(c))),
            1 => (0u16..256, 0u16..256, inner.clone()).prop_map(move |(p, q, x)| W::Slice {
                hi: p.max(q),
                lo: p.min(q),
                x: bx(x),
            }),
            1 => (inner.clone(), inner.clone()).prop_map(move |(x, y)| W::Halves(bx(x), bx(y))),
            1 => (inner.clone(), inner.clone(), prop::array::uniform32(0u8..5))
                .prop_map(move |(x, y, picks)| W::Bytes { x: bx(x), y: bx(y), picks }),
            1 => (prop::sample::select(NARROW_OPS.to_vec()), inner.clone(), inner.clone())
                .prop_map(move |(op, x, y)| W::Narrow(op, bx(x), bx(y))),
            1 => (a, inner.clone()).prop_map(move |(m, i)| W::Load(Box::new(m), bx(i))),
            1 => inner.prop_map(move |x| W::Fun(bx(x))),
        ]
    })
}

/// solc's comparisons made words and combined, as in checked `**`: `AND` and `OR` of
/// `ite(c, k, l)` with constant arms, against constants or each other; `or` of two bounds
/// on one variable; and a test of the result against 0. Masks of low bits over values
/// that may or may not fit them.
fn flags_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    let small = || (0u64..400).prop_map(|k| W::Const(U256::from(k)));
    let below = (0u8..3, small()).prop_map(|(v, k)| B::Ult(W::Var(v), k));
    let either = (0u8..3, small(), small()).prop_map(|(v, j, k)| {
        B::Or(
            Box::new(B::Ult(W::Var(v), j)),
            Box::new(B::Ult(W::Var(v), k)),
        )
    });
    let cond = prop_oneof![below, either];
    let arm = || {
        prop_oneof![
            Just(U256::ZERO),
            Just(U256::from(1u8)),
            (0u64..300).prop_map(U256::from)
        ]
    };
    let flag = (cond, arm(), arm())
        .prop_map(move |(c, t, e)| W::Ite(Box::new(c), bx(W::Const(t)), bx(W::Const(e))));
    let operand = prop_oneof![flag.clone(), arm().prop_map(W::Const)];
    let ops = || prop::sample::select(vec![BinOp::And, BinOp::Or]);
    let combined = (ops(), flag, operand.clone(), ops(), operand)
        .prop_map(move |(op, a, b, outer, c)| W::Bin(outer, bx(W::Bin(op, bx(a), bx(b))), bx(c)));
    let tested = combined
        .clone()
        .prop_map(|w| W::FromBool(Box::new(B::Not(Box::new(B::Eq(W::Const(U256::ZERO), w))))));
    let mask = (0u16..257).prop_map(|bits| {
        W::Const(if bits >= 256 {
            U256::MAX
        } else {
            (U256::from(1u8) << bits) - U256::from(1u8)
        })
    });
    let masked = (
        mask,
        prop_oneof![
            (0u8..3).prop_map(W::Var),
            (0u8..3).prop_map(|v| W::Slice {
                hi: 127,
                lo: 0,
                x: Box::new(W::Var(v))
            }),
        ],
    )
        .prop_map(move |(m, x)| W::Bin(BinOp::And, bx(x), bx(m)));
    prop_oneof![combined, tested, masked]
}

/// A variable shifted by a constant, either way.
fn shifted() -> impl Strategy<Value = W> {
    (
        prop::sample::select(vec![BinOp::Shl, BinOp::Shr]),
        0u16..260,
        0u8..3,
    )
        .prop_map(|(op, k, v)| W::Bin(op, Box::new(W::Const(U256::from(k))), Box::new(W::Var(v))))
}

/// A masked merge as solc writes a selector over a word in memory, `or(and(old, mask),
/// shl(k, selector))`, in either operand order, sliced: the shape the extract rules for
/// known-zero bits fold.
fn masked_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    let ones = |bits: u16, at: u16| {
        let ones = if bits >= 256 {
            U256::MAX
        } else {
            (U256::from(1u8) << bits) - U256::from(1u8)
        };
        W::Const(ones << at)
    };
    let shift = prop::sample::select(vec![BinOp::Shl, BinOp::Shr]);
    let old = prop_oneof![
        (0u8..3).prop_map(W::Var),
        shifted(),
        (0u16..256, 0u16..256, 0u8..3).prop_map(move |(p, q, v)| W::Slice {
            hi: p.max(q),
            lo: p.min(q),
            x: bx(W::Var(v)),
        }),
        // A slice of a shift: an extract under the zero-extension.
        (0u16..256, 0u16..256, shifted()).prop_map(move |(p, q, x)| W::Slice {
            hi: p.max(q),
            lo: p.min(q),
            x: bx(x),
        }),
        // Concatenations with a constant half, on either side.
        (0u8..3, word(), any::<bool>()).prop_map(move |(v, c, upper)| if upper {
            W::Halves(bx(W::Const(c)), bx(W::Var(v)))
        } else {
            W::Halves(bx(W::Var(v)), bx(W::Const(c)))
        }),
        // Merges of shifted values, whose known zeros are where both have them.
        (shifted(), shifted()).prop_map(move |(x, y)| W::Bin(BinOp::Or, bx(x), bx(y))),
        (shifted(), shifted()).prop_map(move |(x, y)| W::Bin(BinOp::And, bx(x), bx(y))),
    ];
    let mask = prop_oneof![
        (0u16..=256, 0u16..256).prop_map(move |(bits, at)| ones(bits, at)),
        word().prop_map(W::Const),
    ];
    let new = prop_oneof![
        (0u16..260, word()).prop_map(move |(k, c)| W::Bin(
            BinOp::Shl,
            bx(W::Const(U256::from(k))),
            bx(W::Const(c))
        )),
        (shift, 0u16..260, 0u8..3).prop_map(move |(op, k, v)| W::Bin(
            op,
            bx(W::Const(U256::from(k))),
            bx(W::Var(v))
        )),
        (0u8..3).prop_map(W::Var),
    ];
    (
        old,
        mask,
        new,
        any::<bool>(),
        any::<bool>(),
        0u16..256,
        0u16..256,
    )
        .prop_map(move |(old, mask, new, swap, only_and, p, q)| {
            let masked = if swap {
                W::Bin(BinOp::And, bx(mask), bx(old))
            } else {
                W::Bin(BinOp::And, bx(old), bx(mask))
            };
            let merged = match (only_and, swap) {
                (true, _) => masked,
                (false, true) => W::Bin(BinOp::Or, bx(new), bx(masked)),
                (false, false) => W::Bin(BinOp::Or, bx(masked), bx(new)),
            };
            // Half of them low slices, which zero-extend back to the value when its high
            // bits are known zero.
            W::Slice {
                hi: p.max(q),
                lo: if p % 2 == 0 { 0 } else { p.min(q) },
                x: bx(merged),
            }
        })
}

/// Products divided back by a factor, and the comparisons solc and fixed-point math make
/// with them: `(x * c) / x`, `c == (x * c) / x`, `(x * c) / c`, `(x * y) / x`, and
/// constants compared with an `ite` of constants. Factors are variables or slices of
/// them, so some products can't wrap and some can.
fn product_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    let factor = prop_oneof![
        (0u8..3).prop_map(W::Var),
        (0u16..160, 0u8..3).prop_map(move |(hi, v)| W::Slice {
            hi,
            lo: 0,
            x: bx(W::Var(v)),
        }),
    ];
    let constant = prop_oneof![
        prop::sample::select(vec![
            U256::from(2u8),
            U256::from(3u8),
            U256::from(1_000_000u32),
            U256::from(10u8).pow(U256::from(18u8)),
            U256::from(10u8).pow(U256::from(36u8)),
            U256::from(1u8) << 128,
            U256::MAX,
        ]),
        word(),
    ];
    (
        factor.clone(),
        factor,
        constant,
        0u8..7,
        any::<bool>(),
        word(),
    )
        .prop_map(move |(x, y, c, shape, flip, k)| {
            let product = |a: W, b: W| {
                if flip {
                    W::Bin(BinOp::Mul, bx(b), bx(a))
                } else {
                    W::Bin(BinOp::Mul, bx(a), bx(b))
                }
            };
            let div = |n: W, d: W| W::Bin(BinOp::Div, bx(n), bx(d));
            let by_x = div(product(x.clone(), W::Const(c)), x.clone());
            match shape {
                0 => by_x,
                1 => W::FromBool(Box::new(B::Eq(W::Const(c), by_x))),
                2 => W::FromBool(Box::new(B::Eq(by_x, W::Const(c)))),
                3 => div(product(x, W::Const(c)), W::Const(c)),
                // The check against a constant that isn't the factor.
                6 => W::FromBool(Box::new(B::Eq(W::Const(k), by_x))),
                4 => div(product(x.clone(), y), x),
                _ => W::FromBool(Box::new(B::Eq(
                    W::Const(k),
                    W::Ite(
                        Box::new(B::Ult(x, y)),
                        bx(W::Const(if flip { k } else { c })),
                        bx(W::Const(c)),
                    ),
                ))),
            }
        })
}

/// Masked merges shifted by a constant, then masked, merged or flipped again: the shapes
/// whose bits can all be known, as in solc's length of a short `bytes`,
/// `and(shr(1, or(and(data, not(0xff)), length * 2)), 0x7f)`.
fn known_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    (
        masked_ast(),
        prop::sample::select(vec![BinOp::Shl, BinOp::Shr]),
        0u16..260,
        prop::sample::select(vec![BinOp::And, BinOp::Or, BinOp::Xor]),
        0u16..=256,
        word(),
        any::<bool>(),
    )
        .prop_map(move |(merged, shift, k, op, bits, c, flip)| {
            let shifted = W::Bin(shift, bx(W::Const(U256::from(k))), bx(merged));
            let low_ones = if bits >= 256 {
                U256::MAX
            } else {
                (U256::from(1u8) << bits) - U256::from(1u8)
            };
            let constant = if op == BinOp::And { low_ones } else { c };
            let combined = W::Bin(op, bx(shifted), bx(W::Const(constant)));
            if flip { W::Not(bx(combined)) } else { combined }
        })
}

/// High words of products of short operands, which the pool folds to 0 when their lengths
/// add up to at most a word.
fn narrow_high_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    (narrow_operand(), narrow_operand()).prop_map(move |(x, y)| W::MulHigh(bx(x), bx(y)))
}

/// A short operand: low slices of variables and constants, combined by products, quotients,
/// remainders, masks, right shifts by a constant and choices.
fn narrow_operand() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    let leaf = prop_oneof![
        (0u16..140, 0u8..3).prop_map(move |(hi, v)| W::Slice {
            hi,
            lo: 0,
            x: bx(W::Var(v))
        }),
        (1usize..140).prop_map(|bits| W::Const((U256::from(1u8) << bits) - U256::from(1u8))),
        (0u64..1_000).prop_map(|k| W::Const(U256::from(k))),
    ];
    leaf.prop_recursive(3, 12, 2, move |inner| {
        prop_oneof![
            (
                prop::sample::select(vec![
                    BinOp::Mul,
                    BinOp::Div,
                    BinOp::Mod,
                    BinOp::And,
                    BinOp::Or,
                    BinOp::Xor,
                ]),
                inner.clone(),
                inner.clone(),
            )
                .prop_map(move |(op, x, y)| W::Bin(op, bx(x), bx(y))),
            (0u16..300, inner.clone()).prop_map(move |(k, x)| W::Bin(
                BinOp::Shr,
                bx(W::Const(U256::from(k))),
                bx(x)
            )),
            (inner.clone(), inner.clone(), inner.clone(), inner)
                .prop_map(move |(a, b, x, y)| { W::Ite(Box::new(B::Ult(a, b)), bx(x), bx(y)) }),
        ]
    })
}

/// The shapes of wide products and of products with a flag: Remco Bloemen's 512-bit
/// product and Solady's `fullMulDiv` by a power of two (`mulmod` by `2^k`, `x < x & m`,
/// `x - (x & m)`, shifts of masks, products and quotients by `2^k` in an `OR`, sums of
/// disjoint shifts), and Solady's `P256.normalized`, `t ^ ((u ^ t) * (c ? 1 : 0))`, with
/// the comparison of a choice against one of its arms.
fn wide_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    let var = || (0u8..3).prop_map(W::Var);
    let power = || (0u16..256).prop_map(|k| W::Const(U256::from(1u8) << k));
    let mask = || {
        prop_oneof![
            (0u16..=256).prop_map(|bits| W::Const(if bits >= 256 {
                U256::MAX
            } else {
                (U256::from(1u8) << bits) - U256::from(1u8)
            })),
            (0u16..256).prop_map(|k| W::Const(U256::MAX << k)),
            word().prop_map(W::Const),
            var(),
        ]
    };
    let flag = (0u8..3, word(), any::<bool>()).prop_map(move |(v, k, flip)| {
        let (t, e) = if flip { (0u8, 1u8) } else { (1, 0) };
        W::Ite(
            Box::new(B::Ult(W::Const(k), W::Var(v))),
            bx(W::Const(U256::from(t))),
            bx(W::Const(U256::from(e))),
        )
    });
    let shift_by = || {
        (
            prop::sample::select(vec![BinOp::Shl, BinOp::Shr]),
            0u16..260,
            var(),
        )
            .prop_map(move |(op, k, x)| W::Bin(op, bx(W::Const(U256::from(k))), bx(x)))
    };
    (
        var(),
        var(),
        power(),
        mask(),
        flag,
        (shift_by(), shift_by()),
        0u16..260,
        0u8..9,
        any::<bool>(),
    )
        .prop_map(move |(x, y, p, m, flag, (s1, s2), k, shape, flip)| {
            let order = |a: W, b: W| if flip { (b, a) } else { (a, b) };
            let bin = |op, a: W, b: W| W::Bin(op, bx(a), bx(b));
            let masked = || {
                let (a, b) = order(x.clone(), m.clone());
                bin(BinOp::And, a, b)
            };
            match shape {
                0 => W::MulMod(bx(x.clone()), bx(y), bx(p)),
                // Against its own mask, and against another word's, which may exceed it.
                1 => W::FromBool(Box::new(B::Ult(if flip { y } else { x.clone() }, masked()))),
                2 => bin(BinOp::Sub, x.clone(), masked()),
                3 => bin(BinOp::Shr, W::Const(U256::from(k)), masked()),
                4 => {
                    let (a, b) =
                        order(bin(BinOp::Mul, p.clone(), x.clone()), bin(BinOp::Div, y, p));
                    bin(BinOp::Or, a, b)
                }
                5 => {
                    let (a, b) = order(s1, s2);
                    bin(BinOp::Add, a, b)
                }
                6 => {
                    let (a, b) = order(flag, bin(BinOp::Xor, y, x.clone()));
                    bin(BinOp::Xor, x.clone(), bin(BinOp::Mul, a, b))
                }
                7 => {
                    let (a, b) = order(x.clone(), bin(BinOp::Xor, y, x.clone()));
                    bin(BinOp::Xor, a, b)
                }
                // A choice compared with one of its arms.
                _ => {
                    let choice =
                        W::Ite(Box::new(B::Ult(y, x.clone())), bx(x.clone()), bx(m.clone()));
                    let arm = if flip { m.clone() } else { x.clone() };
                    W::FromBool(Box::new(B::Eq(choice, arm)))
                }
            }
        })
}

/// The forms Solar writes where solc writes another, each with near misses: `0 < x >> k`,
/// `(x << k) >> j`, `t + x * flag` (with `x` as `u - t`, Solar's branchless choice), `x % m`,
/// sign extension over masks and choices of masked words, and two constant shifts in a row.
fn solar_ast() -> impl Strategy<Value = W> {
    let bx = |w: W| Box::new(w);
    let var = || (0u8..3).prop_map(W::Var);
    let shift = || (0u16..300).prop_map(|k| W::Const(U256::from(k)));
    let mask = || {
        prop_oneof![
            (0u16..=256).prop_map(|bits| W::Const(if bits >= 256 {
                U256::MAX
            } else {
                (U256::from(1u8) << bits) - U256::from(1u8)
            })),
            (0u16..256).prop_map(|k| W::Const(U256::MAX << k)),
            (0u16..256).prop_map(|k| W::Const(U256::from(1u8) << k)),
            word().prop_map(W::Const),
            var(),
        ]
    };
    let flag = (var(), var(), any::<bool>()).prop_map(move |(a, b, flip)| {
        let (t, e) = if flip { (0u8, 1u8) } else { (1, 0) };
        W::Ite(
            Box::new(B::Ult(a, b)),
            bx(W::Const(U256::from(t))),
            bx(W::Const(U256::from(e))),
        )
    });
    (
        (var(), var(), var()),
        (shift(), shift()),
        (mask(), mask()),
        flag,
        0u16..34,
        0u8..8,
        (any::<bool>(), any::<bool>()),
    )
        .prop_map(
            move |((x, y, t), (k, j), (m, n), flag, byte, shape, (flip, same))| {
                let bin = |op, a: W, b: W| W::Bin(op, bx(a), bx(b));
                let order = |a: W, b: W| if flip { (b, a) } else { (a, b) };
                let byte = W::Const(U256::from(byte));
                match shape {
                    // `x` near `2^k`, where `0 < x >> k` turns, or anywhere.
                    0 => {
                        let x = match (&k, same) {
                            (W::Const(k), true) if *k < U256::from(256u16) => {
                                let edge = (U256::from(1u8) << k.to::<usize>()) - U256::from(1u8);
                                bin(
                                    BinOp::Add,
                                    W::Const(edge),
                                    bin(BinOp::And, x, W::Const(U256::from(3u8))),
                                )
                            }
                            _ => x,
                        };
                        W::FromBool(Box::new(B::Ult(
                            W::Const(U256::ZERO),
                            bin(BinOp::Shr, k, x),
                        )))
                    }
                    1 => {
                        let inner = if same { k.clone() } else { j };
                        bin(BinOp::Shr, k, bin(BinOp::Shl, inner, x))
                    }
                    2 => {
                        let delta = if same {
                            bin(BinOp::Sub, y, t.clone())
                        } else {
                            y
                        };
                        let (a, b) = order(delta, flag);
                        let (p, q) = order(t, bin(BinOp::Mul, a, b));
                        bin(BinOp::Add, p, q)
                    }
                    3 => bin(BinOp::Mod, x, m),
                    4 => {
                        let (a, b) = order(m, x);
                        bin(BinOp::SignExtend, byte, bin(BinOp::And, a, b))
                    }
                    5 => {
                        let (a, b) = order(m, x);
                        let (c, d) = order(n, y);
                        let choice = W::Ite(
                            Box::new(B::Ult(t, a.clone())),
                            bx(bin(BinOp::And, a, b)),
                            bx(bin(BinOp::And, c, d)),
                        );
                        bin(BinOp::SignExtend, byte, choice)
                    }
                    6 => {
                        let outer = if flip { BinOp::Shl } else { BinOp::Shr };
                        let inner = if same { outer } else { BinOp::Shl };
                        bin(outer, k, bin(inner, j, x))
                    }
                    _ => W::FromBool(Box::new(B::Ult(
                        W::Const(U256::ZERO),
                        bin(BinOp::And, x, m),
                    ))),
                }
            },
        )
}

/// Concrete inputs: three word variables, the array `mem`, and a few points of `f`.
#[derive(Debug, Clone)]
struct Env {
    vars: [U256; 3],
    mem_default: U256,
    mem: Vec<(U256, U256)>,
    fun: Vec<(U256, U256)>,
}

fn env() -> impl Strategy<Value = Env> {
    (
        [word(), word(), word()],
        word(),
        prop::collection::vec((word(), word()), 0..4),
        prop::collection::vec((word(), word()), 0..4),
    )
        .prop_map(|(vars, mem_default, mem, fun)| Env {
            vars,
            mem_default,
            mem,
            fun,
        })
}

#[derive(Clone)]
struct RefArray {
    default: U256,
    entries: BTreeMap<U256, U256>,
}

impl RefArray {
    fn get(&self, key: U256) -> U256 {
        self.entries.get(&key).copied().unwrap_or(self.default)
    }
}

struct Reference<'a> {
    env: &'a Env,
    fun: BTreeMap<U256, U256>,
}

impl Reference<'_> {
    fn word(&self, w: &W) -> U256 {
        match w {
            W::Var(i) => self.env.vars[usize::from(*i)],
            W::Const(c) => *c,
            W::Bin(op, x, y) => evm::bin(*op, self.word(x), self.word(y), Width::WORD),
            W::AddMod(x, y, n) => evm::addmod(self.word(x), self.word(y), self.word(n)),
            W::MulMod(x, y, n) => evm::mulmod(self.word(x), self.word(y), self.word(n)),
            W::MulHigh(x, y) => evm::mul_high(self.word(x), self.word(y)),
            W::MulDiv(x, y, d) => evm::mul_div(self.word(x), self.word(y), self.word(d)),
            W::Not(x) => !self.word(x),
            W::Clz(x) => U256::from(self.word(x).leading_zeros()),
            W::Ite(c, x, y) => {
                if self.boolean(c) {
                    self.word(x)
                } else {
                    self.word(y)
                }
            }
            W::FromBool(c) => U256::from(u8::from(self.boolean(c))),
            W::Slice { hi, lo, x } => evm::extract(self.word(x), *hi, *lo),
            W::Halves(x, y) => {
                let low = |v: U256| v & (U256::MAX >> 128);
                (low(self.word(x)) << 128) | low(self.word(y))
            }
            W::Bytes { x, y, picks } => {
                let (x, y) = (self.word(x), self.word(y));
                let mut out = [0u8; 32];
                for ((slot, pick), (x, y)) in out
                    .iter_mut()
                    .zip(picks)
                    .zip(x.to_be_bytes::<32>().into_iter().zip(y.to_be_bytes::<32>()))
                {
                    *slot = match pick {
                        0 | 3 => x,
                        1 | 4 => y,
                        _ => 0,
                    };
                }
                U256::from_be_bytes(out)
            }
            W::Narrow(op, x, y) => {
                let byte = |v: U256| v & U256::from(0xffu8);
                evm::bin(*op, byte(self.word(x)), byte(self.word(y)), Width::BYTE)
            }
            W::Load(a, i) => self.array(a).get(self.word(i)),
            W::Fun(x) => self.fun.get(&self.word(x)).copied().unwrap_or(U256::ZERO),
        }
    }

    fn boolean(&self, b: &B) -> bool {
        match b {
            B::Const(c) => *c,
            B::Eq(x, y) => self.word(x) == self.word(y),
            B::Ult(x, y) => self.word(x) < self.word(y),
            B::Slt(x, y) => evm::slt(self.word(x), self.word(y), Width::WORD),
            B::Slt8(x, y) => {
                let byte = |v: U256| v & U256::from(0xffu8);
                evm::slt(byte(self.word(x)), byte(self.word(y)), Width::BYTE)
            }
            B::Not(x) => !self.boolean(x),
            B::And(x, y) => self.boolean(x) && self.boolean(y),
            B::Or(x, y) => self.boolean(x) || self.boolean(y),
        }
    }

    fn array(&self, a: &A) -> RefArray {
        match a {
            A::Mem => {
                let mut entries = BTreeMap::new();
                for (k, v) in &self.env.mem {
                    entries.insert(*k, *v);
                }
                RefArray {
                    default: self.env.mem_default,
                    entries,
                }
            }
            A::Const(v) => RefArray {
                default: self.word(v),
                entries: BTreeMap::new(),
            },
            A::Store(a, i, v) => {
                let mut array = self.array(a);
                array.entries.insert(self.word(i), self.word(v));
                array
            }
        }
    }
}

struct Builder<'a> {
    pool: &'a mut ExprPool,
    vars: [ExprId; 3],
    mem: ExprId,
    fun: FunId,
}

impl Builder<'_> {
    fn low(&mut self, x: ExprId, hi: u16) -> ExprId {
        self.pool.extract(hi, 0, x).unwrap()
    }

    fn word(&mut self, w: &W) -> ExprId {
        match w {
            W::Var(i) => self.vars[usize::from(*i)],
            W::Const(c) => self.pool.word(*c),
            W::Bin(op, x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                self.pool.bin(*op, x, y).unwrap()
            }
            W::AddMod(x, y, n) => {
                let (x, y, n) = (self.word(x), self.word(y), self.word(n));
                self.pool.addmod(x, y, n).unwrap()
            }
            W::MulMod(x, y, n) => {
                let (x, y, n) = (self.word(x), self.word(y), self.word(n));
                self.pool.mulmod(x, y, n).unwrap()
            }
            W::MulHigh(x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                self.pool.mul_high(x, y).unwrap()
            }
            W::MulDiv(x, y, d) => {
                let (x, y, d) = (self.word(x), self.word(y), self.word(d));
                self.pool.mul_div(x, y, d).unwrap()
            }
            W::Not(x) => {
                let x = self.word(x);
                self.pool.bv_not(x).unwrap()
            }
            W::Clz(x) => {
                let x = self.word(x);
                self.pool.clz(x).unwrap()
            }
            W::Ite(c, x, y) => {
                let (c, x, y) = (self.boolean(c), self.word(x), self.word(y));
                self.pool.ite(c, x, y).unwrap()
            }
            W::FromBool(c) => {
                let c = self.boolean(c);
                let (one, zero) = (self.pool.word(U256::from(1u8)), self.pool.word(U256::ZERO));
                self.pool.ite(c, one, zero).unwrap()
            }
            W::Slice { hi, lo, x } => {
                let x = self.word(x);
                let sliced = self.pool.extract(*hi, *lo, x).unwrap();
                self.pool.zero_extend(255 - (hi - lo), sliced).unwrap()
            }
            W::Halves(x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                let (x, y) = (self.low(x, 127), self.low(y, 127));
                self.pool.concat(x, y).unwrap()
            }
            W::Bytes { x, y, picks } => {
                let (x, y) = (self.word(x), self.word(y));
                let zero = self.pool.bv_const(U256::ZERO, Width::BYTE).unwrap();
                let mut word = None;
                for (i, pick) in (0u16..).zip(picks) {
                    let hi = 255 - 8 * i;
                    let byte = match pick {
                        0 => self.pool.extract(hi, hi - 7, x).unwrap(),
                        1 => self.pool.extract(hi, hi - 7, y).unwrap(),
                        3 | 4 => {
                            let index = self.pool.word(U256::from(i));
                            let value = if *pick == 3 { x } else { y };
                            let picked = self.pool.bin(BinOp::Byte, index, value).unwrap();
                            self.pool.extract(7, 0, picked).unwrap()
                        }
                        _ => zero,
                    };
                    word = Some(match word {
                        None => byte,
                        Some(high) => self.pool.concat(high, byte).unwrap(),
                    });
                }
                word.unwrap()
            }
            W::Narrow(op, x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                let (x, y) = (self.low(x, 7), self.low(y, 7));
                let narrow = self.pool.bin(*op, x, y).unwrap();
                self.pool.zero_extend(248, narrow).unwrap()
            }
            W::Load(a, i) => {
                let (a, i) = (self.array(a), self.word(i));
                self.pool.select(a, i).unwrap()
            }
            W::Fun(x) => {
                let x = self.word(x);
                self.pool.apply(self.fun, &[x]).unwrap()
            }
        }
    }

    fn boolean(&mut self, b: &B) -> ExprId {
        match b {
            B::Const(c) => self.pool.bool_const(*c),
            B::Eq(x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                self.pool.eq(x, y).unwrap()
            }
            B::Ult(x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                self.pool.ult(x, y).unwrap()
            }
            B::Slt(x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                self.pool.slt(x, y).unwrap()
            }
            B::Slt8(x, y) => {
                let (x, y) = (self.word(x), self.word(y));
                let (x, y) = (self.low(x, 7), self.low(y, 7));
                self.pool.slt(x, y).unwrap()
            }
            B::Not(x) => {
                let x = self.boolean(x);
                self.pool.not(x).unwrap()
            }
            B::And(x, y) => {
                let (x, y) = (self.boolean(x), self.boolean(y));
                self.pool.and(x, y).unwrap()
            }
            B::Or(x, y) => {
                let (x, y) = (self.boolean(x), self.boolean(y));
                self.pool.or(x, y).unwrap()
            }
        }
    }

    fn array(&mut self, a: &A) -> ExprId {
        match a {
            A::Mem => self.mem,
            A::Const(v) => {
                let v = self.word(v);
                self.pool.const_array(Width::WORD, v).unwrap()
            }
            A::Store(a, i, v) => {
                let (a, i, v) = (self.array(a), self.word(i), self.word(v));
                self.pool.store(a, i, v).unwrap()
            }
        }
    }
}

const WORD: Sort = Sort::BitVec(Width::WORD);
const MEM: Sort = Sort::Array {
    index: Width::WORD,
    value: Width::WORD,
};

fn setup(pool: &mut ExprPool) -> ([ExprId; 3], ExprId, FunId) {
    let vars = [
        pool.var("x0", WORD).unwrap(),
        pool.var("x1", WORD).unwrap(),
        pool.var("x2", WORD).unwrap(),
    ];
    let mem = pool.var("mem", MEM).unwrap();
    let fun = pool.declare_fun("f", vec![WORD], WORD).unwrap();
    (vars, mem, fun)
}

fn model(pool: &ExprPool, vars: [ExprId; 3], mem: ExprId, fun: FunId, env: &Env) -> Model {
    let var_id = |e: ExprId| pool.free_vars(e)[0];
    let mut model = Model::new();
    for (expr, value) in vars.iter().zip(env.vars) {
        model
            .assign(pool, var_id(*expr), Value::word(value))
            .unwrap();
    }
    let mut array = ArrayValue::constant(Width::WORD, Width::WORD, env.mem_default);
    for (k, v) in &env.mem {
        array.set(*k, *v);
    }
    model
        .assign(pool, var_id(mem), Value::Array(array))
        .unwrap();
    for (arg, result) in &env.fun {
        model
            .define(pool, fun, vec![Value::word(*arg)], Value::word(*result))
            .unwrap();
    }
    model
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2048))]

    #[test]
    fn simplified_expressions_evaluate_like_the_tree(ast in word_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let again = builder.word(&ast);
        prop_assert_eq!(id, again, "building the same tree twice must give the same ID");

        // Later `define`s of the same point overwrite earlier ones, as in the reference.
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));

        for node in pool.reachable(id) {
            pool.for_each_child(node, |child| assert!(child < node, "child IDs precede parents"));
        }
    }

    /// The normal form of a word, and of an equation and a comparison between words,
    /// evaluates as the tree does, and normalizing it again changes nothing.
    #[test]
    fn normal_forms_evaluate_like_the_tree(
        ast in prop_oneof![word_ast(), product_ast(), wide_ast(), flags_ast(), masked_ast()],
        other in word_ast(),
        env in env(),
    ) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let other = builder.word(&other);
        let equation = pool.eq(id, other).unwrap();
        let below = pool.ult(id, other).unwrap();
        let model = model(&pool, vars, mem, fun, &env);
        for root in [id, equation, below] {
            let normal = pool.unoptimize(root).unwrap();
            prop_assert_eq!(eval(&pool, &model, normal), eval(&pool, &model, root));
            prop_assert_eq!(pool.unoptimize(normal).unwrap(), normal, "the normal form is a fixed point");
        }
    }

    /// `substitute` walks only the subterms with a substituted variable below them; the
    /// rest must be what rebuilding them would give. `replace`, which rebuilds every
    /// reachable node, is the reference.
    #[test]
    fn substitution_skips_only_what_it_would_rebuild_unchanged(
        ast in word_ast(),
        pinned in prop::collection::vec((0usize..3, word()), 1..3),
    ) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let mut by_var = rustc_hash::FxHashMap::default();
        let mut by_term = rustc_hash::FxHashMap::default();
        for (at, value) in pinned {
            let constant = pool.word(value);
            by_var.insert(pool.free_vars(vars[at])[0], constant);
            by_term.insert(vars[at], constant);
        }
        let skipping = pool.substitute(&[id], &by_var).unwrap();
        let rebuilding = pool.replace(&[id], &by_term).unwrap();
        for node in pool.reachable(id) {
            prop_assert_eq!(
                skipping.get(&node).copied().unwrap_or(node),
                rebuilding.get(&node).copied().unwrap_or(node),
            );
        }
    }

    #[test]
    fn known_bits_evaluate_like_the_tree(ast in known_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    #[test]
    fn products_evaluate_like_the_tree(ast in product_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    #[test]
    fn combined_flags_evaluate_like_the_tree(ast in flags_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    #[test]
    fn wide_products_evaluate_like_the_tree(ast in wide_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    #[test]
    fn narrow_high_words_evaluate_like_the_tree(ast in narrow_high_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    /// A short operand of length `n` times `2^(257 - n) - 1`, one bit longer than the rest of the
    /// word: its high word is 1 whenever the operand passes about `2^(n - 1)`, so a length
    /// bound one bit too small folds a high word that isn't 0.
    #[test]
    fn high_words_at_the_length_edge_evaluate_like_the_tree(
        x in narrow_operand(),
        env in env(),
    ) {
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let factor = U256::MAX >> (reference.word(&x).bit_len().max(1) - 1);
        let ast = W::MulHigh(Box::new(x), Box::new(W::Const(factor)));
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    #[test]
    fn solar_forms_evaluate_like_the_tree(ast in solar_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }

    #[test]
    fn masked_merges_evaluate_like_the_tree(ast in masked_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        let reference = Reference { env: &env, fun: env.fun.iter().copied().collect() };
        let model = model(&pool, vars, mem, fun, &env);
        prop_assert_eq!(eval(&pool, &model, id), Value::word(reference.word(&ast)));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(2048))]

    /// A set of values never misses the value an expression takes.
    #[test]
    fn a_value_set_holds_the_value(ast in word_ast(), env in env()) {
        let mut pool = ExprPool::new();
        let (vars, mem, fun) = setup(&mut pool);
        let mut builder = Builder { pool: &mut pool, vars, mem, fun };
        let id = builder.word(&ast);
        if let Some(values) = pool.values(id, 16) {
            let model = model(&pool, vars, mem, fun, &env);
            let Value::Bv { value, width: _ } = eval(&pool, &model, id) else {
                panic!("a word evaluates to a bitvector");
            };
            prop_assert!(values.contains(&value), "{value} not in {values:?}");
        }
    }
}

/// `EXP` operands: powers of two, small numbers and anything.
fn exp_operand() -> impl Strategy<Value = U256> {
    prop_oneof![
        (0usize..256).prop_map(|k| U256::from(1u8) << k),
        (0u64..300).prop_map(U256::from),
        any::<[u64; 4]>().prop_map(U256::from_limbs),
    ]
}

proptest! {
    /// Sign-extending a sign-extended word evaluates as the EVM's, folded or not.
    #[test]
    fn nested_sign_extensions_match_evm(
        outer in 0u8..33,
        inner in 0u8..33,
        value in any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ) {
        let mut pool = ExprPool::new();
        let v = pool.var("v", Sort::BitVec(Width::WORD)).unwrap();
        let (outer, inner) = (U256::from(outer), U256::from(inner));
        let (outer_byte, inner_byte) = (pool.word(outer), pool.word(inner));
        let once = pool.bin(BinOp::SignExtend, inner_byte, v).unwrap();
        let twice = pool.bin(BinOp::SignExtend, outer_byte, once).unwrap();
        let mut model = Model::new();
        let var = pool.free_vars(v)[0];
        model
            .assign(&pool, var, Value::Bv { value, width: Width::WORD })
            .unwrap();
        let expected = evm::bin(
            BinOp::SignExtend,
            outer,
            evm::bin(BinOp::SignExtend, inner, value, Width::WORD),
            Width::WORD,
        );
        prop_assert_eq!(
            eval(&pool, &model, twice),
            Value::Bv { value: expected, width: Width::WORD }
        );
    }
}

proptest! {
    /// `EXP` with one operand known evaluates as the EVM's, and is written in exact
    /// operations, with no `EXP` left, when the exponent is known or the base is even,
    /// 0 included: an odd base takes a bound on the exponent.
    #[test]
    fn exact_powers_match_evm(base in exp_operand(), exponent in exp_operand()) {
        for known_base in [true, false] {
            let mut pool = ExprPool::new();
            let v = pool.var("v", Sort::BitVec(Width::WORD)).unwrap();
            let (a, b, value) = if known_base {
                (pool.word(base), v, exponent)
            } else {
                (v, pool.word(exponent), base)
            };
            let power = pool.bin(BinOp::Exp, a, b).unwrap();
            let mut model = Model::new();
            let var = pool.free_vars(v)[0];
            model
                .assign(&pool, var, Value::Bv { value, width: Width::WORD })
                .unwrap();
            let expected = evm::bin(BinOp::Exp, base, exponent, Width::WORD);
            prop_assert_eq!(
                eval(&pool, &model, power),
                Value::Bv { value: expected, width: Width::WORD }
            );
            let exps = pool
                .reachable(power)
                .into_iter()
                .filter(|&id| matches!(pool.node(id), Node::Bin(BinOp::Exp, _, _)))
                .count();
            if !known_base || !base.bit(0) {
                prop_assert_eq!(exps, 0);
            }
        }
    }

    /// A known base to an exponent a byte bounds evaluates as the EVM's, with no `EXP`
    /// left, odd bases too.
    #[test]
    fn known_bases_to_byte_exponents_are_exact(base in exp_operand(), exponent in 0u64..256) {
        let mut pool = ExprPool::new();
        let v = pool.var("v", Sort::BitVec(Width::WORD)).unwrap();
        let byte = pool.word(U256::from(0xffu8));
        let masked = pool.bin(BinOp::And, v, byte).unwrap();
        let base_id = pool.word(base);
        let power = pool.bin(BinOp::Exp, base_id, masked).unwrap();
        let exponent = U256::from(exponent);
        let mut model = Model::new();
        let var = pool.free_vars(v)[0];
        model
            .assign(&pool, var, Value::Bv { value: exponent, width: Width::WORD })
            .unwrap();
        let expected = evm::bin(BinOp::Exp, base, exponent, Width::WORD);
        prop_assert_eq!(
            eval(&pool, &model, power),
            Value::Bv { value: expected, width: Width::WORD }
        );
        let exps = pool
            .reachable(power)
            .into_iter()
            .filter(|&id| matches!(pool.node(id), Node::Bin(BinOp::Exp, _, _)))
            .count();
        prop_assert_eq!(exps, 0);
    }
}

/// Every even base 2^k * m, as a power of two (a shift) and with m = 3 (a table), at the
/// exponents around the first that wraps it to 0, ceil(256 / k).
#[test]
fn even_bases_wrap_at_the_right_exponent() {
    let mut pool = ExprPool::new();
    let e = pool.var("e", Sort::BitVec(Width::WORD)).unwrap();
    let var = pool.free_vars(e)[0];
    for (k, m) in (1..256usize).flat_map(|k| [(k, 1u8), (k, 3)]) {
        let base = U256::from(m) << k;
        if base.trailing_zeros() != k {
            continue;
        }
        let base_id = pool.word(base);
        let power = pool.bin(BinOp::Exp, base_id, e).unwrap();
        let first_zero = 256usize.div_ceil(k);
        for exponent in [first_zero - 1, first_zero, first_zero + 1] {
            let exponent = U256::from(exponent);
            let mut model = Model::new();
            model
                .assign(
                    &pool,
                    var,
                    Value::Bv {
                        value: exponent,
                        width: Width::WORD,
                    },
                )
                .unwrap();
            assert_eq!(
                eval(&pool, &model, power),
                Value::Bv {
                    value: evm::bin(BinOp::Exp, base, exponent, Width::WORD),
                    width: Width::WORD
                },
                "{m} * 2^{k} ** {exponent}"
            );
        }
    }
}
