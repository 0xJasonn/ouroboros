//! `ouroboros_expr::evm` must agree with evm2 on every arithmetic, comparison and bit
//! operation. Each case runs `PUSH32 .. OP` and returns the top of the stack.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use alloy_consensus::TxLegacy;
use alloy_consensus::transaction::Recovered;
use alloy_primitives::U256;
use alloy_primitives::{Address, Bytes, TxKind, address};
use evm2::{
    AccountInfo, BaseEvmTypes, Evm, Precompiles, SpecId, bytecode::Bytecode, env::BlockEnvExt,
    ethereum::TxEnvelope, evm::InMemoryDB, interpreter::InstrStop,
};
use ouroboros_expr::{BinOp, Width, evm};
use proptest::prelude::*;

/// Runs `PUSH32 operands[n-1] .. PUSH32 operands[0] opcode` and returns the result, so
/// `operands[0]` is the top of the stack when `opcode` runs.
fn evm2_op(opcode: u8, operands: &[U256]) -> U256 {
    let mut code = Vec::new();
    for operand in operands.iter().rev() {
        code.push(0x7f);
        code.extend_from_slice(&operand.to_be_bytes::<32>());
    }
    // opcode, PUSH1 0, MSTORE, PUSH1 32, PUSH1 0, RETURN
    code.extend_from_slice(&[opcode, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3]);

    let target = address!("0x1000000000000000000000000000000000000001");
    let mut db = InMemoryDB::default();
    db.insert_account_info(
        &target,
        AccountInfo::default().with_code(Bytecode::new_legacy(Bytes::from(code))),
    );
    let block = BlockEnvExt {
        gas_limit: U256::from(1_000_000u32),
        ..BlockEnvExt::default()
    };
    let mut evm: Evm<'_, BaseEvmTypes> = Evm::new(
        SpecId::OSAKA,
        block,
        evm2::ethereum::ethereum_tx_registry(SpecId::OSAKA),
        db,
        Precompiles::base(SpecId::OSAKA),
    );
    let request = TxLegacy {
        gas_limit: 1_000_000,
        to: TxKind::Call(target),
        ..TxLegacy::default()
    };
    let request = Recovered::new_unchecked(TxEnvelope::Legacy(request), Address::ZERO);
    let result = evm.transact(&request).unwrap().commit();
    assert_eq!(result.stop, InstrStop::Return, "opcode {opcode:#04x}");
    U256::from_be_slice(&result.output)
}

fn binop_opcode(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 0x01,
        BinOp::Mul => 0x02,
        BinOp::Sub => 0x03,
        BinOp::Div => 0x04,
        BinOp::SDiv => 0x05,
        BinOp::Mod => 0x06,
        BinOp::SMod => 0x07,
        BinOp::Exp => 0x0a,
        BinOp::SignExtend => 0x0b,
        BinOp::And => 0x16,
        BinOp::Or => 0x17,
        BinOp::Xor => 0x18,
        BinOp::Byte => 0x1a,
        BinOp::Shl => 0x1b,
        BinOp::Shr => 0x1c,
        BinOp::Sar => 0x1d,
    }
}

const BINOPS: [BinOp; 16] = [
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

/// The edges where EVM semantics differ from naive arithmetic.
fn edges() -> Vec<U256> {
    let min = U256::from(1u8) << 255;
    vec![
        U256::ZERO,
        U256::from(1u8),
        U256::from(2u8),
        U256::from(31u8),
        U256::from(32u8),
        U256::from(255u8),
        U256::from(256u16),
        U256::MAX,
        U256::MAX - U256::from(1u8),
        min,
        min - U256::from(1u8),
    ]
}

/// Words weighted toward [`edges`].
fn word() -> impl Strategy<Value = U256> {
    prop_oneof![
        prop::sample::select(edges()),
        (0u16..300).prop_map(U256::from),
        // Small negative numbers, near where unsigned values wrap.
        (0u16..300).prop_map(|k| U256::MAX - U256::from(k)),
        // Around 2^128 and 2^64, where products wrap.
        (0u8..3, prop::sample::select(vec![64usize, 128]))
            .prop_map(|(k, shift)| (U256::from(1u8) << shift) + U256::from(k) - U256::from(1u8)),
        any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ]
}

fn bool_word(b: bool) -> U256 {
    U256::from(u8::from(b))
}

proptest! {
    #[test]
    fn binops_match_evm2(op in prop::sample::select(BINOPS.to_vec()), a in word(), b in word()) {
        prop_assert_eq!(evm::bin(op, a, b, Width::WORD), evm2_op(binop_opcode(op), &[a, b]), "{:?}", op);
    }

    #[test]
    fn modular_ops_match_evm2(a in word(), b in word(), n in word()) {
        prop_assert_eq!(evm::addmod(a, b, n), evm2_op(0x08, &[a, b, n]));
        prop_assert_eq!(evm::mulmod(a, b, n), evm2_op(0x09, &[a, b, n]));
    }

    #[test]
    fn comparisons_match_evm2(a in word(), b in word()) {
        prop_assert_eq!(bool_word(evm::ult(a, b)), evm2_op(0x10, &[a, b]));
        prop_assert_eq!(bool_word(evm::ult(b, a)), evm2_op(0x11, &[a, b]));
        prop_assert_eq!(bool_word(evm::slt(a, b, Width::WORD)), evm2_op(0x12, &[a, b]));
        prop_assert_eq!(bool_word(evm::slt(b, a, Width::WORD)), evm2_op(0x13, &[a, b]));
        prop_assert_eq!(bool_word(a == b), evm2_op(0x14, &[a, b]));
    }

    #[test]
    fn unary_ops_match_evm2(a in word()) {
        prop_assert_eq!(bool_word(a == U256::ZERO), evm2_op(0x15, &[a]));
        prop_assert_eq!(evm::not(a, Width::WORD), evm2_op(0x19, &[a]));
        prop_assert_eq!(evm::clz(a), evm2_op(0x1e, &[a]));
    }
}

/// Every shift amount, byte index and sign-extension width from 0 to 300, against
/// values whose bytes are all distinct: the boundaries random sampling rarely hits.
#[test]
fn small_operands_match_evm2_exhaustively() {
    let min = U256::from(1u8) << 255;
    let distinct_bytes = U256::from_be_bytes(core::array::from_fn::<u8, 32, _>(|i| {
        u8::try_from(i).unwrap() + 1
    }));
    let values = [
        U256::ZERO,
        U256::from(1u8),
        U256::from(0x80u8),
        U256::from(0xffu8),
        U256::MAX,
        min,
        min - U256::from(1u8),
        distinct_bytes,
        distinct_bytes | min,
    ];
    let ops = [
        BinOp::Shl,
        BinOp::Shr,
        BinOp::Sar,
        BinOp::Byte,
        BinOp::SignExtend,
    ];
    for small in 0u16..=300 {
        let a = U256::from(small);
        for &b in &values {
            for op in ops {
                assert_eq!(
                    evm::bin(op, a, b, Width::WORD),
                    evm2_op(binop_opcode(op), &[a, b]),
                    "{op:?}({a}, {b:#x})"
                );
            }
        }
    }
    for k in 0..256 {
        let bit = U256::from(1u8) << k;
        for a in [bit, bit - U256::from(1u8), bit | (bit >> 1)] {
            assert_eq!(evm::clz(a), evm2_op(0x1e, &[a]), "CLZ({a:#x})");
        }
    }
}

/// Every binary operation on every pair of [`edges`], which random sampling meets too rarely
/// to try each one: `SDIV(MIN, -1)`, `SMOD(MIN, -1)` and division by zero among them.
#[test]
fn edge_pairs_match_evm2_exhaustively() {
    for op in BINOPS {
        for a in edges() {
            for b in edges() {
                assert_eq!(
                    evm::bin(op, a, b, Width::WORD),
                    evm2_op(binop_opcode(op), &[a, b]),
                    "{op:?}({a:#x}, {b:#x})"
                );
            }
        }
    }
}
