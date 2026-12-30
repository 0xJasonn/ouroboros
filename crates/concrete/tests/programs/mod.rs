//! Programs and transactions for the differential tests: items assembled into bytecode (the
//! generator of `crates/evm/tests/vs_evm2.rs`), so memory offsets stay small and jumps
//! usually land on a `JUMPDEST`, each ending by storing the top of the stack and returning
//! all of memory.

use alloy_primitives::{Address, B256, U256, address};
use proptest::prelude::*;

// ---------- programs ----------

#[derive(Clone, Debug)]
pub(crate) enum Item {
    /// An instruction that takes its operands from the stack.
    Op(u8),
    Push(U256),
    /// A memory or storage instruction with small arguments pushed just before it, the
    /// first on top.
    Mem(u8, Vec<u16>),
    /// `PUSH2 target JUMP` to the n-th `JUMPDEST`, wrapping around.
    Jump(usize),
    JumpI(usize),
    /// `PUSH2 pc JUMP` to any byte offset.
    RawJump(u16),
    /// Bytes as they are, with no `JUMPDEST` among their instructions.
    Raw(Vec<u8>),
    Dest,
    /// `DUP1 PUSH1 0x80+k SSTORE`: the top word goes to storage, where it is compared, so
    /// results that never reach the returned word still count.
    Keep(u8),
}

/// Arithmetic, comparison and bit operations, environment and block reads, and stack and
/// memory operations whose operands come from the stack as they are.
pub(crate) const STACK_OPS: &[u8] = &[
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x10, 0x11, 0x12, 0x13, 0x14,
    0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x50, 0x58, 0x59, 0x5f, 0x80, 0x81,
    0x82, 0x83, 0x8f, 0x90, 0x91, 0x92, 0x9f, 0x51, 0x52, 0x53, 0x30, 0x32, 0x33, 0x34, 0x35, 0x36,
    0x38, 0x3a, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0x49, 0x4a, 0x3b, 0x3d, 0x3f, 0x31, 0x47,
    0x40,
];

/// Halts on their own: `STOP`, `INVALID`, bytes that are no instruction, and
/// `SELFDESTRUCT`, to the address on the stack.
pub(crate) const ENDING_OPS: &[u8] = &[0x00, 0xfe, 0x0c, 0x21, 0x4b, 0xef, 0xff];

pub(crate) fn word() -> impl Strategy<Value = U256> {
    let min = U256::from(1u8) << 255;
    prop_oneof![
        prop::sample::select(vec![
            U256::ZERO,
            U256::from(1u8),
            U256::from(2u8),
            U256::from(31u8),
            U256::from(32u8),
            U256::from(255u8),
            U256::from(256u16),
            U256::MAX,
            min,
            min - U256::from(1u8),
        ]),
        (0u16..300).prop_map(U256::from),
        (0u16..300).prop_map(|k| U256::MAX - U256::from(k)),
        (0u8..3, prop::sample::select(vec![64usize, 128]))
            .prop_map(|(k, shift)| (U256::from(1u8) << shift) + U256::from(k) - U256::from(1u8)),
        // Fits in 32 bits, then just past: the two ways `Code` stores a push.
        prop::sample::select(vec![u64::from(u32::MAX), u64::from(u32::MAX) + 1])
            .prop_map(U256::from),
        any::<[u8; 32]>().prop_map(U256::from_be_bytes),
    ]
}

/// The target, the callee, an empty account, or an address with no account.
pub(crate) fn account() -> impl Strategy<Value = Address> {
    prop::sample::select(vec![TARGET, CALLEE, EMPTY, Address::repeat_byte(0x33)])
}

pub(crate) fn item() -> impl Strategy<Value = Item> {
    let offset = 0u16..2048;
    let size = prop_oneof![Just(0u16), 0u16..256];
    let key = 0u16..4;
    prop_oneof![
        8 => prop::sample::select(STACK_OPS).prop_map(Item::Op),
        6 => word().prop_map(Item::Push),
        1 => prop::sample::select(ENDING_OPS).prop_map(Item::Op),
        1 => offset.clone().prop_map(|o| Item::Mem(0x51, vec![o])),
        1 => offset.clone().prop_map(|o| Item::Mem(0x52, vec![o])),
        1 => offset.clone().prop_map(|o| Item::Mem(0x53, vec![o])),
        1 => (offset.clone(), offset.clone(), size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x5e, vec![dst, src, len])),
        1 => (offset.clone(), size.clone()).prop_map(|(o, len)| Item::Mem(0xf3, vec![o, len])),
        1 => (offset.clone(), size.clone()).prop_map(|(o, len)| Item::Mem(0xfd, vec![o, len])),
        1 => (offset.clone(), 0u16..300, size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x37, vec![dst, src, len])),
        1 => (offset.clone(), 0u16..300, size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x39, vec![dst, src, len])),
        1 => (offset.clone(), size.clone()).prop_map(|(o, len)| Item::Mem(0x20, vec![o, len])),
        1 => (offset.clone(), 0u16..64, size.clone())
            .prop_map(|(dst, src, len)| Item::Mem(0x3e, vec![dst, src, len])),
        1 => (account(), prop::sample::select(&[0x3bu8, 0x3f, 0x31][..])).prop_map(|(account, op)| {
            let mut code = vec![0x73];
            code.extend_from_slice(account.as_slice());
            code.push(op);
            Item::Raw(code)
        }),
        1 => (account(), offset.clone(), 0u16..300, size.clone()).prop_map(|(account, dst, src, len)| {
            let mut code: Vec<u8> = [len, src, dst].into_iter().flat_map(push2).collect();
            code.push(0x73);
            code.extend_from_slice(account.as_slice());
            code.push(0x3c);
            Item::Raw(code)
        }),
        1 => (offset, size, prop::collection::vec(any::<u16>(), 0..=4)).prop_map(|(o, len, topics)| {
            let op = 0xa0 + u8::try_from(topics.len()).unwrap();
            let mut args = vec![o, len];
            args.extend(topics);
            Item::Mem(op, args)
        }),
        // BLOCKHASH of the block `back` before this one: PUSH2 back NUMBER SUB BLOCKHASH,
        // on both sides of the 256 blocks it reads.
        1 => prop_oneof![Just(256u16), Just(257), 0u16..300].prop_map(|back| {
            let mut code = push2(back).to_vec();
            code.extend([0x43, 0x03, 0x40]);
            Item::Raw(code)
        }),
        1 => key.clone().prop_map(|key| Item::Mem(0x54, vec![key])),
        1 => (key.clone(), any::<u16>()).prop_map(|(key, value)| Item::Mem(0x55, vec![key, value])),
        1 => key.clone().prop_map(|key| Item::Mem(0x5c, vec![key])),
        1 => (key, any::<u16>()).prop_map(|(key, value)| Item::Mem(0x5d, vec![key, value])),
        1 => any::<usize>().prop_map(Item::Jump),
        2 => any::<usize>().prop_map(Item::JumpI),
        1 => (0u16..200).prop_map(Item::RawJump),
        2 => Just(Item::Dest),
        3 => (0u8..16).prop_map(Item::Keep),
    ]
}

/// An instruction whose first operand is a small constant pushed just before it, as the
/// fast stream folds into the instruction, or whose second operand is one (folded with the
/// operands swapped where the instruction allows), on a stack deep enough that every section
/// runs there; then its result, if any, goes to storage.
pub(crate) fn constant_operand() -> impl Strategy<Value = Vec<Item>> {
    const BINARY: &[u8] = &[
        0x01, 0x02, 0x03, 0x16, 0x17, 0x18, 0x14, 0x10, 0x11, 0x1b, 0x1c,
    ];
    prop_oneof![
        (word(), 0u16..300, prop::sample::select(BINARY), 0u8..16).prop_map(|(b, a, op, k)| vec![
            Item::Push(b),
            Item::Push(U256::from(a)),
            Item::Op(op),
            Item::Keep(k)
        ]),
        (0u16..300, word(), prop::sample::select(BINARY), 0u8..16).prop_map(|(a, b, op, k)| vec![
            Item::Push(U256::from(a)),
            Item::Push(b),
            Item::Op(op),
            Item::Keep(k)
        ]),
        (word(), 0u16..2048).prop_map(|(value, offset)| vec![
            Item::Push(value),
            Item::Push(U256::from(offset)),
            Item::Op(0x52),
        ]),
        (
            prop::sample::select(&[0x51u8, 0x35, 0x54][..]),
            0u16..300,
            0u8..16
        )
            .prop_map(|(op, at, k)| vec![
                Item::Push(U256::from(at)),
                Item::Op(op),
                Item::Keep(k)
            ]),
    ]
}

/// Branches on `ISZERO` (once or twice) or `EQ` of small words, which the fast stream fuses
/// into the branch; a `DUP` keeps a condition alive and a `SWAP` moves `EQ`'s operands,
/// which must stop the fusion.
pub(crate) fn branch_condition() -> impl Strategy<Value = Vec<Item>> {
    let small = || (0u8..3).prop_map(U256::from);
    prop_oneof![
        (small(), 0usize..3, 0usize..4, 0u8..16).prop_map(|(x, n, to, k)| {
            let mut items = vec![Item::Push(x)];
            items.extend(std::iter::repeat_n(Item::Op(0x15), n));
            items.extend([Item::JumpI(to), Item::Keep(k)]);
            items
        }),
        (small(), small(), 0usize..4).prop_map(|(a, b, to)| vec![
            Item::Push(a),
            Item::Push(b),
            Item::Op(0x14),
            Item::JumpI(to),
        ]),
        (small(), 0usize..4, 0u8..16).prop_map(|(x, to, k)| vec![
            Item::Push(x),
            Item::Op(0x15),
            Item::Op(0x80),
            Item::JumpI(to),
            Item::Keep(k),
        ]),
        (small(), small(), 0usize..4, 0u8..16).prop_map(|(a, b, to, k)| vec![
            Item::Push(a),
            Item::Push(b),
            Item::Op(0x90),
            Item::Op(0x81),
            Item::Op(0x14),
            Item::JumpI(to),
            Item::Keep(k),
        ]),
        Just(vec![Item::Dest]),
    ]
}

pub(crate) fn push_bytes(value: U256) -> Vec<u8> {
    let len = value.byte_len();
    let mut out = vec![0x5f + u8::try_from(len).unwrap()];
    out.extend_from_slice(&value.to_be_bytes::<32>()[32 - len..]);
    out
}

pub(crate) fn push2(value: u16) -> [u8; 3] {
    let [hi, lo] = value.to_be_bytes();
    [0x61, hi, lo]
}

/// `prelude` pushed first, so operations have operands to work on.
pub(crate) fn assemble(prelude: &[U256], items: &[Item]) -> Vec<u8> {
    let len = |item: &Item| match item {
        Item::Op(_) | Item::Dest => 1,
        Item::Push(value) => push_bytes(*value).len(),
        Item::Mem(_, args) => 3 * args.len() + 1,
        Item::Jump(_) | Item::JumpI(_) | Item::RawJump(_) | Item::Keep(_) => 4,
        Item::Raw(bytes) => bytes.len(),
    };
    let mut code: Vec<u8> = prelude
        .iter()
        .flat_map(|&value| push_bytes(value))
        .collect();
    let mut dests = Vec::new();
    let mut pc = code.len();
    for item in items {
        if matches!(item, Item::Dest) {
            dests.push(u16::try_from(pc).unwrap());
        }
        pc += len(item);
    }
    let target = |n: usize| {
        if dests.is_empty() {
            u16::MAX
        } else {
            dests[n % dests.len()]
        }
    };
    for item in items {
        match item {
            Item::Op(op) => code.push(*op),
            Item::Push(value) => code.extend(push_bytes(*value)),
            Item::Mem(op, args) => {
                for &arg in args.iter().rev() {
                    code.extend(push2(arg));
                }
                code.push(*op);
            }
            Item::Jump(n) => {
                code.extend(push2(target(*n)));
                code.push(0x56);
            }
            Item::JumpI(n) => {
                code.extend(push2(target(*n)));
                code.push(0x57);
            }
            Item::RawJump(pc) => {
                code.extend(push2(*pc));
                code.push(0x56);
            }
            Item::Dest => code.push(0x5b),
            Item::Raw(bytes) => code.extend_from_slice(bytes),
            Item::Keep(k) => code.extend_from_slice(&[0x80, 0x60, 0x80 + k, 0x55]),
        }
    }
    // PUSH0 MSTORE MSIZE PUSH0 RETURN
    code.extend_from_slice(&[0x5f, 0x52, 0x59, 0x5f, 0xf3]);
    code
}

/// A call the target makes to [`CALLEE`] or a precompile: the opcode, the value `CALL` and
/// `CALLCODE` send, the gas it forwards, and where the return data goes.
#[derive(Clone, Debug)]
pub(crate) struct CallSite {
    pub(crate) op: u8,
    pub(crate) to: Address,
    pub(crate) value: u8,
    pub(crate) gas: u32,
    pub(crate) ret_offset: u16,
    pub(crate) ret_size: u16,
}

pub(crate) fn call_site() -> impl Strategy<Value = CallSite> {
    (
        prop::sample::select(&[0xf1u8, 0xf2, 0xf4, 0xfa][..]),
        prop_oneof![3 => Just(CALLEE), 1 => precompile()],
        prop_oneof![2 => Just(0u8), 1 => any::<u8>()],
        // Little enough, now and then, that a precompile runs out.
        prop_oneof![3 => Just(CALL_GAS), 1 => 0u32..20_000],
        0u16..0x100,
        prop_oneof![Just(0u16), 0u16..0x40],
    )
        .prop_map(|(op, to, value, gas, ret_offset, ret_size)| CallSite {
            op,
            to,
            value,
            gas,
            ret_offset,
            ret_size,
        })
}

/// Gas a call forwards unless it names less: plenty for a generated callee in evm2; the
/// engine ignores it.
pub(crate) const CALL_GAS: u32 = 3_000_000;

/// Each precompile Osaka has.
pub(crate) fn precompile() -> impl Strategy<Value = Address> {
    let mut addresses: Vec<Address> = (1u8..=0x11).map(Address::with_last_byte).collect();
    addresses.push(address!("0x0000000000000000000000000000000000000100"));
    prop::sample::select(addresses)
}

/// Inputs for the precompiles: zeros and random bytes at the lengths they take, and valid
/// inputs for the ones whose validity random bytes rarely reach (`modexp` with small
/// lengths, bn254 sums and multiples of its generator, `blake2f` with few rounds).
pub(crate) fn precompile_input() -> impl Strategy<Value = Vec<u8>> {
    const LENGTHS: &[usize] = &[0, 32, 64, 96, 128, 160, 192, 213, 256, 288, 384, 512];
    let word = |n: u64| U256::from(n).to_be_bytes::<32>();
    let generator = [word(1), word(2)].concat();
    prop_oneof![
        prop::sample::select(LENGTHS).prop_map(|n| vec![0u8; n]),
        prop::sample::select(LENGTHS).prop_flat_map(|n| prop::collection::vec(any::<u8>(), n)),
        (1u64..4, 0u64..4, 1u64..4).prop_flat_map(move |(base, exponent, modulus)| {
            let header = [word(base), word(exponent), word(modulus)].concat();
            let len = usize::try_from(base + exponent + modulus).unwrap_or(0);
            prop::collection::vec(any::<u8>(), len)
                .prop_map(move |tail| [header.clone(), tail].concat())
        }),
        Just([generator.clone(), generator.clone()].concat()),
        any::<u64>().prop_map(move |k| [generator.clone(), word(k).to_vec()].concat()),
        (0u32..16, prop::collection::vec(any::<u8>(), 208), 0u8..3).prop_map(
            |(rounds, body, flag)| {
                let mut input = rounds.to_be_bytes().to_vec();
                input.extend(body);
                input.push(flag);
                input
            }
        ),
    ]
}

/// Code that passes its calldata to each call site's callee, then returns its memory:
/// the calldata, what each call copied back, each call's success at 0x200 onwards, its own
/// balance at 0x2a0, and the last call's return data size at 0x2c0 and its data from 0x2e0.
pub(crate) fn caller_code(sites: &[CallSite]) -> Vec<u8> {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37];
    for (i, site) in (0u16..).zip(sites) {
        code.extend(push2(site.ret_size));
        code.extend(push2(site.ret_offset));
        code.extend([0x36, 0x5f]);
        if matches!(site.op, 0xf1 | 0xf2) {
            code.extend([0x60, site.value]);
        }
        code.push(0x73);
        code.extend_from_slice(site.to.as_slice());
        code.push(0x62);
        code.extend_from_slice(&site.gas.to_be_bytes()[1..]);
        code.push(site.op);
        code.extend(push2(0x200 + 0x20 * i));
        code.push(0x52);
    }
    // SELFBALANCE PUSH2 0x2a0 MSTORE
    code.extend([0x47, 0x61, 0x02, 0xa0, 0x52]);
    // RETURNDATASIZE PUSH2 0x2c0 MSTORE
    code.extend([0x3d, 0x61, 0x02, 0xc0, 0x52]);
    // RETURNDATASIZE PUSH0 PUSH2 0x2e0 RETURNDATACOPY
    code.extend([0x3d, 0x5f, 0x61, 0x02, 0xe0, 0x3e]);
    // RETURNDATASIZE PUSH2 0x2e0 ADD PUSH0 RETURN
    code.extend([0x3d, 0x61, 0x02, 0xe0, 0x01, 0x5f, 0xf3]);
    code
}

/// Initcode that writes `first` to memory and returns `size` bytes of it as the code.
pub(crate) fn returning(first: u8, size: u16) -> Vec<u8> {
    // PUSH1 first PUSH0 MSTORE8 PUSH2 size PUSH0 RETURN
    let mut code = vec![0x60, first, 0x5f, 0x53];
    code.extend(push2(size));
    code.extend([0x5f, 0xf3]);
    code
}

/// Initcode that creates `child`, stores the child's address, then returns a zero word as
/// its code or, if `reverts`, reverts, which undoes the child.
pub(crate) fn nested(child: &[u8], reverts: bool) -> Vec<u8> {
    const PREFIX: u16 = 22;
    let len = u16::try_from(child.len()).unwrap_or(u16::MAX);
    // PUSH2 len PUSH2 PREFIX PUSH0 CODECOPY PUSH2 len PUSH0 PUSH0 CREATE PUSH0 SSTORE
    let mut code = push2(len).to_vec();
    code.extend(push2(PREFIX));
    code.extend([0x5f, 0x39]);
    code.extend(push2(len));
    code.extend([0x5f, 0x5f, 0xf0, 0x5f, 0x55]);
    // PUSH1 0x20 PUSH2 0x100 RETURN or REVERT
    let end = if reverts { 0xfd } else { 0xf3 };
    code.extend([0x60, 0x20, 0x61, 0x01, 0x00, end]);
    debug_assert_eq!(code.len(), usize::from(PREFIX));
    code.extend_from_slice(child);
    code
}

/// Initcode: code returned at sizes around the limit and with first bytes that deploy, fail
/// when called, or are refused (`0xEF`); a revert with data; an invalid opcode; running out
/// of gas; random code then a word of memory returned; and a nested create.
pub(crate) fn initcode() -> impl Strategy<Value = Vec<u8>> {
    let sizes = prop_oneof![
        4 => prop::sample::select(&[0u16, 1, 32][..]),
        1 => prop::sample::select(&[0x6000u16, 0x6001][..]),
    ];
    let firsts = prop::sample::select(&[0x00u8, 0x60, 0xef, 0xfe][..]);
    let returns = (sizes, firsts).prop_map(|(size, first)| returning(first, size));
    prop_oneof![
        6 => returns.clone(),
        // PUSH1 b PUSH0 MSTORE PUSH1 0x20 PUSH0 REVERT
        1 => any::<u8>().prop_map(|b| vec![0x60, b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xfd]),
        1 => Just(vec![0xfe]),
        // PUSH4 0x00ffffff MLOAD: more memory than the gas pays for.
        1 => Just(vec![0x63, 0x00, 0xff, 0xff, 0xff, 0x51]),
        // ... PUSH1 0x20 PUSH0 RETURN, with no `GAS`, symbolic in the engine.
        3 => raw_code().prop_filter("GAS", |code| !code.contains(&0x5a)).prop_map(|mut code| {
            code.extend([0x60, 0x20, 0x5f, 0xf3]);
            code
        }),
        2 => (returns, any::<bool>()).prop_map(|(child, reverts)| nested(&child, reverts)),
    ]
}

/// A `CREATE` or `CREATE2` the target makes: the value it sends, `CREATE2`'s salt (few, so
/// that two sites collide), the initcode, the size it passes (now and then the initcode
/// limit or one past it, over memory the initcode doesn't fill), and whether the target then
/// calls what it created.
#[derive(Clone, Debug)]
pub(crate) struct CreateSite {
    pub(crate) op: u8,
    pub(crate) value: u8,
    pub(crate) salt: u8,
    pub(crate) init: Vec<u8>,
    pub(crate) size: u16,
    pub(crate) call: bool,
}

pub(crate) fn create_site() -> impl Strategy<Value = CreateSite> {
    (
        prop::sample::select(&[0xf0u8, 0xf5][..]),
        prop_oneof![4 => Just(0u8), 1 => Just(1u8), 1 => any::<u8>()],
        0u8..2,
        initcode(),
        prop_oneof![18 => Just(None), 1 => Just(Some(0xc000u16)), 1 => Just(Some(0xc001u16))],
        any::<bool>(),
    )
        .prop_map(|(op, value, salt, init, size, call)| {
            let size = size.unwrap_or_else(|| u16::try_from(init.len()).unwrap_or(u16::MAX));
            CreateSite {
                op,
                value,
                salt,
                init,
                size,
                call,
            }
        })
}

/// Code that makes each create site's create, with its initcode copied from the end of the
/// code to memory 0, and stores what it pushed at slot `i`, the return data size after it at
/// `0x40 + i` and, if the site calls the new account, the call's success at `0x80 + i`. It
/// then stops, or reverts if `reverts`.
pub(crate) fn create_code(sites: &[CreateSite], reverts: bool) -> Vec<u8> {
    let mut body = Vec::new();
    // Where each site's offset into the code goes, patched once the body's length is known.
    let mut patches = Vec::new();
    for (i, site) in (0u8..).zip(sites) {
        let len = u16::try_from(site.init.len()).unwrap_or(u16::MAX);
        body.extend(push2(len));
        patches.push(body.len() + 1);
        body.extend(push2(0));
        body.extend([0x5f, 0x39]);
        if site.op == 0xf5 {
            body.extend([0x60, site.salt]);
        }
        body.extend(push2(site.size));
        body.extend([0x5f, 0x60, site.value, site.op]);
        // DUP1 PUSH1 i SSTORE RETURNDATASIZE PUSH1 0x40+i SSTORE
        body.extend([0x80, 0x60, i, 0x55, 0x3d, 0x60, 0x40 + i, 0x55]);
        if site.call {
            // PUSH0 x5 DUP6 PUSH3 CALL_GAS CALL PUSH1 0x80+i SSTORE
            body.extend([0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x85, 0x62]);
            body.extend_from_slice(&CALL_GAS.to_be_bytes()[1..]);
            body.extend([0xf1, 0x60, 0x80 + i, 0x55]);
        }
        // POP
        body.push(0x50);
    }
    body.extend(if reverts {
        &[0x5f, 0x5f, 0xfd][..]
    } else {
        &[0x00][..]
    });
    let mut at = body.len();
    for (patch, site) in patches.into_iter().zip(sites) {
        let offset = u16::try_from(at).unwrap_or(u16::MAX).to_be_bytes();
        if let Some(slot) = body.get_mut(patch..patch + 2) {
            slot.copy_from_slice(&offset);
        }
        at += site.init.len();
    }
    for site in sites {
        body.extend_from_slice(&site.init);
    }
    body
}

/// Raw bytes, mostly instructions the interpreter runs, so push data runs off the end,
/// jumps land in push data, and nothing is shaped by the generator.
pub(crate) fn raw_code() -> impl Strategy<Value = Vec<u8>> {
    const RUN: &[u8] = &[
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x10, 0x11, 0x12,
        0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x50, 0x51, 0x52,
        0x53, 0x56, 0x57, 0x58, 0x59, 0x5b, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x7f, 0x80, 0x81,
        0x8f, 0x90, 0x91, 0x9f, 0xf3, 0xfd, 0xfe, 0x30, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38,
        0x39, 0x3a, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0x49, 0x4a, 0x20, 0x54, 0x55, 0x5c,
        0x5d, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f, 0x31, 0x47,
    ];
    let byte = prop_oneof![
        4 => prop::sample::select(RUN),
        1 => any::<u8>(),
    ];
    prop::collection::vec(byte, 0..64)
}

// ---------- the transaction ----------

pub(crate) const TARGET: Address = address!("0x1000000000000000000000000000000000000001");
pub(crate) const CALLEE: Address = address!("0x2000000000000000000000000000000000000002");
/// Exists but is empty: no code, nonce zero and balance zero.
pub(crate) const EMPTY: Address = address!("0x4000000000000000000000000000000000000004");
/// Plenty for any generated program; Osaka caps a transaction's gas at 2^24.
pub(crate) const TX_GAS: u64 = 16_000_000;
pub(crate) const CALLER_BALANCE: U256 =
    U256::from_limbs([u64::MAX, u64::MAX, u64::MAX, u64::MAX >> 1]);

#[derive(Clone, Debug)]
pub(crate) struct Tx {
    pub(crate) caller: Address,
    pub(crate) value: U256,
    pub(crate) calldata: Vec<u8>,
    pub(crate) gas_price: u64,
    pub(crate) coinbase: Address,
    pub(crate) timestamp: U256,
    pub(crate) number: U256,
    pub(crate) prevrandao: B256,
    /// The block's gas limit.
    pub(crate) gas_limit: u64,
    pub(crate) chain_id: u64,
    pub(crate) basefee: u64,
    /// The transaction's gas limit: plenty, or little enough that gas runs out mid-program
    /// or the transaction is rejected.
    pub(crate) gas: u64,
}

pub(crate) fn tx() -> impl Strategy<Value = Tx> {
    let caller = any::<[u8; 20]>()
        .prop_map(Address::from)
        .prop_filter("none of the accounts sends", |caller| {
            ![TARGET, CALLEE, EMPTY].contains(caller)
        });
    (
        (
            caller,
            prop_oneof![Just(U256::ZERO), any::<u64>().prop_map(U256::from)],
            prop::collection::vec(any::<u8>(), 0..100),
            0u64..1000,
            any::<[u8; 20]>().prop_map(Address::from),
            word(),
        ),
        (
            word(),
            any::<[u8; 32]>().prop_map(B256::from),
            TX_GAS..=u64::MAX,
            any::<u64>(),
            0u64..1000,
            prop_oneof![
                2 => Just(TX_GAS),
                1 => 21_000u64..40_000,
                1 => 21_000u64..1_000_000,
            ],
        ),
    )
        .prop_map(
            |(
                (caller, value, calldata, tip, coinbase, timestamp),
                (number, prevrandao, gas_limit, chain_id, basefee, gas),
            )| Tx {
                caller,
                value,
                calldata,
                gas_price: basefee + tip,
                coinbase,
                timestamp,
                number,
                prevrandao,
                gas_limit,
                chain_id,
                basefee,
                gas,
            },
        )
}

/// What the caller holds while the call runs: the value and the fee are paid. The engine
/// starts from this, as it charges neither.
pub(crate) fn caller_balance(tx: &Tx) -> U256 {
    CALLER_BALANCE - tx.value - U256::from(tx.gas) * U256::from(tx.gas_price)
}
