//! The origin recorder (`ouroboros_concrete::Origins`) on small programs: each `JUMPI`'s
//! condition names where its words came from, one program per origin.

#![allow(
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::rc::Rc;

use Item::{Label, Op, Push, PushAddress, PushLabel};
use alloy_primitives::{Address, U256, address, keccak256};
use ouroboros_concrete::{
    Account, Block, Cmp, Code, Cond, Config, Interp, Node, Operation, Origins, Tag, To, Tx,
    TxLists, World,
};
use ouroboros_evm::Hardfork;

const A: Address = address!("0x1000000000000000000000000000000000000001");
const B: Address = address!("0x2000000000000000000000000000000000000002");
const EMPTY: Address = address!("0x4000000000000000000000000000000000000004");
const SENDER: Address = address!("0x3000000000000000000000000000000000000003");

const STOP: u8 = 0x00;
const ADD: u8 = 0x01;
const MUL: u8 = 0x02;
const SUB: u8 = 0x03;
const LT: u8 = 0x10;
const GT: u8 = 0x11;
const EQ: u8 = 0x14;
const ISZERO: u8 = 0x15;
const AND: u8 = 0x16;
const KECCAK256: u8 = 0x20;
const BALANCE: u8 = 0x31;
const CALLER: u8 = 0x33;
const CALLVALUE: u8 = 0x34;
const CALLDATALOAD: u8 = 0x35;
const CALLDATASIZE: u8 = 0x36;
const CALLDATACOPY: u8 = 0x37;
const SELFBALANCE: u8 = 0x47;
const POP: u8 = 0x50;
const MLOAD: u8 = 0x51;
const MSTORE: u8 = 0x52;
const SLOAD: u8 = 0x54;
const JUMPI: u8 = 0x57;
const GAS: u8 = 0x5a;
const JUMPDEST: u8 = 0x5b;
const PUSH0: u8 = 0x5f;
const DUP1: u8 = 0x80;
const CALL: u8 = 0xf1;
const RETURN: u8 = 0xf3;
const DELEGATECALL: u8 = 0xf4;
const STATICCALL: u8 = 0xfa;
const REVERT: u8 = 0xfd;

#[derive(Clone, Copy)]
enum Item {
    Op(u8),
    /// `PUSH1` of a byte.
    Push(u8),
    PushAddress(Address),
    /// `PUSH1` of a label's offset.
    PushLabel(u8),
    /// A `JUMPDEST` the label names.
    Label(u8),
}

fn assemble(items: &[Item]) -> Vec<u8> {
    let size = |item: &Item| match item {
        Op(_) | Label(_) => 1,
        Push(_) | PushLabel(_) => 2,
        PushAddress(_) => 21,
    };
    let mut at = [0u8; 8];
    let mut pc = 0usize;
    for item in items {
        if let Label(l) = item {
            at[usize::from(*l)] = u8::try_from(pc).unwrap();
        }
        pc += size(item);
    }
    items
        .iter()
        .flat_map(|item| match *item {
            Op(op) => vec![op],
            Push(byte) => vec![0x60, byte],
            PushAddress(address) => std::iter::once(0x73).chain(address).collect(),
            PushLabel(l) => vec![0x60, at[usize::from(l)]],
            Label(_) => vec![JUMPDEST],
        })
        .collect()
}

/// `cond` then a `JUMPI` on it to a `STOP`, falling through to another.
fn branch_on(cond: &[Item]) -> Vec<u8> {
    let mut items = cond.to_vec();
    items.extend([PushLabel(0), Op(JUMPI), Op(STOP), Label(0), Op(STOP)]);
    assemble(&items)
}

/// Runs `a` at [`A`] (and `b` at [`B`]) with `argument` as the word at calldata offset 4
/// and slot 5 of each account holding `slot5`, under the origin recorder.
fn run(a: &[u8], b: &[u8], argument: u64, slot5: u64) -> Origins {
    run_with(Origins::new(), a, b, argument, slot5)
}

/// [`run`], under `origins`.
fn run_with(origins: Origins, a: &[u8], b: &[u8], argument: u64, slot5: u64) -> Origins {
    let mut world = World::default();
    for (at, code) in [(A, a), (B, b)] {
        let mut account = Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka)));
        account.storage.insert(U256::from(5), U256::from(slot5));
        world.accounts.insert(at, account);
    }
    let mut interp = Interp::new(world, Block::default(), Config::default(), origins);
    let mut input = vec![0x11, 0x22, 0x33, 0x44];
    input.extend(U256::from(argument).to_be_bytes::<32>());
    interp.transact(&Tx {
        caller: SENDER,
        origin: SENDER,
        to: To::Call(A),
        value: U256::ZERO,
        input,
        gas_price: U256::ZERO,
        gas_limit: 1_000_000,
        lists: TxLists::default(),
    });
    interp.rec
}

/// The one condition `origins` recorded, with no gap in the shadow.
fn only(origins: &Origins) -> Cond {
    assert_eq!(origins.resyncs, 0, "the shadow lost the stack");
    let [cond] = origins.conds.as_slice() else {
        panic!("{} conditions", origins.conds.len());
    };
    *cond
}

fn compare(origins: &Origins, tag: Tag) -> (Cmp, Node, Node, (U256, U256)) {
    let Node::Compare { op, a, b, values } = origins.node(tag) else {
        panic!("{:?} is no comparison", origins.node(tag));
    };
    (op, origins.node(a), origins.node(b), values)
}

#[test]
fn an_argument_compared_with_a_constant_is_its_calldata_word() {
    let code = branch_on(&[Push(4), Op(CALLDATALOAD), Push(7), Op(EQ)]);
    for (argument, taken) in [(7, true), (8, false)] {
        let origins = run(&code, &[], argument, 0);
        let cond = only(&origins);
        assert_eq!(cond.code, keccak256(&code));
        assert_eq!(cond.pc, u32::try_from(code.len() - 4).unwrap());
        assert_eq!(cond.taken, taken);
        assert_eq!(
            compare(&origins, cond.cond),
            (
                Cmp::Eq,
                Node::Const,
                Node::Calldata(4),
                (U256::from(7), U256::from(argument))
            )
        );
    }
}

#[test]
fn a_fixed_slot_is_a_load_of_its_key() {
    let code = branch_on(&[Push(4), Op(CALLDATALOAD), Push(5), Op(SLOAD), Op(LT)]);
    let origins = run(&code, &[], 9, 3);
    let cond = only(&origins);
    assert!(cond.taken, "3 < 9");
    assert_eq!(
        compare(&origins, cond.cond),
        (
            Cmp::Lt,
            Node::Load {
                address: A,
                slot: Tag::CONST,
                key: U256::from(5)
            },
            Node::Calldata(4),
            (U256::from(3), U256::from(9))
        )
    );
    assert_eq!(
        origins.describe(cond.cond),
        format!("lt(load({A}, 0x5) = 0x3, calldata[4] = 0x9)")
    );
}

#[test]
fn a_mapping_entry_keyed_by_an_argument_is_a_load_of_the_hash_of_the_key_and_the_slot() {
    // `require(enabled[argument])`, `enabled` at slot 2, the argument masked as an address.
    let code = branch_on(&[
        Push(4),
        Op(CALLDATALOAD),
        PushAddress(Address::repeat_byte(0xff)),
        Op(AND),
        Op(PUSH0),
        Op(MSTORE),
        Push(2),
        Push(0x20),
        Op(MSTORE),
        Push(0x40),
        Op(PUSH0),
        Op(KECCAK256),
        Op(SLOAD),
        Op(ISZERO),
    ]);
    let origins = run(&code, &[], 0xabc, 0);
    let cond = only(&origins);
    assert!(cond.taken, "an unset entry");
    let Node::Not(load) = origins.node(cond.cond) else {
        panic!("{:?}", origins.node(cond.cond));
    };
    let Node::Load { address, slot, key } = origins.node(load) else {
        panic!("{:?}", origins.node(load));
    };
    assert_eq!(address, A);
    let mut preimage = U256::from(0xabc).to_be_bytes::<32>().to_vec();
    preimage.extend(U256::from(2).to_be_bytes::<32>());
    assert_eq!(key, U256::from_be_bytes(keccak256(&preimage).0));
    let Node::Hash { key, base, values } = origins.node(slot) else {
        panic!("{:?}", origins.node(slot));
    };
    assert_eq!(values, (U256::from(0xabc), U256::from(2)));
    assert_eq!(
        (origins.node(key), origins.node(base)),
        (Node::Calldata(4), Node::Const)
    );
    // A subtree keeps the hash's words.
    let (copy, root) = origins.subtree(cond.cond);
    let Node::Not(load) = copy.node(root) else {
        panic!("{:?}", copy.node(root));
    };
    let Node::Load { slot, .. } = copy.node(load) else {
        panic!("{:?}", copy.node(load));
    };
    let Node::Hash { values, .. } = copy.node(slot) else {
        panic!("{:?}", copy.node(slot));
    };
    assert_eq!(values, (U256::from(0xabc), U256::from(2)));
}

#[test]
fn the_caller_and_the_value_are_their_own_origins() {
    let code = branch_on(&[Push(5), Op(SLOAD), Op(CALLER), Op(EQ)]);
    let origins = run(&code, &[], 0, 0);
    let (op, caller, slot, _) = compare(&origins, only(&origins).cond);
    assert_eq!((op, caller), (Cmp::Eq, Node::Caller));
    assert!(matches!(slot, Node::Load { key, .. } if key == U256::from(5)));
    let code = branch_on(&[Op(CALLVALUE)]);
    let origins = run(&code, &[], 0, 0);
    assert_eq!(origins.node(only(&origins).cond), Node::CallValue);
}

#[test]
fn arithmetic_with_constants_keeps_the_origin() {
    let code = branch_on(&[Push(4), Op(CALLDATALOAD), Push(1), Op(ADD)]);
    let origins = run(&code, &[], 1, 0);
    let cond = only(&origins);
    let Node::Derived(of) = origins.node(cond.cond) else {
        panic!("{:?}", origins.node(cond.cond));
    };
    assert_eq!(origins.node(of), Node::Calldata(4));
    // Two words that aren't constants make one of unknown origin.
    let code = branch_on(&[Op(GAS), Op(SLOAD), Push(4), Op(CALLDATALOAD), Op(ADD)]);
    let origins = run(&code, &[], 1, 0);
    assert_eq!(origins.node(only(&origins).cond), Node::Unknown);
}

#[test]
fn calldata_copied_to_memory_keeps_its_offsets() {
    let code = branch_on(&[
        Push(0x40),
        Op(PUSH0),
        Push(0x80),
        Op(CALLDATACOPY),
        Push(0xa0),
        Op(MLOAD),
    ]);
    let origins = run(&code, &[], 1, 0);
    assert_eq!(origins.node(only(&origins).cond), Node::Calldata(0x20));
}

/// A static call to `to` with the word at memory 0 as its argument, its 32 bytes of return
/// data written over that word.
fn call(to: Address) -> [Item; 9] {
    [
        Push(0x20),
        Op(PUSH0),
        Push(0x20),
        Op(PUSH0),
        PushAddress(to),
        Op(GAS),
        Op(STATICCALL),
        Op(POP),
        Op(PUSH0),
    ]
}

#[test]
fn a_word_a_call_returned_names_the_callee_and_where_it_had_the_word() {
    // B returns its slot 5; A branches on `9 > returned`.
    let b = assemble(&[
        Push(5),
        Op(SLOAD),
        Op(PUSH0),
        Op(MSTORE),
        Push(0x20),
        Op(PUSH0),
        Op(RETURN),
    ]);
    let mut items = call(B).to_vec();
    items.extend([Op(MLOAD), Push(9), Op(GT)]);
    let a = branch_on(&items);
    let origins = run(&a, &b, 0, 4);
    let cond = only(&origins);
    assert!(cond.taken, "9 > 4");
    let (op, nine, returned, values) = compare(&origins, cond.cond);
    assert_eq!(
        (op, nine, values),
        (Cmp::Gt, Node::Const, (U256::from(9), U256::from(4)))
    );
    let Node::Returned {
        callee,
        offset,
        inner,
    } = returned
    else {
        panic!("{returned:?}");
    };
    assert_eq!((callee, offset), (B, 0));
    assert!(
        matches!(origins.node(inner), Node::Load { address, key, .. } if address == B && key == U256::from(5))
    );
}

#[test]
fn a_callees_calldata_is_what_the_caller_passed() {
    // A passes its argument on; B branches on it.
    let mut items = vec![Push(4), Op(CALLDATALOAD), Op(PUSH0), Op(MSTORE)];
    items.extend(call(B));
    items.extend([Op(POP), Op(STOP)]);
    let a = assemble(&items);
    let b = branch_on(&[Op(PUSH0), Op(CALLDATALOAD)]);
    let origins = run(&a, &b, 6, 0);
    let cond = only(&origins);
    assert_eq!(cond.code, keccak256(&b));
    assert_eq!(origins.node(cond.cond), Node::Calldata(4));
}

/// A callee's value is the word its caller sent, the transaction's own under a delegated call,
/// and a constant where the caller sent one: a check that it is zero then turns on nothing.
#[test]
fn a_callees_value_is_what_the_caller_sent() {
    let b = branch_on(&[Op(CALLVALUE)]);
    let sent = |kind: u8, value: &[Item]| {
        let mut items = vec![Op(PUSH0), Op(PUSH0), Op(PUSH0), Op(PUSH0)];
        items.extend(value);
        items.extend([PushAddress(B), Op(GAS), Op(kind), Op(POP), Op(STOP)]);
        let origins = run(&assemble(&items), &b, 0, 0);
        let cond = only(&origins);
        assert_eq!(cond.code, keccak256(&b));
        origins.node(cond.cond)
    };
    let argument = [Push(4), Op(CALLDATALOAD)];
    assert_eq!(sent(CALL, &argument), Node::Calldata(4));
    assert_eq!(sent(CALL, &[Op(CALLVALUE)]), Node::CallValue);
    assert_eq!(sent(CALL, &[Op(PUSH0)]), Node::Const);
    assert_eq!(sent(DELEGATECALL, &[]), Node::CallValue);
    assert_eq!(sent(STATICCALL, &[]), Node::Const);
}

#[test]
fn memory_a_call_without_code_could_have_written_is_unknown() {
    let mut items = vec![Push(4), Op(CALLDATALOAD), Op(PUSH0), Op(MSTORE)];
    items.extend(call(EMPTY));
    items.extend([Op(MLOAD), Op(DUP1), Op(POP)]);
    let code = branch_on(&items);
    let origins = run(&code, &[], 1, 0);
    assert_eq!(origins.node(only(&origins).cond), Node::Unknown);
}

#[test]
fn a_calldata_word_read_twice_is_one_origin_in_a_subtree_too() {
    let code = branch_on(&[Push(4), Op(CALLDATALOAD), Push(4), Op(CALLDATALOAD), Op(EQ)]);
    let origins = run(&code, &[], 3, 0);
    let cond = only(&origins).cond;
    let Node::Compare { a, b, .. } = origins.node(cond) else {
        panic!("no comparison");
    };
    assert_eq!(a, b);
    // A subtree keeps the shared word shared, and the rest as it was.
    let (copy, root) = origins.subtree(cond);
    let Node::Compare { a, b, values, .. } = copy.node(root) else {
        panic!("no comparison");
    };
    assert_eq!(
        (a, copy.node(a), values),
        (b, Node::Calldata(4), (U256::from(3), U256::from(3)))
    );
    assert_eq!(copy.describe(root), origins.describe(cond));
    // Two words keep their sides.
    let code = branch_on(&[
        Push(36),
        Op(CALLDATALOAD),
        Push(4),
        Op(CALLDATALOAD),
        Op(LT),
    ]);
    let origins = run(&code, &[], 3, 0);
    let (copy, root) = origins.subtree(only(&origins).cond);
    let Node::Compare { a, b, .. } = copy.node(root) else {
        panic!("no comparison");
    };
    assert_eq!(
        (copy.node(a), copy.node(b)),
        (Node::Calldata(4), Node::Calldata(36))
    );
}

/// A proxy copies its whole calldata, selector first, and passes it on: its implementation's
/// argument is still the call's.
#[test]
fn an_argument_behind_a_proxy_is_the_calls_own() {
    let proxy = assemble(&[
        Op(CALLDATASIZE),
        Op(PUSH0),
        Op(PUSH0),
        Op(CALLDATACOPY),
        Op(PUSH0),
        Op(PUSH0),
        Op(CALLDATASIZE),
        Op(PUSH0),
        PushAddress(B),
        Op(GAS),
        Op(DELEGATECALL),
        Op(STOP),
    ]);
    let implementation = branch_on(&[Push(4), Op(CALLDATALOAD)]);
    let origins = run(&proxy, &implementation, 6, 0);
    assert_eq!(origins.node(only(&origins).cond), Node::Calldata(4));
}

/// Told to, the recorder keeps what a product of an argument and a storage read was of, each
/// comparison once, though solc negates it, and each check of a word against zero.
#[test]
fn formulas_keep_each_operation_and_comparison() {
    // iszero(argument * slot5 > 9)
    let product = [Push(5), Op(SLOAD), Push(4), Op(CALLDATALOAD), Op(MUL)];
    let mut items = vec![Push(9)];
    items.extend(product);
    items.extend([Op(GT), Op(ISZERO)]);
    let code = branch_on(&items);
    let origins = run_with(Origins::with_formulas(), &code, &[], 6, 7);
    let [seen] = origins.seen() else {
        panic!("{:?}", origins.seen());
    };
    assert_eq!((seen.address, seen.code), (A, keccak256(&code)));
    assert_eq!(
        (seen.op, seen.values),
        (GT, (U256::from(42), U256::from(9)))
    );
    assert_eq!(origins.node(only(&origins).cond), Node::Not(seen.result));
    let Some(&Operation {
        op,
        operands: (argument, stored),
        values,
    }) = origins.operation(seen.operands.0)
    else {
        panic!("no operation");
    };
    assert_eq!((op, values), (MUL, (U256::from(6), U256::from(7))));
    assert_eq!(origins.node(argument), Node::Calldata(4));
    assert!(matches!(
        origins.node(stored),
        Node::Load { address: A, .. }
    ));
    assert_eq!(origins.operation(argument), None);
    // Without them, the product is unknown and nothing is kept.
    let plain = run(&code, &[], 6, 7);
    assert_eq!(plain.seen(), []);
    let Node::Not(inner) = plain.node(only(&plain).cond) else {
        panic!("no negation");
    };
    assert_eq!(compare(&plain, inner).1, Node::Unknown);
    // A word checked against zero, and a difference, which is both.
    let code = branch_on(&[Push(4), Op(CALLDATALOAD), Op(ISZERO)]);
    let origins = run_with(Origins::with_formulas(), &code, &[], 6, 0);
    let [seen] = origins.seen() else {
        panic!("{:?}", origins.seen());
    };
    assert_eq!((seen.op, seen.operands.1), (ISZERO, Tag::CONST));
    let code = branch_on(&[Push(2), Push(4), Op(CALLDATALOAD), Op(SUB)]);
    let origins = run_with(Origins::with_formulas(), &code, &[], 6, 0);
    let result = only(&origins).cond;
    assert_eq!(origins.seen().first().map(|seen| seen.result), Some(result));
    assert_eq!(origins.operation(result).map(|made| made.op), Some(SUB));
}

/// A mask that leaves a word as it was keeps its origin; one that cut it makes another word,
/// when formulas are kept.
#[test]
fn a_mask_that_cuts_a_word_is_an_operation() {
    let code = branch_on(&[Push(0x0f), Push(4), Op(CALLDATALOAD), Op(AND)]);
    let whole = run_with(Origins::with_formulas(), &code, &[], 7, 0);
    assert_eq!(whole.node(only(&whole).cond), Node::Calldata(4));
    let cut = run_with(Origins::with_formulas(), &code, &[], 0x17, 0);
    let cond = only(&cut).cond;
    assert_eq!(cut.operation(cond).map(|made| made.op), Some(AND));
    let plain = run(&code, &[], 0x17, 0);
    assert_eq!(plain.node(only(&plain).cond), Node::Calldata(4));
}

/// A balance is kept as a read of its account's, whichever opcode read it.
#[test]
fn a_balance_is_an_operation_on_its_account() {
    let word = |address: Address| U256::from_be_slice(address.as_slice());
    for (read, account, node) in [
        (vec![Op(CALLER), Op(BALANCE)], SENDER, Node::Caller),
        (vec![Op(SELFBALANCE)], A, Node::Const),
    ] {
        let code = branch_on(&read);
        let origins = run_with(Origins::with_formulas(), &code, &[], 0, 0);
        let made = *origins.operation(only(&origins).cond).unwrap();
        assert_eq!((made.op, made.values.0), (BALANCE, word(account)));
        assert_eq!(origins.node(made.operands.0), node);
    }
}

/// A counted run counts the branches a tagged one records, those of the frames it calls and of
/// one that reverts among them, and tags nothing.
#[test]
fn a_counted_run_counts_what_a_tagged_one_records() {
    // B branches on its slot 5, and then reverts; A calls it and branches twice.
    let b = assemble(&[
        Push(5),
        Op(SLOAD),
        PushLabel(0),
        Op(JUMPI),
        Label(0),
        Op(PUSH0),
        Op(PUSH0),
        Op(REVERT),
    ]);
    let mut items = call(B).to_vec();
    items.extend([PushLabel(1), Op(JUMPI), Label(1), Push(4), Op(CALLDATALOAD)]);
    let a = branch_on(&items);
    let tagged = run(&a, &b, 7, 1);
    assert_eq!((tagged.branches(), tagged.conds.len()), (3, 3));
    let counted = run_with(Origins::counting(), &a, &b, 7, 1);
    assert_eq!(counted.branches(), 3);
    assert_eq!(counted.conds, []);
    assert_eq!(counted.entered.len(), 0);
}
