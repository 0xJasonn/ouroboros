//! Outcomes the differential tests don't reach: limits, what isn't run yet, rollback,
//! forks, what is recorded where `Code` fuses a push into the jump after it, and the value
//! a write replaced, which the differential tests' oracle can't see.

#![allow(
    clippy::panic,
    clippy::indexing_slicing,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

use alloy_primitives::{Address, U256, address, hex, keccak256};
use ouroboros_concrete::{
    Account, Block, Code, Config, Divergence, Event, Halt, Interp, JumpRecord, Outcome, PathValue,
    Record, Semantics, Tx, TxLists, Unsupported, World, Write,
};
use ouroboros_evm::Hardfork;
use ouroboros_evm::forge_env::CHEATCODES;

const TARGET: Address = address!("0x1000000000000000000000000000000000000001");
const OTHER: Address = address!("0x2000000000000000000000000000000000000002");
const SENDER: Address = address!("0x3000000000000000000000000000000000000003");

fn code(bytes: &[u8]) -> Rc<Code> {
    Rc::new(Code::new(bytes, Hardfork::Osaka))
}

fn interp_with(accounts: &[(Address, &[u8])], config: Config) -> Interp<'static, Record> {
    let mut world = World::default();
    for &(address, bytes) in accounts {
        world
            .accounts
            .insert(address, Account::with_code(code(bytes)));
    }
    Interp::new(world, Block::default(), config, Record::default())
}

fn interp(bytes: &[u8]) -> Interp<'static, Record> {
    interp_with(&[(TARGET, bytes)], Config::default())
}

fn call(to: Address) -> Tx {
    Tx {
        caller: SENDER,
        origin: SENDER,
        to: ouroboros_concrete::To::Call(to),
        value: U256::ZERO,
        input: Vec::new(),
        gas_price: U256::ZERO,
        gas_limit: 16_777_216,
        lists: TxLists::default(),
    }
}

fn run(bytes: &[u8]) -> Outcome {
    interp(bytes).transact(&call(TARGET))
}

fn returned(outcome: &Outcome) -> U256 {
    let Outcome::Halted(Halt::Return(data)) = outcome else {
        panic!("{outcome:?}");
    };
    U256::from_be_slice(data)
}

/// `PUSH1 1 PUSH0 SSTORE`, then `tail`.
fn store_then(tail: &[u8]) -> Vec<u8> {
    let mut bytes = vec![0x60, 0x01, 0x5f, 0x55];
    bytes.extend_from_slice(tail);
    bytes
}

fn slot0(interp: &Interp<'_, Record>) -> Option<U256> {
    interp.world.accounts[&TARGET]
        .storage
        .get(&U256::ZERO)
        .copied()
}

#[test]
fn a_call_from_depth_1023_runs_and_one_from_1024_fails() {
    // Counts frames in transient slot 0, then calls itself; every frame returns the count.
    // PUSH0 TLOAD PUSH1 1 ADD PUSH0 TSTORE
    // PUSH0 PUSH0 PUSH0 PUSH0 PUSH0 ADDRESS GAS CALL POP
    // PUSH0 TLOAD PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let bytes = [
        0x5f, 0x5c, 0x60, 0x01, 0x01, 0x5f, 0x5d, 0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x30, 0x5a, 0xf1,
        0x50, 0x5f, 0x5c, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    ];
    // Each call keeps back 1/64 of its gas (EIP-150), so reaching depth 1024 takes about
    // e^16 times what the deepest frame needs: more than Osaka's cap allows, so Prague.
    let config = Config {
        hardfork: Hardfork::Prague,
        ..Config::default()
    };
    let mut interp = interp_with(&[(TARGET, &bytes)], config);
    let tx = Tx {
        gas_limit: 1_000_000_000_000,
        ..call(TARGET)
    };
    // Depths 0 to 1024, as evm2 counts them (`depth > CALL_DEPTH_LIMIT` fails).
    assert_eq!(returned(&interp.transact(&tx)), U256::from(1025u16));
    // Under the cap the 63/64 rule ends it far sooner.
    assert!(returned(&run(&bytes)) < U256::from(1025u16));
}

#[test]
fn an_endless_loop_ends_at_the_jump_limit_with_the_world_unchanged() {
    // PUSH1 1 PUSH0 SSTORE JUMPDEST PUSH1 4 JUMP
    let bytes = store_then(&[0x5b, 0x60, 0x04, 0x56]);
    let config = Config {
        jump_limit: 1000,
        ..Config::default()
    };
    let mut interp = interp_with(&[(TARGET, &bytes)], config);
    assert_eq!(interp.transact(&call(TARGET)), Outcome::JumpLimit);
    assert_eq!(slot0(&interp), None);
    assert_eq!(interp.rec.storage, [(TARGET, U256::ZERO, true)]);
}

#[test]
fn a_jump_limit_counts_every_jump_up_to_it() {
    // A counter from 3 down: PUSH1 3, JUMPDEST(2) PUSH1 1 SWAP1 SUB DUP1 PUSH1 2 JUMPI, STOP
    let bytes = [
        0x60, 0x03, 0x5b, 0x60, 0x01, 0x90, 0x03, 0x80, 0x60, 0x02, 0x57, 0x00,
    ];
    let limited = |jumps| Config {
        jump_limit: jumps,
        ..Config::default()
    };
    // Two jumps back, the third JUMPI falls through.
    let mut two = interp_with(&[(TARGET, &bytes)], limited(2));
    assert_eq!(two.transact(&call(TARGET)), Outcome::Halted(Halt::Stop));
    let mut one = interp_with(&[(TARGET, &bytes)], limited(1));
    assert_eq!(one.transact(&call(TARGET)), Outcome::JumpLimit);
}

#[test]
fn a_jump_limit_counts_the_jumps_an_internal_call_folds() {
    // PUSH1 ret CALLDATASIZE PUSH1 f JUMP | ret: JUMPDEST PUSH1 0 SSTORE STOP |
    // f: JUMPDEST PUSH1 1 ADD SWAP1 JUMP: two jumps, both folded into one trace.
    let bytes = [
        0x60, 0x06, 0x36, 0x60, 0x0b, 0x56, 0x5b, 0x60, 0x00, 0x55, 0x00, 0x5b, 0x60, 0x01, 0x01,
        0x90, 0x56,
    ];
    let limited = |jumps| Config {
        jump_limit: jumps,
        ..Config::default()
    };
    let mut two = interp_with(&[(TARGET, &bytes)], limited(2));
    assert_eq!(two.transact(&call(TARGET)), Outcome::Halted(Halt::Stop));
    assert_eq!(
        two.world.accounts[&TARGET].storage.get(&U256::ZERO),
        Some(&U256::from(1u8))
    );
    let mut one = interp_with(&[(TARGET, &bytes)], limited(1));
    assert_eq!(one.transact(&call(TARGET)), Outcome::JumpLimit);
    assert!(one.world.accounts[&TARGET].storage.is_empty());
}

#[test]
fn a_jump_limit_counts_a_jump_past_initcodes_first_analysis() {
    // PUSH1 3 PUSH1 4 ADD JUMP | INVALID | 7: JUMPDEST STOP: initcode analysed first up to
    // the JUMP, whose target is past it.
    let init = vec![0x60, 3, 0x60, 4, 0x01, 0x56, 0xfe, 0x5b, 0x00];
    let limited = |jumps| Config {
        jump_limit: jumps,
        ..Config::default()
    };
    let create = Tx {
        to: ouroboros_concrete::To::Create,
        input: init,
        ..call(TARGET)
    };
    let mut one = interp_with(&[], limited(1));
    // A create that stops deploys empty code.
    assert_eq!(
        one.transact(&create),
        Outcome::Halted(Halt::Return(Vec::new()))
    );
    let mut none = interp_with(&[], limited(0));
    assert_eq!(none.transact(&create), Outcome::JumpLimit);
}

#[test]
fn a_taken_branch_counts_the_jumps_its_trace_folded_before_it() {
    // PUSH1 ret PUSH1 f JUMP | ret: JUMPDEST CALLDATASIZE ISZERO PUSH1 T JUMPI STOP |
    // T: JUMPDEST PUSH1 1 PUSH1 0 SSTORE STOP | f: JUMPDEST JUMP: the call and the return
    // are folded, so the taken JUMPI stands for three jumps.
    let bytes = [
        0x60, 0x05, 0x60, 0x13, 0x56, 0x5b, 0x36, 0x15, 0x60, 0x0c, 0x57, 0x00, 0x5b, 0x60, 0x01,
        0x60, 0x00, 0x55, 0x00, 0x5b, 0x56,
    ];
    let limited = |jumps| Config {
        jump_limit: jumps,
        ..Config::default()
    };
    let mut three = interp_with(&[(TARGET, &bytes)], limited(3));
    assert_eq!(three.transact(&call(TARGET)), Outcome::Halted(Halt::Stop));
    assert_eq!(
        three.world.accounts[&TARGET].storage.get(&U256::ZERO),
        Some(&U256::from(1u8))
    );
    let mut two = interp_with(&[(TARGET, &bytes)], limited(2));
    assert_eq!(two.transact(&call(TARGET)), Outcome::JumpLimit);
    assert!(two.world.accounts[&TARGET].storage.is_empty());
}

#[test]
fn a_trace_its_entry_height_rejects_counts_its_folded_jumps_once() {
    // PUSH1 3 JUMP | JUMPDEST POP STOP: the trace folds the jump and then underflows, so it
    // isn't entered at height 0. The careful loop runs the jump: one jump, then the POP.
    let bytes = [0x60, 0x03, 0x56, 0x5b, 0x50, 0x00];
    let config = Config {
        jump_limit: 1,
        ..Config::default()
    };
    let mut interp = interp_with(&[(TARGET, &bytes)], config);
    assert_eq!(
        interp.transact(&call(TARGET)),
        Outcome::Halted(Halt::StackUnderflow)
    );
}

#[test]
fn a_trace_stopped_at_a_fall_through_checks_the_heights_of_the_section_it_enters() {
    // As below, but the section the JUMPI falls through to underflows (PUSH1 1 DUP5 at
    // height 2), and it isn't in the trace, so its heights weren't checked where the trace
    // was entered. The careful loop takes over there, after the jump the trace folded.
    let mut bytes = vec![0x60, 0x05, 0x60, 0x07, 0x60, 0x09, 0x56, 0x5b, 0x00, 0x5b];
    for _ in 0..65 {
        bytes.extend([0x60, 0x00, 0x50]);
    }
    bytes.extend([0x36, 0x60, 0x07, 0x57]);
    bytes.extend([0x60, 0x01, 0x84, 0x60, 0x00, 0x55, 0x00]);
    let mut interp = interp_with(&[(TARGET, &bytes)], Config::default());
    assert_eq!(
        interp.transact(&call(TARGET)),
        Outcome::Halted(Halt::StackUnderflow)
    );
    let config = Config {
        jump_limit: 0,
        ..Config::default()
    };
    let mut none = interp_with(&[(TARGET, &bytes)], config);
    assert_eq!(none.transact(&call(TARGET)), Outcome::JumpLimit);
}

#[test]
fn a_trace_stopped_at_a_fall_through_enters_that_section_at_its_start() {
    // PUSH1 5 PUSH1 7 PUSH1 A JUMP | JUMPDEST STOP | A: JUMPDEST (PUSH1 0 POP) x65
    // CALLDATASIZE PUSH1 7 JUMPI | PUSH1 1 PUSH1 2 PUSH1 3 DUP5 ADD ADD ADD ADD PUSH1 0
    // SSTORE STOP. The trace from the start runs past its limit, so it stops where the
    // JUMPI falls through, at a section that starts with pushes: entered at height 2, its
    // start admits it, though the first instruction it emits (the ADD) would need 5.
    let mut bytes = vec![0x60, 0x05, 0x60, 0x07, 0x60, 0x09, 0x56, 0x5b, 0x00, 0x5b];
    for _ in 0..65 {
        bytes.extend([0x60, 0x00, 0x50]);
    }
    bytes.extend([0x36, 0x60, 0x07, 0x57]);
    bytes.extend([
        0x60, 0x01, 0x60, 0x02, 0x60, 0x03, 0x84, 0x01, 0x01, 0x01, 0x01, 0x60, 0x00, 0x55, 0x00,
    ]);
    let mut interp = interp_with(&[(TARGET, &bytes)], Config::default());
    assert_eq!(interp.transact(&call(TARGET)), Outcome::Halted(Halt::Stop));
    assert_eq!(
        interp.world.accounts[&TARGET].storage.get(&U256::ZERO),
        Some(&U256::from(18u8))
    );
}

#[test]
fn memory_past_the_limit_halts() {
    let config = Config {
        memory_limit: 64,
        ..Config::default()
    };
    // PUSH1 33 MLOAD: bytes 33..65.
    let mut over = interp_with(&[(TARGET, &[0x60, 0x21, 0x51])], config);
    assert_eq!(
        over.transact(&call(TARGET)),
        Outcome::Halted(Halt::MemoryLimit)
    );
    // PUSH1 32 MLOAD: bytes 32..64, exactly the limit.
    let mut at = interp_with(&[(TARGET, &[0x60, 0x20, 0x51])], config);
    assert_eq!(at.transact(&call(TARGET)), Outcome::Halted(Halt::Stop));
    // An offset past usize, with a zero size, touches nothing.
    // PUSH0 PUSH32 MAX RETURN
    let mut bytes = vec![0x5f, 0x7f];
    bytes.extend([0xff; 32]);
    bytes.push(0xf3);
    let mut empty = interp_with(&[(TARGET, &bytes)], config);
    assert_eq!(
        empty.transact(&call(TARGET)),
        Outcome::Halted(Halt::Return(Vec::new()))
    );
}

#[test]
fn a_transaction_after_one_that_stopped_inside_a_call_starts_from_no_frames() {
    // TARGET calls OTHER, which stops at a call to the cheat address with both frames
    // running: PUSH0 x5, PUSH20 OTHER, GAS CALL
    let mut caller = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x73];
    caller.extend_from_slice(OTHER.as_slice());
    caller.extend([0x5a, 0xf1]);
    // PUSH0 x4, PUSH20 cheats, GAS STATICCALL
    let mut stops = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x73];
    stops.extend_from_slice(CHEATCODES.as_slice());
    stops.extend([0x5a, 0xfa]);
    // PUSH1 7 PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let returns: &[u8] = &[0x60, 0x07, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];
    let mut interp = interp_with(
        &[(TARGET, &caller), (OTHER, &stops), (SENDER, returns)],
        Config::default(),
    );
    assert_eq!(
        interp.transact(&call(TARGET)),
        Outcome::Unsupported {
            what: Unsupported::Cheatcode([0; 4]),
            address: OTHER,
            pc: 26,
        }
    );
    assert_eq!(returned(&interp.transact(&call(SENDER))), U256::from(7));
}

#[test]
fn calls_to_cheatcodes_are_reported_at_the_call() {
    let cheats = address!("0x7109709ECfa91a80626fF3989D68f67F5b1DD12D");
    // PUSH1 1 PUSH0 SSTORE, PUSH0 x4, PUSH20 cheats, GAS STATICCALL
    let mut tail = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x73];
    tail.extend_from_slice(cheats.as_slice());
    tail.extend([0x5a, 0xfa]);
    let mut interp = interp(&store_then(&tail));
    assert_eq!(
        interp.transact(&call(TARGET)),
        Outcome::Unsupported {
            what: Unsupported::Cheatcode([0; 4]),
            address: TARGET,
            pc: 30,
        }
    );
    assert_eq!(slot0(&interp), None);
    // And as the transaction's own target.
    assert_eq!(
        interp.transact(&call(cheats)),
        Outcome::Unsupported {
            what: Unsupported::Cheatcode([0; 4]),
            address: cheats,
            pc: 0,
        }
    );
}

#[test]
fn a_reverting_callee_loses_its_writes_and_logs_and_the_caller_keeps_its_own() {
    // Callee: PUSH1 1 PUSH0 SSTORE, PUSH0 PUSH0 LOG0, PUSH0 PUSH0 REVERT
    let callee = store_then(&[0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0xfd]);
    // Caller: PUSH1 1 PUSH0 SSTORE, PUSH0 PUSH0 LOG0, then
    // PUSH0 x4 PUSH20 OTHER GAS CALL (no value: CALL pops value too, so 5 PUSH0s)
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let mut tail = vec![0x5f, 0x5f, 0xa0, 0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x73];
    tail.extend_from_slice(OTHER.as_slice());
    tail.extend([0x5a, 0xf1, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let caller = store_then(&tail);
    let mut interp = interp_with(&[(TARGET, &caller), (OTHER, &callee)], Config::default());
    let outcome = interp.transact(&call(TARGET));
    assert_eq!(returned(&outcome), U256::ZERO, "the call failed");
    assert_eq!(slot0(&interp), Some(U256::from(1u8)));
    assert_eq!(interp.world.accounts[&OTHER].storage.len(), 0);
    assert_eq!(interp.logs.len(), 1);
    assert_eq!(interp.logs[0].address, TARGET);
}

#[test]
fn returndatacopy_checks_its_size_before_the_data_bounds() {
    // ADDRESS ADDRESS ADDRESS RETURNDATACOPY: a size past usize, with no return data.
    assert_eq!(
        run(&[0x30, 0x30, 0x30, 0x3e]),
        Outcome::Halted(Halt::OutOfGas)
    );
    // PUSH1 1 PUSH0 PUSH0 RETURNDATACOPY: one byte past the end of no data.
    assert_eq!(
        run(&[0x60, 0x01, 0x5f, 0x5f, 0x3e]),
        Outcome::Halted(Halt::ReturnDataOutOfBounds)
    );
}

#[test]
fn a_failed_transaction_leaves_the_world_and_logs_empty() {
    // PUSH1 1 PUSH0 SSTORE, PUSH0 PUSH0 LOG0, INVALID
    let mut interp = interp(&store_then(&[0x5f, 0x5f, 0xa0, 0xfe]));
    assert_eq!(
        interp.transact(&call(TARGET)),
        Outcome::Halted(Halt::InvalidOpcode(0xfe))
    );
    assert_eq!(slot0(&interp), None);
    assert_eq!(interp.logs, []);
}

#[test]
fn a_call_with_more_value_than_the_caller_holds_fails_without_running() {
    // PUSH0 x4, PUSH1 1 (value), PUSH20 OTHER, GAS, CALL, PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let mut caller = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x01, 0x73];
    caller.extend_from_slice(OTHER.as_slice());
    caller.extend([0x5a, 0xf1, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    // The callee would store if it ran.
    let callee = store_then(&[]);
    let mut interp = interp_with(&[(TARGET, &caller), (OTHER, &callee)], Config::default());
    interp.world.accounts.insert(
        SENDER,
        Account {
            balance: U256::from(1u8),
            ..Account::with_code(code(&[]))
        },
    );
    assert_eq!(returned(&interp.transact(&call(TARGET))), U256::ZERO);
    assert_eq!(interp.world.accounts[&OTHER].storage.len(), 0);
    // With the value sent along, the call can pay.
    let mut paid = call(TARGET);
    paid.value = U256::from(1u8);
    assert_eq!(returned(&interp.transact(&paid)), U256::from(1u8));
    assert_eq!(interp.world.accounts[&OTHER].balance, U256::from(1u8));
    assert_eq!(interp.world.accounts[&TARGET].balance, U256::ZERO);
}

#[test]
fn a_write_under_staticcall_fails_the_callee() {
    // Callee: PUSH1 1 PUSH0 SSTORE STOP
    let callee = store_then(&[0x00]);
    // PUSH0 x4, PUSH20 OTHER, GAS, STATICCALL, PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let mut caller = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x73];
    caller.extend_from_slice(OTHER.as_slice());
    caller.extend([0x5a, 0xfa, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let mut interp = interp_with(&[(TARGET, &caller), (OTHER, &callee)], Config::default());
    assert_eq!(returned(&interp.transact(&call(TARGET))), U256::ZERO);
    assert_eq!(interp.rec.storage, [], "a refused write isn't recorded");
}

#[test]
fn a_call_with_value_under_staticcall_fails_the_callee() {
    // Callee: PUSH0 x4, PUSH1 1 (value), ADDRESS, GAS, CALL, STOP. Without the static
    // check the inner call would only fail for want of balance, and the callee succeed.
    let callee = [0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x01, 0x30, 0x5a, 0xf1, 0x00];
    // PUSH0 x4, PUSH20 OTHER, GAS, STATICCALL, PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let mut caller = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x73];
    caller.extend_from_slice(OTHER.as_slice());
    caller.extend([0x5a, 0xfa, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let mut interp = interp_with(&[(TARGET, &caller), (OTHER, &callee)], Config::default());
    assert_eq!(returned(&interp.transact(&call(TARGET))), U256::ZERO);
}

#[test]
fn an_opcode_newer_than_the_fork_is_invalid() {
    // PUSH0 CLZ, from Osaka.
    let bytes = [0x5f, 0x1e];
    let mut world = World::default();
    world.accounts.insert(
        TARGET,
        Account::with_code(Rc::new(Code::new(&bytes, Hardfork::Prague))),
    );
    let config = Config {
        hardfork: Hardfork::Prague,
        ..Config::default()
    };
    let mut prague = Interp::new(world, Block::default(), config, ());
    assert_eq!(
        prague.transact(&call(TARGET)),
        Outcome::Halted(Halt::InvalidOpcode(0x1e))
    );
    assert_eq!(run(&bytes), Outcome::Halted(Halt::Stop));
}

#[test]
fn fused_jumps_record_the_jumpi_and_check_their_targets() {
    // PUSH1 1 PUSH1 7 JUMPI INVALID INVALID JUMPDEST(7) PUSH0 PUSH1 0 JUMPI PC ...
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN. The second JUMPI isn't taken; PC then reads its
    // own byte offset, 12.
    let bytes = [
        0x60, 0x01, 0x60, 0x07, 0x57, 0xfe, 0xfe, 0x5b, 0x5f, 0x60, 0x00, 0x57, 0x58, 0x5f, 0x52,
        0x60, 0x20, 0x5f, 0xf3,
    ];
    let mut interp = interp(&bytes);
    assert_eq!(returned(&interp.transact(&call(TARGET))), U256::from(12u8));
    assert_eq!(
        interp.rec.trace,
        [
            Event::Enter(TARGET),
            Event::Branch { pc: 4, taken: true },
            Event::Branch {
                pc: 11,
                taken: false
            },
            Event::Exit { success: true },
        ]
    );
    // A fused jump to a byte that isn't a JUMPDEST, and one into push data.
    for target in [5u8, 1] {
        assert_eq!(
            run(&[0x60, target, 0x56, 0x5b]),
            Outcome::Halted(Halt::InvalidJump)
        );
    }
    // A fused JUMPI to a bad target that isn't taken runs on.
    assert_eq!(run(&[0x5f, 0x60, 0x09, 0x57]), Outcome::Halted(Halt::Stop));
    // A fused JUMPI with nothing for its condition underflows.
    assert_eq!(
        run(&[0x60, 0x03, 0x57, 0x5b]),
        Outcome::Halted(Halt::StackUnderflow)
    );
}

#[test]
fn pushes_on_a_full_stack_overflow_including_fused_ones() {
    // 1024 PUSH0s, then one more push.
    for tail in [&[0x5f][..], &[0x60, 0x00, 0x56]] {
        let mut bytes = vec![0x5f; 1024];
        bytes.extend_from_slice(tail);
        assert_eq!(
            run(&bytes),
            Outcome::Halted(Halt::StackOverflow),
            "{tail:?}"
        );
    }
}

#[test]
fn a_snapshot_is_a_clone_and_restores_the_state() {
    // Increments slot 0: PUSH0 SLOAD PUSH1 1 ADD PUSH0 SSTORE
    let bytes = [0x5f, 0x54, 0x60, 0x01, 0x01, 0x5f, 0x55];
    let mut interp = interp(&bytes);
    interp.transact(&call(TARGET));
    let snapshot = interp.world.clone();
    interp.transact(&call(TARGET));
    assert_eq!(slot0(&interp), Some(U256::from(2u8)));
    interp.world = snapshot;
    assert_eq!(slot0(&interp), Some(U256::from(1u8)));
}

#[test]
fn transient_storage_is_emptied_between_transactions() {
    // PUSH0 TLOAD PUSH1 1 ADD DUP1 PUSH0 TSTORE PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let bytes = [
        0x5f, 0x5c, 0x60, 0x01, 0x01, 0x80, 0x5f, 0x5d, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    ];
    let mut interp = interp(&bytes);
    for _ in 0..2 {
        assert_eq!(returned(&interp.transact(&call(TARGET))), U256::from(1u8));
    }
}

#[test]
fn a_call_to_an_account_without_code_succeeds_with_nothing_returned() {
    for to in [TARGET, OTHER] {
        let outcome = interp(&[]).transact(&call(to));
        assert_eq!(outcome, Outcome::Halted(Halt::Stop));
    }
}

#[test]
fn a_block_that_underflows_late_halts_at_the_first_failing_instruction() {
    let config = Config {
        memory_limit: 64,
        ..Config::default()
    };
    // PUSH1 64 MLOAD POP POP: the load passes the memory limit before the second POP
    // underflows, and the halt is the load's.
    let mut over = interp_with(&[(TARGET, &[0x60, 0x40, 0x51, 0x50, 0x50])], config);
    assert_eq!(
        over.transact(&call(TARGET)),
        Outcome::Halted(Halt::MemoryLimit)
    );
    // PUSH1 0 MLOAD POP POP: the load fits, and the second POP underflows.
    let mut under = interp_with(&[(TARGET, &[0x60, 0x00, 0x51, 0x50, 0x50])], config);
    assert_eq!(
        under.transact(&call(TARGET)),
        Outcome::Halted(Halt::StackUnderflow)
    );
    // The same block behind a branch's fall-through and behind a JUMPDEST:
    // PUSH0 PUSH1 9 JUMPI | PUSH1 0 MLOAD POP POP, and JUMPDEST CALLER POP POP.
    assert_eq!(
        run(&[0x5f, 0x60, 0x09, 0x57, 0x60, 0x00, 0x51, 0x50, 0x50]),
        Outcome::Halted(Halt::StackUnderflow)
    );
    assert_eq!(
        run(&[0x5b, 0x33, 0x50, 0x50]),
        Outcome::Halted(Halt::StackUnderflow)
    );
    // A block that fits runs to its end: PUSH0 PUSH0 POP POP STOP.
    assert_eq!(
        run(&[0x5f, 0x5f, 0x50, 0x50, 0x00]),
        Outcome::Halted(Halt::Stop)
    );
}

/// The gas `PUSH20 NEW; BALANCE; POP; GAS` costs after `prefix`, which `GAS` measures.
fn balance_cost_after(prefix: &[u8]) -> U256 {
    const NEW: [u8; 20] = [0x44; 20];
    let mut bytes = prefix.to_vec();
    bytes.push(0x5a);
    bytes.push(0x73);
    bytes.extend(NEW);
    bytes.extend([
        0x31, 0x50, 0x5a, 0x90, 0x03, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    ]);
    let mut interp = interp(&bytes);
    if let Some(target) = interp.world.accounts.get_mut(&TARGET) {
        target.balance = U256::from(1u8);
    }
    returned(&interp.transact(&call(TARGET)))
}

#[test]
fn an_address_a_call_creates_by_sending_it_value_stays_warm() {
    // CALL(GAS, NEW, 1, 0, 0, 0, 0); POP: NEW has no account until the value creates it.
    let mut call_new = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x60, 0x01, 0x73];
    call_new.extend([0x44; 20]);
    call_new.extend([0x5a, 0xf1, 0x50]);
    assert_eq!(balance_cost_after(&call_new), U256::from(3 + 100 + 2 + 2));
    assert_eq!(balance_cost_after(&[]), U256::from(3 + 2600 + 2 + 2));
}

#[test]
fn jump_record_tells_jumps_resolved_at_load_from_those_the_loop_runs() {
    // PUSH1 4 JUMP INVALID JUMPDEST(4) PUSH0 CALLDATALOAD JUMP; PUSH1 13 PUSH0 SWAP1 JUMP;
    // JUMPDEST(13) PUSH1 1 PUSH1 19 JUMPI JUMPDEST(19) STOP
    let code = code(&[
        0x60, 0x04, 0x56, 0xfe, 0x5b, 0x5f, 0x35, 0x56, 0x60, 0x0d, 0x5f, 0x90, 0x56, 0x5b, 0x60,
        0x01, 0x60, 0x13, 0x57, 0x5b, 0x00,
    ]);
    // Pushed right before: fused in both streams.
    assert_eq!(code.jump_record(2), Some(JumpRecord::Never));
    assert_eq!(code.jump_record(18), Some(JumpRecord::Never));
    // Read from calldata: no stream knows it.
    assert_eq!(code.jump_record(7), Some(JumpRecord::Always));
    // Pushed under another item: `fast` resolves the swap, the careful copy runs the jump.
    // Only the careful loop has run code that hasn't run yet.
    assert_eq!(code.jump_record(12), Some(JumpRecord::Always));
    for pc in [0, 3, 4, 13, 20, 21] {
        assert_eq!(code.jump_record(pc), None, "{pc}");
    }
    let mut world = World::default();
    world
        .accounts
        .insert(TARGET, Account::with_code(Rc::clone(&code)));
    Interp::new(
        world,
        Block::default(),
        Config::default(),
        Record::default(),
    )
    .transact(&call(TARGET));
    assert_eq!(code.jump_record(12), Some(JumpRecord::Sometimes));
    assert_eq!(code.jump_record(2), Some(JumpRecord::Never));
    assert_eq!(code.jump_record(7), Some(JumpRecord::Always));
}

/// A loop of 32 iterations whose back jump takes a target pushed under another item: the
/// careful loop runs that jump, and the fast loop runs it as resolved, unreported.
/// PUSH1 32; JUMPDEST(2) PUSH1 1 SWAP1 SUB DUP1 ISZERO PUSH1 19 JUMPI PUSH0 PUSH1 2 SWAP1 POP
/// JUMP(17) INVALID JUMPDEST(19) STOP
const COUNTDOWN: [u8; 21] = [
    0x60, 0x20, 0x5b, 0x60, 0x01, 0x90, 0x03, 0x80, 0x15, 0x60, 0x13, 0x57, 0x5f, 0x60, 0x02, 0x90,
    0x50, 0x56, 0xfe, 0x5b, 0x00,
];

/// The countdown under `translate_after`: its outcome, gas used, when the loop reports its
/// back jump once the transaction is done (`Sometimes` once the code has a translation: the
/// careful copy runs the jump, `fast` resolves it; `Always` while it has none), and how many
/// times the careful loop ran that jump.
fn countdown(translate_after: u32) -> (Outcome, u64, Option<JumpRecord>, usize) {
    let code = code(&COUNTDOWN);
    let mut world = World::default();
    world
        .accounts
        .insert(TARGET, Account::with_code(Rc::clone(&code)));
    let config = Config {
        translate_after,
        ..Config::default()
    };
    let mut interp = Interp::new(world, Block::default(), config, Record::default());
    let outcome = interp.transact(&call(TARGET));
    let careful = interp
        .rec
        .trace
        .iter()
        .filter(|event| matches!(event, Event::Jump { pc: 17, .. }))
        .count();
    (outcome, interp.gas_used, code.jump_record(17), careful)
}

#[test]
fn code_runs_untranslated_until_its_jumps_pay_for_translating_it() {
    let (eager, eager_gas, eager_record, eager_reports) = countdown(0);
    assert_eq!(eager, Outcome::Halted(Halt::Stop));
    assert_eq!(eager_record, Some(JumpRecord::Sometimes));
    assert_eq!(eager_reports, 0);
    // One jump per instruction: 19 with the padding. Each iteration but the last jumps once
    // (its branch out isn't taken), so the 19th back jump pays for the translation and the
    // other 12 run in the fast loop, unreported.
    let (lazy, lazy_gas, lazy_record, lazy_reports) = countdown(1);
    assert_eq!((lazy, lazy_gas), (eager.clone(), eager_gas));
    assert_eq!(lazy_record, Some(JumpRecord::Sometimes));
    assert_eq!(lazy_reports, 19);
    // Never worth it: the careful loop runs all 31 back jumps.
    let (careful, careful_gas, careful_record, careful_reports) = countdown(u32::MAX);
    assert_eq!((careful, careful_gas), (eager, eager_gas));
    assert_eq!(careful_record, Some(JumpRecord::Always));
    assert_eq!(careful_reports, 31);
}

#[test]
fn writes_record_the_value_they_replace_even_when_unchanged_or_rolled_back() {
    // Callee: PUSH1 1 PUSH0 SSTORE, PUSH0 PUSH0 REVERT, over slot 0 holding 5.
    let callee = store_then(&[0x5f, 0x5f, 0xfd]);
    // Caller: slot 0 from 0 to 1, to 1 again, to 2, then
    // PUSH0 x5 PUSH20 OTHER GAS CALL STOP.
    let mut tail = vec![0x60, 0x01, 0x5f, 0x55, 0x60, 0x02, 0x5f, 0x55];
    tail.extend([0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x73]);
    tail.extend_from_slice(OTHER.as_slice());
    tail.extend([0x5a, 0xf1, 0x00]);
    let caller = store_then(&tail);
    let mut interp = interp_with(&[(TARGET, &caller), (OTHER, &callee)], Config::default());
    if let Some(other) = interp.world.accounts.get_mut(&OTHER) {
        other.storage.insert(U256::ZERO, U256::from(5u8));
    }
    assert_eq!(interp.transact(&call(TARGET)), Outcome::Halted(Halt::Stop));
    let write = |address, old: u8, new: u8| Write {
        address,
        key: U256::ZERO,
        old: U256::from(old),
        new: U256::from(new),
    };
    assert_eq!(
        interp.rec.writes,
        [
            write(TARGET, 0, 1),
            write(TARGET, 1, 1),
            write(TARGET, 1, 2),
            write(OTHER, 5, 1),
        ]
    );
    // The callee's write stays recorded, in its frame; the frame's exit says it was undone.
    assert_eq!(
        interp.rec.trace,
        [
            Event::Enter(TARGET),
            Event::Store { pc: 3 },
            Event::Store { pc: 7 },
            Event::Store { pc: 11 },
            Event::Enter(OTHER),
            Event::Store { pc: 3 },
            Event::Exit { success: false },
            Event::Exit { success: true },
        ]
    );
    assert_eq!(
        interp.world.accounts[&OTHER].storage.get(&U256::ZERO),
        Some(&U256::from(5u8))
    );
}

const CHEATS: Address = address!("0x7109709ECfa91a80626fF3989D68f67F5b1DD12D");
const PRANKED: Address = address!("0x4000000000000000000000000000000000000004");

/// Calls the cheatcode address with the transaction's calldata, keeping 32 bytes of what it
/// returns, then OTHER twice. Slot 0: whether the cheatcode call succeeded; slots 1 and 2:
/// the caller OTHER saw each time; slot 3: the cheatcode's first word returned.
fn cheat_then_call_twice() -> Vec<u8> {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37];
    // PUSH1 32 PUSH0 CALLDATASIZE PUSH0 PUSH0 PUSH20 CHEATS GAS CALL PUSH0 SSTORE
    code.extend([0x60, 0x20, 0x5f, 0x36, 0x5f, 0x5f, 0x73]);
    code.extend_from_slice(CHEATS.as_slice());
    code.extend([0x5a, 0xf1, 0x5f, 0x55]);
    // PUSH0 MLOAD PUSH1 3 SSTORE
    code.extend([0x5f, 0x51, 0x60, 0x03, 0x55]);
    for slot in [1u8, 2] {
        // PUSH1 32 PUSH0 PUSH0 PUSH0 PUSH0 PUSH20 OTHER GAS CALL POP PUSH0 MLOAD PUSH1 slot SSTORE
        code.extend([0x60, 0x20, 0x5f, 0x5f, 0x5f, 0x5f, 0x73]);
        code.extend_from_slice(OTHER.as_slice());
        code.extend([0x5a, 0xf1, 0x50, 0x5f, 0x51, 0x60, slot, 0x55]);
    }
    code.push(0x00);
    code
}

/// CALLER PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
const RETURNS_CALLER: &[u8] = &[0x33, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];

fn cheat_call(selector: [u8; 4], words: &[U256]) -> Tx {
    let mut input = selector.to_vec();
    for word in words {
        input.extend(word.to_be_bytes::<32>());
    }
    Tx {
        input,
        ..call(TARGET)
    }
}

fn slot(interp: &Interp<'_, Record>, key: u8) -> U256 {
    interp.world.accounts[&TARGET]
        .storage
        .get(&U256::from(key))
        .copied()
        .unwrap_or_default()
}

fn cheating() -> Interp<'static, Record> {
    cheating_with(Semantics::Forge)
}

const REVERTER: Address = address!("0x5000000000000000000000000000000000000005");

/// Calls the cheatcode address with the transaction's calldata, then reverts.
fn cheat_then_revert() -> Vec<u8> {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37];
    // PUSH0 PUSH0 CALLDATASIZE PUSH0 PUSH0 PUSH20 CHEATS GAS CALL PUSH0 PUSH0 REVERT
    code.extend([0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73]);
    code.extend_from_slice(CHEATS.as_slice());
    code.extend([0x5a, 0xf1, 0x5f, 0x5f, 0xfd]);
    code
}

fn cheating_with(semantics: Semantics) -> Interp<'static, Record> {
    interp_with(
        &[
            (TARGET, &cheat_then_call_twice()),
            (OTHER, RETURNS_CALLER),
            (REVERTER, &cheat_then_revert()),
        ],
        Config {
            cheatcodes: true,
            semantics,
            ..Config::default()
        },
    )
}

/// `label(of, "")`, a cheat that changes nothing.
fn label(of: U256) -> Tx {
    cheat_call(hex!("c657c718"), &[of, U256::from(64u8), U256::ZERO])
}

#[test]
fn under_the_engine_semantics_a_failed_assert_or_assume_ends_the_transaction() {
    let (zero, one) = (U256::ZERO, U256::from(1u8));
    // `assume(bool)`, `assertTrue(bool)` and `assertEq(uint256,uint256)`, each failing, with
    // how the engine's semantics end it. Under forge's, the call to the cheatcode reverts,
    // which TARGET catches.
    for (failing, engine) in [
        (cheat_call(hex!("4c63e562"), &[zero]), Outcome::AssumedAway),
        (
            cheat_call(hex!("0c9fd581"), &[zero]),
            Outcome::AssertionFailed,
        ),
        (
            cheat_call(hex!("98296c54"), &[zero, one]),
            Outcome::AssertionFailed,
        ),
    ] {
        let mut interp = cheating_with(Semantics::Engine);
        assert_eq!(interp.transact(&failing), engine);
        let mut interp = cheating();
        assert_eq!(interp.transact(&failing), Outcome::Halted(Halt::Stop));
        assert_eq!(slot(&interp, 0), zero);
    }
    for holding in [
        cheat_call(hex!("4c63e562"), &[one]),
        cheat_call(hex!("0c9fd581"), &[one]),
        cheat_call(hex!("98296c54"), &[one, one]),
    ] {
        let mut interp = cheating_with(Semantics::Engine);
        assert_eq!(interp.transact(&holding), Outcome::Halted(Halt::Stop));
        assert_eq!(slot(&interp, 0), one);
    }
}

#[test]
fn under_the_engine_semantics_a_failed_transaction_puts_the_pranks_back() {
    let pranked = U256::from_be_slice(PRANKED.as_slice());
    let target = U256::from_be_slice(TARGET.as_slice());
    let reverter = U256::from_be_slice(REVERTER.as_slice());
    // `startPrank(PRANKED)` in a transaction that then reverts: forge keeps the prank, the
    // engine doesn't. A prank applies only to calls from the account that made it, so
    // REVERTER then makes the calls.
    for (semantics, caller) in [(Semantics::Forge, pranked), (Semantics::Engine, reverter)] {
        let mut interp = cheating_with(semantics);
        let to = ouroboros_concrete::To::Call(REVERTER);
        let start = Tx {
            to,
            ..cheat_call(hex!("06447d56"), &[pranked])
        };
        assert_eq!(
            interp.transact(&start),
            Outcome::Halted(Halt::Revert(Vec::new()))
        );
        interp
            .world
            .accounts
            .insert(REVERTER, Account::with_code(code(&cheat_then_call_twice())));
        let label = Tx {
            to,
            ..label(target)
        };
        assert_eq!(interp.transact(&label), Outcome::Halted(Halt::Stop));
        let storage = &interp.world.accounts[&REVERTER].storage;
        assert_eq!(
            [1u8, 2].map(|key| storage.get(&U256::from(key)).copied()),
            [Some(caller), Some(caller)],
            "{semantics:?}"
        );
    }
    // A transaction that succeeds keeps its prank under either.
    let mut interp = cheating_with(Semantics::Engine);
    interp.transact(&cheat_call(hex!("06447d56"), &[pranked]));
    interp.transact(&label(target));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [pranked, pranked]);
}

#[test]
fn prank_changes_the_caller_of_the_next_call_and_start_prank_of_every_call_until_stopped() {
    let pranked = U256::from_be_slice(PRANKED.as_slice());
    let target = U256::from_be_slice(TARGET.as_slice());
    for (selector, second) in [(hex!("ca669fa7"), target), (hex!("06447d56"), pranked)] {
        let mut interp = cheating();
        let tx = cheat_call(selector, &[pranked]);
        assert_eq!(
            interp.transact(&tx),
            Outcome::Halted(Halt::Stop),
            "{selector:x?}"
        );
        assert_eq!(
            [slot(&interp, 0), slot(&interp, 1), slot(&interp, 2)],
            [U256::from(1u8), pranked, second],
            "{selector:x?}"
        );
        // As in forge, a `startPrank` still applies in the next transaction, while the `prank`
        // ended at its call's return; `label` is a no-op.
        assert_eq!(interp.transact(&label(target)), Outcome::Halted(Halt::Stop));
        assert_eq!([slot(&interp, 1), slot(&interp, 2)], [second, second]);
    }
}

#[test]
fn assume_fails_the_call_on_false_and_deal_and_load_reach_the_world() {
    let mut interp = cheating();
    assert_eq!(
        interp.transact(&cheat_call(hex!("4c63e562"), &[U256::ZERO])),
        Outcome::Halted(Halt::Stop)
    );
    assert_eq!(slot(&interp, 0), U256::ZERO);
    interp.transact(&cheat_call(hex!("4c63e562"), &[U256::from(1u8)]));
    assert_eq!(slot(&interp, 0), U256::from(1u8));
    let other = U256::from_be_slice(OTHER.as_slice());
    interp.transact(&cheat_call(hex!("c88a5e6d"), &[other, U256::from(7u8)]));
    assert_eq!(interp.world.accounts[&OTHER].balance, U256::from(7u8));
    // `load` of TARGET's slot 0, which the call before set to 1.
    let target = U256::from_be_slice(TARGET.as_slice());
    interp.transact(&cheat_call(hex!("667f9d70"), &[target, U256::ZERO]));
    assert_eq!(slot(&interp, 3), U256::from(1u8));
}

#[test]
fn a_cheatcode_not_answered_stops_the_transaction_at_the_call() {
    let mut interp = cheating();
    // `ffi(string[])`, a cheat in forge's `Vm` the table doesn't hold, and no host.
    let Outcome::Unsupported { what, address, .. } = interp.transact(&cheat_call(
        hex!("89160467"),
        &[U256::from(32u8), U256::ZERO],
    )) else {
        panic!("answered");
    };
    assert_eq!(
        (what, address),
        (Unsupported::Cheatcode(hex!("89160467")), TARGET)
    );
    // A cheat this interpreter runs only with a path's values or in a campaign: `randomUint()`.
    let mut interp = cheating();
    let Outcome::Unsupported { what, .. } = interp.transact(&cheat_call(hex!("25124730"), &[]))
    else {
        panic!("answered");
    };
    assert_eq!(what, Unsupported::Cheatcode(hex!("25124730")));
}

/// The cheats the shared table decodes that this interpreter runs, beyond the pranks,
/// `deal` and `load`: what slot 0 (success) and slot 3 (the first word returned) hold.
#[test]
fn table_cheats_run_as_forge_runs_them() {
    let key = |byte: u8| U256::from(byte);
    // `warp(5)` sets the timestamp, which `getBlockTimestamp()` then reads.
    let mut interp = cheating();
    interp.transact(&cheat_call(hex!("e5d6bf02"), &[key(5)]));
    assert_eq!((slot(&interp, 0), interp.block.timestamp), (key(1), key(5)));
    interp.transact(&cheat_call(hex!("796b89b9"), &[]));
    assert_eq!(slot(&interp, 3), key(5));
    interp.block.number = key(9);
    interp.transact(&cheat_call(hex!("42cbb15c"), &[]));
    assert_eq!(slot(&interp, 3), key(9));
    // `addr(1)`, from `cast wallet address --private-key 1`.
    interp.transact(&cheat_call(hex!("ffa18649"), &[key(1)]));
    let one = address!("0x7E5F4552091A69125d5DfCb7b8C2659029395Bdf");
    assert_eq!(slot(&interp, 3), U256::from_be_slice(one.as_slice()));
    // `addr(0)` reverts, as forge refuses the key.
    interp.transact(&cheat_call(hex!("ffa18649"), &[key(0)]));
    assert_eq!(slot(&interp, 0), U256::ZERO);
    // `store(OTHER, 9, 4)`.
    let other = U256::from_be_slice(OTHER.as_slice());
    interp.transact(&cheat_call(hex!("70ca10bb"), &[other, key(9), key(4)]));
    assert_eq!(
        (
            slot(&interp, 0),
            interp.world.accounts[&OTHER].storage.get(&key(9))
        ),
        (key(1), Some(&key(4)))
    );
    // `store` on a precompile reverts.
    interp.transact(&cheat_call(hex!("70ca10bb"), &[key(1), key(9), key(4)]));
    assert_eq!(slot(&interp, 0), U256::ZERO);
    // `isIsolateMode()`.
    interp.transact(&cheat_call(hex!("17a5dbab"), &[]));
    assert_eq!((slot(&interp, 0), slot(&interp, 3)), (key(1), U256::ZERO));
}

/// The calls forge reverts before any cheat runs: too short for a selector, a selector
/// that is no cheat, and arguments shorter than the cheat's.
#[test]
fn calls_forge_rejects_revert_with_a_cheatcode_error() {
    let error = U256::from_be_slice(&keccak256("CheatcodeError(string)")[..4]) << 224;
    for input in [
        vec![0xe5, 0xd6],
        hex!("deadbeef").to_vec(),
        hex!("70ca10bb").to_vec(),
    ] {
        let mut interp = cheating();
        let outcome = interp.transact(&Tx {
            input: input.clone(),
            ..call(TARGET)
        });
        assert_eq!(outcome, Outcome::Halted(Halt::Stop), "{input:x?}");
        assert_eq!(slot(&interp, 0), U256::ZERO, "{input:x?}");
        assert_eq!(slot(&interp, 3) >> 224 << 224, error, "{input:x?}");
    }
}

/// A cheat the table doesn't hold goes to the host, as the engine's `Host::cheat`.
#[test]
fn the_host_runs_the_cheats_the_table_doesnt_hold() {
    let mut interp = cheating();
    interp.host = Some(Rc::new(|selector: [u8; 4], _: &[u8]| {
        (selector == hex!("c1978d1f")).then(|| Ok(U256::from(7u8).to_be_bytes::<32>().to_vec()))
    }));
    // `envUint("X")`
    interp.transact(&cheat_call(
        hex!("c1978d1f"),
        &[U256::from(32u8), U256::from(1u8), U256::from(0x58u8) << 248],
    ));
    assert_eq!(
        (slot(&interp, 0), slot(&interp, 3)),
        (U256::from(1u8), U256::from(7u8))
    );
    // `ffi`, which the host doesn't run.
    let Outcome::Unsupported { what, .. } = interp.transact(&cheat_call(
        hex!("89160467"),
        &[U256::from(32u8), U256::ZERO],
    )) else {
        panic!("answered");
    };
    assert_eq!(what, Unsupported::Cheatcode(hex!("89160467")));
}

#[test]
fn stop_prank_ends_a_start_prank_within_the_transaction() {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY; the cheatcode with calldata[0..36], then with
    // calldata[36..40]; then OTHER, the caller it saw going to slot 1.
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37];
    for (offset, size) in [(0u8, 36u8), (36, 4)] {
        // PUSH0 PUSH0 PUSH1 size PUSH1 offset PUSH0 PUSH20 CHEATS GAS CALL POP
        code.extend([0x5f, 0x5f, 0x60, size, 0x60, offset, 0x5f, 0x73]);
        code.extend_from_slice(CHEATS.as_slice());
        code.extend([0x5a, 0xf1, 0x50]);
    }
    code.extend([0x60, 0x20, 0x5f, 0x5f, 0x5f, 0x5f, 0x73]);
    code.extend_from_slice(OTHER.as_slice());
    code.extend([0x5a, 0xf1, 0x50, 0x5f, 0x51, 0x60, 0x01, 0x55, 0x00]);
    let mut interp = interp_with(
        &[(TARGET, &code), (OTHER, RETURNS_CALLER)],
        Config {
            cheatcodes: true,
            ..Config::default()
        },
    );
    let mut tx = cheat_call(hex!("06447d56"), &[U256::from_be_slice(PRANKED.as_slice())]);
    tx.input
        .extend(alloy_primitives::hex::decode("90c5013b").unwrap());
    assert_eq!(interp.transact(&tx), Outcome::Halted(Halt::Stop));
    assert_eq!(slot(&interp, 1), U256::from_be_slice(TARGET.as_slice()));
}

#[test]
fn a_prank_makes_its_sender_the_creator_of_the_next_create_and_start_prank_of_every_one() {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY; the cheatcode with the calldata;
    // PUSH0 PUSH0 CALLDATASIZE PUSH0 PUSH0 PUSH20 CHEATS GAS CALL POP
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73];
    code.extend_from_slice(CHEATS.as_slice());
    code.extend([0x5a, 0xf1, 0x50]);
    // Initcode CALLER PUSH0 SSTORE at 0x5d: PUSH3 0x335f55 PUSH1 0x40 MSTORE
    code.extend([0x62, 0x33, 0x5f, 0x55, 0x60, 0x40, 0x52]);
    for slot in [0u8, 1] {
        // PUSH1 3 PUSH1 0x5d PUSH0 CREATE PUSH1 slot SSTORE
        code.extend([0x60, 0x03, 0x60, 0x5d, 0x5f, 0xf0, 0x60, slot, 0x55]);
    }
    code.push(0x00);
    let pranked = U256::from_be_slice(PRANKED.as_slice());
    let word = |address: Address| U256::from_be_slice(address.as_slice());
    for (selector, second) in [
        (hex!("ca669fa7"), TARGET.create(0)),
        (hex!("06447d56"), PRANKED.create(1)),
    ] {
        let mut interp = interp_with(
            &[(TARGET, &code)],
            Config {
                cheatcodes: true,
                ..Config::default()
            },
        );
        let tx = cheat_call(selector, &[pranked]);
        assert_eq!(
            interp.transact(&tx),
            Outcome::Halted(Halt::Stop),
            "{selector:x?}"
        );
        let first = PRANKED.create(0);
        assert_eq!(
            [slot(&interp, 0), slot(&interp, 1)],
            [word(first), word(second)],
            "{selector:x?}"
        );
        // The initcode saw the pranked sender as its caller.
        assert_eq!(
            interp.world.accounts[&first].storage.get(&U256::ZERO),
            Some(&pranked),
            "{selector:x?}"
        );
    }
}

/// `etch` sets code as forge does, refusing a precompile and a malformed delegation;
/// slot 0 says whether the cheat succeeded.
#[test]
fn etch_sets_code_and_refuses_what_forge_refuses() {
    let etch = |target: U256, code: &[u8]| {
        let mut words = vec![target, U256::from(64u8), U256::from(code.len())];
        let mut padded = code.to_vec();
        padded.resize(code.len().div_ceil(32) * 32, 0);
        words.extend(padded.chunks(32).map(U256::from_be_slice));
        cheat_call(hex!("b4d6c782"), &words)
    };
    let other = U256::from_be_slice(OTHER.as_slice());
    let mut interp = cheating();
    interp.transact(&etch(other, &hex!("5f5ff3")));
    assert_eq!(slot(&interp, 0), U256::from(1u8));
    assert_eq!(interp.world.accounts[&OTHER].code.bytes(), hex!("5f5ff3"));
    // A refusal reverts the cheat alone: the run goes on and stores forge's error.
    let error = U256::from_be_slice(&keccak256("CheatcodeError(string)")[..4]) << 224;
    for (target, code) in [
        (U256::from(1u8), &hex!("00")[..]),
        (other, &hex!("ef0101")[..]),
    ] {
        let mut interp = cheating();
        let outcome = interp.transact(&etch(target, code));
        assert_eq!(outcome, Outcome::Halted(Halt::Stop), "{target} {code:x?}");
        assert_eq!(slot(&interp, 0), U256::ZERO, "{target} {code:x?}");
        assert_eq!(slot(&interp, 3) >> 224 << 224, error, "{target} {code:x?}");
    }
}

/// An `assert*` cheat that holds succeeds; one that fails reverts, as forge 1.9 does.
#[test]
fn assert_cheats_compare_as_forge_does() {
    let minus_one = U256::MAX;
    for (selector, a, b, holds) in [
        (hex!("98296c54"), U256::from(3u8), U256::from(3u8), true),
        (hex!("98296c54"), U256::from(3u8), U256::from(4u8), false),
        // -1 < 1 signed, not unsigned.
        (hex!("3e914080"), minus_one, U256::from(1u8), true),
        (hex!("b12fc005"), minus_one, U256::from(1u8), false),
        (hex!("0c9fd581"), U256::from(1u8), U256::ZERO, true),
    ] {
        let mut interp = cheating();
        let words: &[U256] = if selector == hex!("0c9fd581") {
            &[a]
        } else {
            &[a, b]
        };
        let outcome = interp.transact(&cheat_call(selector, words));
        assert_eq!(outcome, Outcome::Halted(Halt::Stop), "{selector:x?}");
        assert_eq!(
            slot(&interp, 0),
            U256::from(u8::from(holds)),
            "{selector:x?}"
        );
        if !holds {
            // forge reverts a failing one with `CheatcodeError(message)`.
            let selector_of_error = &keccak256("CheatcodeError(string)")[..4];
            let returned = slot(&interp, 3).to_be_bytes::<32>();
            assert_eq!(&returned[..4], selector_of_error, "{selector:x?}");
        }
    }
}

/// `store` and `etch` load their target as forge's journal does, which warms it: the
/// harness's calls to OTHER after one on OTHER cost 2,500 less (EIP-2929) than after one on
/// an address it doesn't call.
#[test]
fn store_and_etch_warm_their_target() {
    let other = U256::from_be_slice(OTHER.as_slice());
    let far = U256::from(0xfa4u16);
    let store = |target| {
        cheat_call(
            hex!("70ca10bb"),
            &[target, U256::from(9u8), U256::from(4u8)],
        )
    };
    // `etch(target, RETURNS_CALLER)`: OTHER's own code, so its calls run the same.
    let etch = |target| {
        let mut code = RETURNS_CALLER.to_vec();
        code.resize(32, 0);
        let (len, code) = (U256::from(RETURNS_CALLER.len()), U256::from_be_slice(&code));
        cheat_call(hex!("b4d6c782"), &[target, U256::from(64u8), len, code])
    };
    for (name, cheat) in [("store", &store as &dyn Fn(U256) -> Tx), ("etch", &etch)] {
        let gas = |target| {
            let mut interp = cheating();
            interp.transact(&cheat(target));
            assert_eq!(slot(&interp, 0), U256::from(1u8), "{name}");
            interp.gas_used
        };
        assert_eq!(gas(far) - gas(other), 2500, "{name}");
    }
}

/// `getCode` and `deployCode` of an artifact the interpreter's lookup doesn't know, or with no
/// lookup, are unsupported: forge's own lookup may still find it. One it knows, `getCode`
/// returns.
#[test]
fn artifact_cheats_need_a_lookup_that_knows_the_name() {
    let name = U256::from_be_slice(b"A.sol:A");
    // The name's head offset, length and bytes, left-aligned.
    let words = [U256::from(32u8), U256::from(7u8), name << (256 - 7 * 8)];
    for selector in [hex!("8d1cc925"), hex!("9a8325a0")] {
        for artifacts in [
            None,
            Some(Rc::new(|_: &str| None) as Rc<ouroboros_concrete::ArtifactCode<'_>>),
        ] {
            let mut interp = cheating();
            interp.artifacts = artifacts;
            let outcome = interp.transact(&cheat_call(selector, &words));
            assert!(
                matches!(outcome, Outcome::Unsupported { .. }),
                "{selector:x?}: {outcome:?}"
            );
        }
    }
    let mut interp = cheating();
    interp.artifacts = Some(Rc::new(|id: &str| (id == "A.sol:A").then(|| vec![0xab; 3])));
    let outcome = interp.transact(&cheat_call(hex!("8d1cc925"), &words));
    assert_eq!(outcome, Outcome::Halted(Halt::Stop));
    assert_eq!(slot(&interp, 0), U256::from(1u8));
    // The first word of `bytes`' encoding: its offset.
    assert_eq!(slot(&interp, 3), U256::from(32u8));
}

const SVM: Address = address!("0xF3993A62377BCd56AE39D773740A5390411E8BC9");
const SVM_RELAY: Address = address!("0x6000000000000000000000000000000000000006");
const CHEATS_RELAY: Address = address!("0x7000000000000000000000000000000000000007");

/// Calls `to` with the transaction's calldata, puts whether it succeeded in slot 0 and
/// returns what it returned.
fn relay(to: Address) -> Vec<u8> {
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37];
    // PUSH0 PUSH0 CALLDATASIZE PUSH0 PUSH0 PUSH20 to GAS CALL PUSH0 SSTORE
    code.extend([0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73]);
    code.extend_from_slice(to.as_slice());
    code.extend([0x5a, 0xf1, 0x5f, 0x55]);
    // RETURNDATASIZE PUSH0 PUSH0 RETURNDATACOPY RETURNDATASIZE PUSH0 RETURN
    code.extend([0x3d, 0x5f, 0x5f, 0x3e, 0x3d, 0x5f, 0xf3]);
    code
}

fn replaying(semantics: Semantics, values: Vec<PathValue>) -> Interp<'static, Record> {
    let mut interp = interp_with(
        &[(SVM_RELAY, &relay(SVM)), (CHEATS_RELAY, &relay(CHEATS))],
        Config {
            cheatcodes: true,
            semantics,
            ..Config::default()
        },
    );
    interp.path_values = Some(values.into());
    interp
}

/// `selector` with `words` as its arguments, sent through the relay to `to`.
fn relayed(to: Address, selector: [u8; 4], words: &[U256]) -> Tx {
    let relay = if to == SVM { SVM_RELAY } else { CHEATS_RELAY };
    Tx {
        to: ouroboros_concrete::To::Call(relay),
        ..cheat_call(selector, words)
    }
}

/// What a relayed call returned, and whether the cheat succeeded.
fn answer(interp: &mut Interp<'_, Record>, tx: &Tx) -> (bool, Vec<u8>) {
    let Outcome::Halted(Halt::Return(data)) = interp.transact(tx) else {
        panic!("not relayed");
    };
    let ouroboros_concrete::To::Call(relay) = tx.to else {
        panic!("a create");
    };
    let success = interp.world.accounts[&relay]
        .storage
        .get(&U256::ZERO)
        .copied();
    (success == Some(U256::from(1u8)), data)
}

fn word_of(value: U256) -> Vec<u8> {
    value.to_be_bytes::<32>().to_vec()
}

/// A byte array holding `bytes` from index 0, as the path's `createBytes` values are.
fn byte_array(bytes: &[u8]) -> ouroboros_expr::ArrayValue {
    let mut array = ouroboros_expr::ArrayValue::constant(
        ouroboros_expr::Width::WORD,
        ouroboros_expr::Width::BYTE,
        U256::ZERO,
    );
    for (index, &byte) in bytes.iter().enumerate() {
        array.set(U256::from(index), U256::from(byte));
    }
    array
}

/// `data` ABI-encoded as `bytes`.
fn bytes_of(data: &[u8]) -> Vec<u8> {
    let mut encoded = word_of(U256::from(32u8));
    encoded.extend(word_of(U256::from(data.len())));
    encoded.extend_from_slice(data);
    encoded.resize(64 + data.len().div_ceil(32) * 32, 0);
    encoded
}

#[test]
fn the_path_values_answer_the_svm_and_kontrol_cheats_extended_as_the_engine_extends_them() {
    let n = |value: u64| U256::from(value);
    let calldata = hex!("a9059cbb").to_vec();
    let mut interp = replaying(
        Semantics::Engine,
        vec![
            PathValue::Word(n(0xff)),
            PathValue::Word(n(0xff)),
            PathValue::Word(n(0xdead_beef)),
            PathValue::Bytes(byte_array(&[1, 2, 3])),
            PathValue::Calldata(calldata.clone()),
            PathValue::Word(n(77)),
            PathValue::Word(n(5)),
        ],
    );
    let other = U256::from_be_slice(OTHER.as_slice());
    for (tx, returned) in [
        // `createUint(8, "")` and `createInt(8, "")`: the same 8 bits, sign-extended.
        (
            relayed(SVM, hex!("66830dfa"), &[n(8), n(64), n(0)]),
            word_of(n(0xff)),
        ),
        (
            relayed(SVM, hex!("49b9c7d4"), &[n(8), n(64), n(0)]),
            word_of(U256::MAX),
        ),
        // `createBytes4("")`, left-aligned.
        (
            relayed(SVM, hex!("de143925"), &[n(32), n(0)]),
            word_of(n(0xdead_beef) << 224),
        ),
        // `createBytes(3, "")`.
        (
            relayed(SVM, hex!("eef5311d"), &[n(3), n(64), n(0)]),
            bytes_of(&[1, 2, 3]),
        ),
        // `createCalldata(OTHER)`.
        (
            relayed(SVM, hex!("b4e9e81c"), &[other]),
            bytes_of(&calldata),
        ),
        // `snapshotStorage(OTHER)`, the engine's hash.
        (relayed(SVM, hex!("5dbb8438"), &[other]), word_of(n(77))),
        // Kontrol's `freshUInt(4)`.
        (relayed(CHEATS, hex!("25449d64"), &[n(4)]), word_of(n(5))),
    ] {
        assert_eq!(
            answer(&mut interp, &tx),
            (true, returned),
            "{:x?}",
            tx.input
        );
    }
    assert_eq!(interp.path_values.as_ref().map(VecDeque::len), Some(0));
}

#[test]
fn the_random_cheats_take_the_path_values_forge_could_draw() {
    let n = |value: u64| U256::from(value);
    let mut interp = replaying(
        Semantics::Forge,
        vec![
            PathValue::Word(n(3)),
            PathValue::Bytes(byte_array(&[7, 8])),
            PathValue::Word(U256::MAX),
        ],
    );
    // `randomUint(1, 5)`, `randomBytes(2)` and `randomInt(8)`, whose -1 is sign-extended.
    for (tx, returned) in [
        (
            relayed(CHEATS, hex!("d61b051b"), &[n(1), n(5)]),
            word_of(n(3)),
        ),
        (
            relayed(CHEATS, hex!("6c5d32a9"), &[n(2)]),
            bytes_of(&[7, 8]),
        ),
        (
            relayed(CHEATS, hex!("12845966"), &[n(8)]),
            word_of(U256::MAX),
        ),
    ] {
        assert_eq!(
            answer(&mut interp, &tx),
            (true, returned),
            "{:x?}",
            tx.input
        );
    }
    // forge's refusals and a zero-bit number take no value.
    let refused = |message: &str| (false, ouroboros_evm::cheats::cheatcode_error(message));
    for (tx, returned) in [
        (
            relayed(CHEATS, hex!("d61b051b"), &[n(5), n(1)]),
            refused("vm.randomUint: min must be less than or equal to max"),
        ),
        (
            relayed(CHEATS, hex!("cf81e69c"), &[n(257)]),
            refused("vm.randomUint: number of bits cannot exceed 256"),
        ),
        (
            relayed(CHEATS, hex!("cf81e69c"), &[n(0)]),
            (true, word_of(n(0))),
        ),
    ] {
        assert_eq!(answer(&mut interp, &tx), returned, "{:x?}", tx.input);
    }
    assert_eq!(interp.path_values.as_ref().map(VecDeque::len), Some(0));
}

#[test]
fn a_run_that_leaves_the_path_diverges() {
    let n = |value: u64| U256::from(value);
    let create_uint = relayed(SVM, hex!("66830dfa"), &[n(8), n(64), n(0)]);
    // Without a path, the cheats that take its values are unsupported, as before.
    let mut interp = replaying(Semantics::Engine, Vec::new());
    interp.path_values = None;
    assert!(matches!(
        interp.transact(&create_uint),
        Outcome::Unsupported { .. }
    ));
    // Kontrol's `freshUInt(n)` for `n` outside 1..=32, where the engine is stuck.
    for bytes in [0, 33] {
        let mut interp = replaying(Semantics::Engine, vec![PathValue::Word(n(1))]);
        assert!(
            matches!(
                interp.transact(&relayed(CHEATS, hex!("25449d64"), &[n(bytes)])),
                Outcome::Unsupported { .. }
            ),
            "{bytes}"
        );
    }
    for (values, tx, divergence) in [
        (Vec::new(), create_uint.clone(), Divergence::Exhausted),
        (
            vec![PathValue::Bytes(byte_array(&[1]))],
            create_uint.clone(),
            Divergence::Kind,
        ),
        (
            vec![PathValue::Word(n(1))],
            relayed(SVM, hex!("b4e9e81c"), &[n(0)]),
            Divergence::Kind,
        ),
        // `randomUint(1, 5)` given 9, and `randomAddress()` given a word past 160 bits.
        (
            vec![PathValue::Word(n(9))],
            relayed(CHEATS, hex!("d61b051b"), &[n(1), n(5)]),
            Divergence::Random {
                cheat: "randomUint",
                value: n(9),
            },
        ),
        (
            vec![PathValue::Word(U256::from(1u8) << 160)],
            relayed(CHEATS, hex!("d5bee9f5"), &[]),
            Divergence::Random {
                cheat: "randomAddress",
                value: U256::from(1u8) << 160,
            },
        ),
        // `randomInt(8)` given 0xff, which isn't sign-extended.
        (
            vec![PathValue::Word(n(0xff))],
            relayed(CHEATS, hex!("12845966"), &[n(8)]),
            Divergence::Random {
                cheat: "randomInt",
                value: n(0xff),
            },
        ),
    ] {
        let mut interp = replaying(Semantics::Engine, values);
        assert_eq!(
            interp.transact(&tx),
            Outcome::Diverged(divergence),
            "{:x?}",
            tx.input
        );
    }
}

#[test]
fn under_the_engine_semantics_snapshot_ids_come_from_the_path_and_each_take_holds_its_id() {
    let n = |value: u64| U256::from(value);
    let take = relayed(CHEATS, hex!("9cd23835"), &[]);
    let delete = relayed(CHEATS, hex!("08d6b37a"), &[n(0)]);
    // Two takes of an unchanged state get one ID, as in halmos, and two deletes let it go.
    let mut interp = replaying(
        Semantics::Engine,
        vec![PathValue::Word(n(0)), PathValue::Word(n(0))],
    );
    for (tx, returned) in [
        (&take, n(0)),
        (&take, n(0)),
        (&delete, n(1)),
        (&delete, n(1)),
        (&delete, n(0)),
    ] {
        assert_eq!(answer(&mut interp, tx), (true, word_of(returned)));
    }
    // forge's count up, from no path.
    let mut interp = replaying(Semantics::Forge, Vec::new());
    for (tx, returned) in [
        (&take, n(0)),
        (&take, n(1)),
        (&delete, n(1)),
        (&delete, n(0)),
    ] {
        assert_eq!(answer(&mut interp, tx), (true, word_of(returned)));
    }
}

const HANDLER: Address = address!("0x8000000000000000000000000000000000000008");
const IDENTITY: Address = address!("0x0000000000000000000000000000000000000004");

/// A handler. With no calldata it makes `calls` in turn, each `(to, input, value)`, and
/// for the `i`th puts whether it succeeded in slot `10 + i`, the size of what it returned in
/// slot `20 + i` and the first word of that in slot `30 + i`. With calldata, as the call an
/// `executeFromHere` makes, it puts its caller in slot 2, the first word in slot 3 and its
/// value in slot 4, then reverts if the second word is nonzero.
fn handler(calls: &[(Address, &[u8], u8)]) -> Vec<u8> {
    // CALLDATASIZE PUSH2 reentered JUMPI, patched below.
    let mut code = vec![0x36, 0x61, 0, 0, 0x57];
    for (i, &(to, input, value)) in (0u8..).zip(calls) {
        for (chunk, at) in input.chunks(32).zip((0u8..).step_by(32)) {
            let mut word = [0u8; 32];
            word[..chunk.len()].copy_from_slice(chunk);
            // PUSH32 word PUSH1 at MSTORE
            code.push(0x7f);
            code.extend(word);
            code.extend([0x60, at, 0x52]);
        }
        let len = u8::try_from(input.len()).unwrap_or_else(|_| panic!("an input over 255 bytes"));
        // PUSH1 32 PUSH2 0x100 PUSH1 len PUSH0 PUSH1 value PUSH20 to GAS CALL
        code.extend([
            0x60, 0x20, 0x61, 0x01, 0x00, 0x60, len, 0x5f, 0x60, value, 0x73,
        ]);
        code.extend_from_slice(to.as_slice());
        code.extend([0x5a, 0xf1]);
        // PUSH1 10+i SSTORE RETURNDATASIZE PUSH1 20+i SSTORE PUSH2 0x100 MLOAD PUSH1 30+i SSTORE
        code.extend([0x60, 10 + i, 0x55, 0x3d, 0x60, 20 + i, 0x55]);
        code.extend([0x61, 0x01, 0x00, 0x51, 0x60, 30 + i, 0x55]);
    }
    code.push(0x00);
    let reentered = u16::try_from(code.len())
        .unwrap_or_else(|_| panic!("code over 64 KiB"))
        .to_be_bytes();
    code[2..4].copy_from_slice(&reentered);
    // JUMPDEST CALLER PUSH1 2 SSTORE PUSH0 CALLDATALOAD PUSH1 3 SSTORE CALLVALUE PUSH1 4 SSTORE
    code.extend([0x5b, 0x33, 0x60, 0x02, 0x55, 0x5f, 0x35, 0x60, 0x03, 0x55]);
    code.extend([0x34, 0x60, 0x04, 0x55]);
    // PUSH1 32 CALLDATALOAD PUSH2 reverts JUMPI STOP
    let reverts = u16::try_from(code.len() + 8)
        .unwrap_or_else(|_| panic!("code over 64 KiB"))
        .to_be_bytes();
    code.extend([0x60, 0x20, 0x35, 0x61, reverts[0], reverts[1], 0x57, 0x00]);
    // JUMPDEST PUSH0 PUSH0 REVERT
    code.extend([0x5b, 0x5f, 0x5f, 0xfd]);
    code
}

const EXECUTE_FROM_HERE: [u8; 4] = hex!("ccc26c38");

/// Runs `handler(calls)` from a transaction with no calldata, under the engine's
/// semantics with the path's `values`: the outcome, and the handler's slots.
fn handle(
    calls: &[(Address, &[u8], u8)],
    values: Vec<PathValue>,
) -> (Outcome, BTreeMap<U256, U256>) {
    let mut interp = interp_with(
        &[(HANDLER, &handler(calls)), (OTHER, RETURNS_CALLER)],
        Config {
            cheatcodes: true,
            semantics: Semantics::Engine,
            ..Config::default()
        },
    );
    let Some(account) = interp.world.accounts.get_mut(&HANDLER) else {
        panic!("no handler");
    };
    account.balance = U256::from(1u8);
    interp.path_values = Some(values.into());
    let outcome = interp.transact(&call(HANDLER));
    let slots = interp.world.accounts[&HANDLER]
        .storage
        .iter()
        .map(|(&key, &value)| (key, value))
        .collect();
    (outcome, slots)
}

fn slots(entries: &[(u8, U256)]) -> BTreeMap<U256, U256> {
    entries
        .iter()
        .map(|&(key, value)| (U256::from(key), value))
        .collect()
}

#[test]
fn execute_from_here_makes_the_path_s_call_and_returns_an_empty_success_whatever_it_does() {
    let n = |value: u64| U256::from(value);
    let handler = U256::from_be_slice(HANDLER.as_slice());
    let words = |words: &[U256]| words.iter().flat_map(U256::to_be_bytes::<32>).collect();
    let execute = [(SVM, EXECUTE_FROM_HERE.as_slice(), 0)];
    let stop = Outcome::Halted(Halt::Stop);
    // The call runs the handler's code from the handler, and its writes stay.
    assert_eq!(
        handle(&execute, vec![PathValue::Reentry(Some(words(&[n(7)])))]),
        (stop.clone(), slots(&[(10, n(1)), (2, handler), (3, n(7))]))
    );
    // One that reverts leaves nothing, and the cheat still succeeds with nothing returned.
    assert_eq!(
        handle(
            &execute,
            vec![PathValue::Reentry(Some(words(&[n(7), n(1)])))]
        ),
        (stop.clone(), slots(&[(10, n(1))]))
    );
    // The path made no call.
    assert_eq!(
        handle(&execute, vec![PathValue::Reentry(None)]),
        (stop.clone(), slots(&[(10, n(1))]))
    );
    assert_eq!(
        handle(&execute, vec![PathValue::Word(n(1))]).0,
        Outcome::Diverged(Divergence::Kind)
    );
    // After a call that returned a byte, and sent with value: the call gets none, and the
    // cheat returns nothing.
    assert_eq!(
        handle(
            &[(IDENTITY, &[0xaa], 0), (SVM, &EXECUTE_FROM_HERE, 1)],
            vec![PathValue::Reentry(Some(words(&[n(7)])))]
        ),
        (
            stop.clone(),
            slots(&[
                (10, n(1)),
                (20, n(1)),
                (30, n(0xaa) << 248),
                (11, n(1)),
                (31, n(0xaa) << 248),
                (2, handler),
                (3, n(7)),
            ])
        )
    );
    // As in the engine, its end doesn't end a `prank` its caller made, which the next
    // call takes.
    let prank = cheat_call(hex!("ca669fa7"), &[U256::from_be_slice(PRANKED.as_slice())]).input;
    assert_eq!(
        handle(
            &[
                (CHEATS, &prank, 0),
                (SVM, &EXECUTE_FROM_HERE, 0),
                (OTHER, &[], 0)
            ],
            vec![PathValue::Reentry(Some(words(&[n(7)])))]
        ),
        (
            stop,
            slots(&[
                (10, n(1)),
                (11, n(1)),
                (12, n(1)),
                (22, n(32)),
                (32, U256::from_be_slice(PRANKED.as_slice())),
                (2, handler),
                (3, n(7)),
            ])
        )
    );
    // An expectation pending at its end, which the engine judges as at a call's.
    let (outcome, _) = handle(
        &[(CHEATS, &hex!("f4844814"), 0), (SVM, &EXECUTE_FROM_HERE, 0)],
        vec![PathValue::Reentry(Some(words(&[n(7)])))],
    );
    assert!(
        matches!(
            outcome,
            Outcome::Unsupported {
                what: Unsupported::Svm(EXECUTE_FROM_HERE),
                address: HANDLER,
                ..
            }
        ),
        "{outcome:?}"
    );
}

const STORE: Address = address!("0x9000000000000000000000000000000000000009");
const COPY: Address = address!("0xa00000000000000000000000000000000000000a");
const SVM_REVERTER: Address = address!("0xb00000000000000000000000000000000000000b");
const ENABLER: Address = address!("0xc00000000000000000000000000000000000000c");
const RELAYS_ENABLE: Address = address!("0xd00000000000000000000000000000000000000d");
const WARM: Address = address!("0xe00000000000000000000000000000000000000e");
const KONTROL: Address = address!("0xf00000000000000000000000000000000000000f");
const HOOK_HANDLER: Address = address!("0x1100000000000000000000000000000000000011");
const MAPPING: Address = address!("0x1200000000000000000000000000000000000012");

/// From the cheat address, a storage hook's callback: loads its slot 7 and clears it, logs
/// its calldata with the gas it has as the topic, and reverts with it if the selector is
/// `0x22222222`. From any other caller, a relay to the cheats, so the hooks it registers call
/// it back.
fn hook_handler() -> Vec<u8> {
    let relay = relay(CHEATS);
    // CALLER PUSH20 CHEATS EQ PUSH1 callback JUMPI
    let mut code = vec![0x33, 0x73];
    code.extend_from_slice(CHEATS.as_slice());
    let callback = u8::try_from(26 + relay.len()).unwrap_or(0);
    code.extend([0x14, 0x60, callback, 0x57]);
    code.extend(relay);
    // JUMPDEST PUSH1 7 SLOAD POP PUSH0 PUSH1 7 SSTORE
    code.extend([0x5b, 0x60, 0x07, 0x54, 0x50, 0x5f, 0x60, 0x07, 0x55]);
    // CALLDATASIZE PUSH0 PUSH0 CALLDATACOPY GAS CALLDATASIZE PUSH0 LOG1
    code.extend([0x36, 0x5f, 0x5f, 0x37, 0x5a, 0x36, 0x5f, 0xa1]);
    // PUSH0 CALLDATALOAD PUSH1 224 SHR PUSH4 0x22222222 EQ PUSH1 revert JUMPI STOP
    let revert = u8::try_from(code.len() + 15).unwrap_or(0);
    code.extend([
        0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63, 0x22, 0x22, 0x22, 0x22, 0x14,
    ]);
    code.extend([0x60, revert, 0x57, 0x00]);
    // JUMPDEST CALLDATASIZE PUSH0 REVERT
    code.extend([0x5b, 0x36, 0x5f, 0xfd]);
    code
}

/// With calldata `(k1, k2, value)`, stores `value` at `keccak(k2 . keccak(k1 . 1))`, a slot
/// of a mapping of mappings at root 1; with a fourth word, at that slot, having hashed only
/// 64 zero bytes.
const MAPPING_OF_MAPPINGS: &[u8] = &[
    // CALLDATASIZE PUSH1 128 EQ PUSH1 37 JUMPI
    0x36, 0x60, 0x80, 0x14, 0x60, 0x25, 0x57,
    // PUSH0 CALLDATALOAD PUSH0 MSTORE PUSH1 1 PUSH1 32 MSTORE PUSH1 64 PUSH0 KECCAK256
    0x5f, 0x35, 0x5f, 0x52, 0x60, 0x01, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0x20,
    // PUSH1 32 MSTORE PUSH1 32 CALLDATALOAD PUSH0 MSTORE
    0x60, 0x20, 0x52, 0x60, 0x20, 0x35, 0x5f, 0x52,
    // PUSH1 64 CALLDATALOAD PUSH1 64 PUSH0 KECCAK256 SSTORE STOP
    0x60, 0x40, 0x35, 0x60, 0x40, 0x5f, 0x20, 0x55, 0x00,
    // JUMPDEST PUSH1 64 PUSH0 KECCAK256 POP
    0x5b, 0x60, 0x40, 0x5f, 0x20, 0x50,
    // PUSH1 64 CALLDATALOAD PUSH1 96 CALLDATALOAD SSTORE STOP
    0x60, 0x40, 0x35, 0x60, 0x60, 0x35, 0x55, 0x00,
];

/// A cheat call through [`hook_handler`], which the hooks it registers call back.
fn handled(selector: [u8; 4], words: &[U256]) -> Tx {
    Tx {
        to: ouroboros_concrete::To::Call(HOOK_HANDLER),
        ..cheat_call(selector, words)
    }
}

/// The calldata of a callback with `selector`: the words after it.
fn callback_input(selector: [u8; 4], words: &[U256]) -> Vec<u8> {
    let mut input = selector.to_vec();
    for word in words {
        input.extend(word.to_be_bytes::<32>());
    }
    input
}

/// Zeroes the slot its calldata names, then returns it.
const ZERO_THEN_READ: &[u8] = &[
    // PUSH0 PUSH0 CALLDATALOAD SSTORE
    0x5f, 0x5f, 0x35, 0x55,
    // PUSH0 CALLDATALOAD SLOAD PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    0x5f, 0x35, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
];

/// Loads its slot 2, calls Kontrol's `symbolicStorage` on itself, and returns slot 2.
fn load_then_kontrol() -> Vec<u8> {
    // PUSH1 2 SLOAD POP
    let mut code = vec![0x60, 0x02, 0x54, 0x50];
    // PUSH4 symbolicStorage PUSH1 224 SHL PUSH0 MSTORE ADDRESS PUSH1 4 MSTORE
    code.extend([0x63, 0x2d, 0xe0, 0x59, 0xae, 0x60, 0xe0, 0x1b, 0x5f, 0x52]);
    code.extend([0x30, 0x60, 0x04, 0x52]);
    // PUSH0 PUSH0 PUSH1 36 PUSH0 PUSH0 PUSH20 CHEATS GAS CALL POP
    code.extend([0x5f, 0x5f, 0x60, 0x24, 0x5f, 0x5f, 0x73]);
    code.extend_from_slice(CHEATS.as_slice());
    code.extend([0x5a, 0xf1, 0x50]);
    // PUSH1 2 SLOAD PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend([0x60, 0x02, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    code
}

/// With one word of calldata, returns that slot; with two, sets the slot the first names to
/// the second.
const SLOTS: &[u8] = &[
    // PUSH1 32 CALLDATASIZE GT PUSH1 16 JUMPI
    0x60, 0x20, 0x36, 0x11, 0x60, 0x10, 0x57,
    // PUSH0 CALLDATALOAD SLOAD PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    0x5f, 0x35, 0x54, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    // JUMPDEST PUSH1 32 CALLDATALOAD PUSH0 CALLDATALOAD SSTORE STOP
    0x5b, 0x60, 0x20, 0x35, 0x5f, 0x35, 0x55, 0x00,
];

fn storing(semantics: Semantics, values: Vec<PathValue>) -> Interp<'static, Record> {
    let reverter = cheat_then_revert_to(SVM);
    let kontrol = load_then_kontrol();
    let handler = hook_handler();
    let mut interp = interp_with(
        &[
            (SVM_RELAY, &relay(SVM)),
            (CHEATS_RELAY, &relay(CHEATS)),
            (STORE, SLOTS),
            (COPY, SLOTS),
            (SVM_REVERTER, &reverter),
            (ENABLER, &relay(SVM_REVERTER)),
            (RELAYS_ENABLE, &relay(SVM_RELAY)),
            (WARM, ZERO_THEN_READ),
            (KONTROL, &kontrol),
            (HOOK_HANDLER, &handler),
            (MAPPING, MAPPING_OF_MAPPINGS),
        ],
        Config {
            cheatcodes: true,
            semantics,
            ..Config::default()
        },
    );
    interp.path_values = Some(values.into());
    interp
}

/// [`cheat_then_revert`], calling `to`.
fn cheat_then_revert_to(to: Address) -> Vec<u8> {
    let mut code = vec![0x36, 0x5f, 0x5f, 0x37, 0x5f, 0x5f, 0x36, 0x5f, 0x5f, 0x73];
    code.extend_from_slice(to.as_slice());
    code.extend([0x5a, 0xf1, 0x5f, 0x5f, 0xfd]);
    code
}

fn read(interp: &mut Interp<'_, Record>, at: Address, slot: u64) -> Outcome {
    interp.transact(&Tx {
        input: word_of(U256::from(slot)),
        ..call(at)
    })
}

fn write(interp: &mut Interp<'_, Record>, at: Address, slot: u64, value: u64) {
    let mut input = word_of(U256::from(slot));
    input.extend(word_of(U256::from(value)));
    let outcome = interp.transact(&Tx { input, ..call(at) });
    assert_eq!(outcome, Outcome::Halted(Halt::Stop));
}

fn holds(value: u64) -> Outcome {
    Outcome::Halted(Halt::Return(word_of(U256::from(value))))
}

#[test]
fn arbitrary_storage_gives_a_marked_account_s_cold_zero_slots_the_path_s_values() {
    let n = |value: u64| U256::from(value);
    let store = U256::from_be_slice(STORE.as_slice());
    let copy = U256::from_be_slice(COPY.as_slice());
    let mut interp = storing(Semantics::Engine, Vec::new());
    interp.arbitrary_values = [
        ((STORE, n(5), 0), n(42)),
        ((STORE, n(8), 1), n(88)),
        ((STORE, n(9), 1), n(99)),
    ]
    .into_iter()
    .collect();
    write(&mut interp, STORE, 8, 3);
    let mark = relayed(CHEATS, hex!("e1631837"), &[store]);
    assert_eq!(answer(&mut interp, &mark), (true, Vec::new()));
    // A cold zero slot gets its value, and keeps it in later transactions.
    assert_eq!(read(&mut interp, STORE, 5), holds(42));
    assert_eq!(read(&mut interp, STORE, 5), holds(42));
    // One holding a value keeps it.
    assert_eq!(read(&mut interp, STORE, 8), holds(3));
    // One `vm.store` set keeps that, generated or not.
    let store_7 = relayed(CHEATS, hex!("70ca10bb"), &[store, n(7), n(4)]);
    assert_eq!(answer(&mut interp, &store_7), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 7), holds(4));
    let store_10 = relayed(CHEATS, hex!("70ca10bb"), &[store, n(10), n(0)]);
    assert_eq!(answer(&mut interp, &store_10), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 10), holds(0));
    // A copy can't be marked; one of a marked account takes its values.
    let refuse = relayed(CHEATS, hex!("203dac0d"), &[copy, store]);
    let refused = ouroboros_evm::cheats::cheatcode_error(
        "vm.copyStorage: target address cannot have arbitrary storage",
    );
    assert_eq!(answer(&mut interp, &refuse), (false, refused));
    // A second mark, with overwrite: a slot holding a value gets one too.
    let overwrite = relayed(CHEATS, hex!("d3ec2a0b"), &[store, n(1)]);
    assert_eq!(answer(&mut interp, &overwrite), (true, Vec::new()));
    // Not for `vm.load`, and not again once the slot has its value.
    let load_8 = relayed(CHEATS, hex!("667f9d70"), &[store, n(8)]);
    assert_eq!(answer(&mut interp, &load_8), (true, word_of(n(3))));
    assert_eq!(read(&mut interp, STORE, 8), holds(88));
    write(&mut interp, STORE, 8, 1);
    assert_eq!(read(&mut interp, STORE, 8), holds(1));
    let copied = relayed(CHEATS, hex!("203dac0d"), &[store, copy]);
    assert_eq!(answer(&mut interp, &copied), (true, Vec::new()));
    // `vm.load` of the copy's cold zero slot 9: the source's value, which the source gets.
    let load = relayed(CHEATS, hex!("667f9d70"), &[copy, n(9)]);
    assert_eq!(answer(&mut interp, &load), (true, word_of(n(99))));
    // The copy's slots that hold a value, or that `vm.store` set, keep theirs.
    write(&mut interp, COPY, 12, 7);
    assert_eq!(read(&mut interp, COPY, 12), holds(7));
    let store_13 = relayed(CHEATS, hex!("70ca10bb"), &[copy, n(13), n(0)]);
    assert_eq!(answer(&mut interp, &store_13), (true, Vec::new()));
    assert_eq!(read(&mut interp, COPY, 13), holds(0));
    // A third mark starts over, but slot 9 holds the value the source was given, though
    // the source never read it.
    assert_eq!(answer(&mut interp, &mark), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 9), holds(99));
    // Slot 6, cold and zero, has no value on the path.
    assert_eq!(
        read(&mut interp, STORE, 6),
        Outcome::Diverged(Divergence::ArbitraryNotGenerated {
            address: STORE,
            slot: n(6),
            epoch: 2,
        })
    );
    // Without a path, the cheat is unsupported.
    let mut interp = storing(Semantics::Forge, Vec::new());
    interp.path_values = None;
    assert!(matches!(
        interp.transact(&mark),
        Outcome::Unsupported { .. }
    ));
}

#[test]
fn arbitrary_storage_without_overwrite_or_at_a_warm_slot_keeps_the_value() {
    let n = |value: u64| U256::from(value);
    let mut interp = storing(Semantics::Engine, Vec::new());
    write(&mut interp, STORE, 8, 3);
    let store = U256::from_be_slice(STORE.as_slice());
    let mark = relayed(CHEATS, hex!("d3ec2a0b"), &[store, n(0)]);
    assert_eq!(answer(&mut interp, &mark), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 8), holds(3));
    // A zero slot the transaction wrote is warm, so it isn't given a value.
    let warm = U256::from_be_slice(WARM.as_slice());
    let mark = relayed(CHEATS, hex!("e1631837"), &[warm]);
    assert_eq!(answer(&mut interp, &mark), (true, Vec::new()));
    assert_eq!(read(&mut interp, WARM, 5), holds(0));
}

#[test]
fn kontrol_symbolic_storage_writes_the_path_s_values_to_the_slots_already_loaded() {
    let n = |value: u64| U256::from(value);
    let mut array = ouroboros_expr::ArrayValue::constant(
        ouroboros_expr::Width::WORD,
        ouroboros_expr::Width::WORD,
        U256::ZERO,
    );
    array.set(n(2), n(33));
    let mut interp = storing(
        Semantics::Engine,
        vec![PathValue::Storage {
            array,
            kept: std::collections::BTreeSet::new(),
        }],
    );
    let kontrol = U256::from_be_slice(KONTROL.as_slice());
    let store_2 = relayed(CHEATS, hex!("70ca10bb"), &[kontrol, n(2), n(5)]);
    assert_eq!(answer(&mut interp, &store_2), (true, Vec::new()));
    assert_eq!(read(&mut interp, KONTROL, 0), holds(33));
}

#[test]
fn symbolic_storage_gives_its_slots_the_path_s_values_but_those_the_path_wrote() {
    let n = |value: u64| U256::from(value);
    let store = U256::from_be_slice(STORE.as_slice());
    let array = |entries: &[(u64, u64)]| {
        let mut array = ouroboros_expr::ArrayValue::constant(
            ouroboros_expr::Width::WORD,
            ouroboros_expr::Width::WORD,
            U256::ZERO,
        );
        for &(key, value) in entries {
            array.set(n(key), n(value));
        }
        array
    };
    let mut interp = storing(
        Semantics::Engine,
        vec![
            PathValue::Word(n(0)),
            PathValue::Storage {
                array: array(&[(1, 11), (2, 22), (4, 44)]),
                kept: std::iter::once(n(2)).collect(),
            },
            PathValue::Storage {
                array: array(&[(1, 13)]),
                kept: std::collections::BTreeSet::new(),
            },
            PathValue::Storage {
                array: array(&[(2, 33)]),
                kept: std::collections::BTreeSet::new(),
            },
        ],
    );
    write(&mut interp, STORE, 2, 5);
    let take = relayed(CHEATS, hex!("9cd23835"), &[]);
    assert_eq!(answer(&mut interp, &take), (true, word_of(n(0))));
    let enable = relayed(SVM, hex!("dc00ba4d"), &[store]);
    assert_eq!(answer(&mut interp, &enable), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 1), holds(11));
    assert_eq!(read(&mut interp, STORE, 2), holds(5));
    assert_eq!(read(&mut interp, STORE, 3), holds(0));
    // A slot written before it is read holds what was written.
    write(&mut interp, STORE, 4, 7);
    assert_eq!(read(&mut interp, STORE, 4), holds(7));
    // A write stays, and a revert to the snapshot before the enable undoes both.
    write(&mut interp, STORE, 1, 12);
    assert_eq!(read(&mut interp, STORE, 1), holds(12));
    let revert = relayed(CHEATS, hex!("c2527405"), &[n(0)]);
    assert_eq!(answer(&mut interp, &revert), (true, word_of(n(1))));
    assert_eq!(read(&mut interp, STORE, 1), holds(0));
    // Enabled again, as the revert made it not symbolic: the path's next storage, which a
    // second enable doesn't take.
    assert_eq!(answer(&mut interp, &enable), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 1), holds(13));
    assert_eq!(answer(&mut interp, &enable), (true, Vec::new()));
    // Kontrol's `symbolicStorage` forgets what the slots held, the kept ones too.
    let kontrol = relayed(CHEATS, hex!("2de059ae"), &[store]);
    assert_eq!(answer(&mut interp, &kontrol), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 2), holds(33));
    assert_eq!(read(&mut interp, STORE, 1), holds(0));
    assert_eq!(interp.path_values.as_ref().map(VecDeque::len), Some(0));
}

#[test]
fn a_call_that_enables_symbolic_storage_and_fails_diverges() {
    let store = U256::from_be_slice(STORE.as_slice());
    let mut interp = storing(
        Semantics::Engine,
        vec![PathValue::Storage {
            array: ouroboros_expr::ArrayValue::constant(
                ouroboros_expr::Width::WORD,
                ouroboros_expr::Width::WORD,
                U256::ZERO,
            ),
            kept: std::collections::BTreeSet::new(),
        }],
    );
    // ENABLER calls SVM_REVERTER, which enables STORE's and reverts.
    let tx = Tx {
        to: ouroboros_concrete::To::Call(ENABLER),
        ..cheat_call(hex!("dc00ba4d"), &[store])
    };
    assert_eq!(
        interp.transact(&tx),
        Outcome::Diverged(Divergence::EnableReverted)
    );
}

#[test]
fn an_enable_in_a_call_that_succeeded_belongs_to_its_caller() {
    let store = U256::from_be_slice(STORE.as_slice());
    let mut interp = storing(
        Semantics::Engine,
        vec![PathValue::Storage {
            array: ouroboros_expr::ArrayValue::constant(
                ouroboros_expr::Width::WORD,
                ouroboros_expr::Width::WORD,
                U256::ZERO,
            ),
            kept: std::collections::BTreeSet::new(),
        }],
    );
    // RELAYS_ENABLE calls SVM_RELAY, which enables STORE's; both succeed.
    let enable = Tx {
        to: ouroboros_concrete::To::Call(RELAYS_ENABLE),
        ..cheat_call(hex!("dc00ba4d"), &[store])
    };
    assert_eq!(
        interp.transact(&enable),
        Outcome::Halted(Halt::Return(Vec::new()))
    );
    // A later call that fails, at the depth the enable ran at, doesn't undo it.
    let fails = Tx {
        to: ouroboros_concrete::To::Call(ENABLER),
        ..enable
    };
    assert_eq!(
        interp.transact(&fails),
        Outcome::Halted(Halt::Return(Vec::new()))
    );
}

#[test]
fn storage_hooks_call_back_the_registering_contract_after_each_access() {
    let n = |value: u64| U256::from(value);
    let store = U256::from_be_slice(STORE.as_slice());
    let handler = U256::from_be_slice(HOOK_HANDLER.as_slice());
    let logs = |interp: &Interp<'_, Record>| {
        let logs: Vec<_> = interp
            .logs
            .iter()
            .map(|log| (log.address, log.data.clone()))
            .collect();
        logs
    };
    let (good, bad) = (hex!("11111111"), hex!("22222222"));
    let selector = |selector: [u8; 4]| {
        let mut word = [0; 32];
        word[..4].copy_from_slice(&selector);
        U256::from_be_bytes(word)
    };
    let mut interp = storing(Semantics::Forge, Vec::new());
    write(&mut interp, STORE, 5, 3);
    // The callback clears its slot 7, for which a refund would pay.
    let set_7 = relayed(CHEATS, hex!("70ca10bb"), &[handler, n(7), n(1)]);
    assert_eq!(answer(&mut interp, &set_7), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 6), holds(0));
    let unhooked = interp.gas_used;
    let load = handled(hex!("37c7cf5e"), &[store, selector(good)]);
    assert_eq!(answer(&mut interp, &load), (true, Vec::new()));
    // The frame that read gets its gas back, but no refund the callback earned.
    assert_eq!(read(&mut interp, STORE, 8), holds(0));
    assert_eq!(interp.gas_used, unhooked);
    let cleared = interp.world.accounts[&HOOK_HANDLER]
        .storage
        .get(&n(7))
        .copied();
    assert_eq!(cleared.unwrap_or_default(), U256::ZERO);
    // After the read, with the value read.
    assert_eq!(read(&mut interp, STORE, 5), holds(3));
    let called = callback_input(good, &[store, n(5), n(3)]);
    assert_eq!(logs(&interp), [(HOOK_HANDLER, called)]);
    // With all the reading frame's gas, which is most of the transaction's.
    let given = U256::from_be_bytes(interp.logs[0].topics[0].0);
    assert!(given > U256::from(16_000_000u64), "{given}");
    // `recordLogs` doesn't see the callback's.
    let record = relayed(CHEATS, hex!("41af2f52"), &[]);
    assert_eq!(answer(&mut interp, &record), (true, Vec::new()));
    assert_eq!(read(&mut interp, STORE, 5), holds(3));
    let recorded = relayed(CHEATS, hex!("191553a4"), &[]);
    let mut none = word_of(n(32));
    none.extend(word_of(n(0)));
    assert_eq!(answer(&mut interp, &recorded), (true, none));
    // After a write, with the old value and the new, by the store hook.
    let other = hex!("33333333");
    let store_hook = handled(hex!("e0c3bdd9"), &[store, selector(other)]);
    assert_eq!(answer(&mut interp, &store_hook), (true, Vec::new()));
    write(&mut interp, STORE, 5, 9);
    let called = callback_input(other, &[store, n(5), n(3), n(9)]);
    assert_eq!(logs(&interp), [(HOOK_HANDLER, called)]);
    // No hook runs inside a callback, the handler's own included.
    let own_load = handled(hex!("37c7cf5e"), &[handler, selector(good)]);
    assert_eq!(answer(&mut interp, &own_load), (true, Vec::new()));
    let own_store = handled(hex!("e0c3bdd9"), &[handler, selector(good)]);
    assert_eq!(answer(&mut interp, &own_store), (true, Vec::new()));
    write(&mut interp, STORE, 5, 9);
    let called = callback_input(other, &[store, n(5), n(9), n(9)]);
    assert_eq!(logs(&interp), [(HOOK_HANDLER, called)]);
    // A callback that fails makes the access revert with its data.
    let failing = handled(hex!("37c7cf5e"), &[store, selector(bad)]);
    assert_eq!(answer(&mut interp, &failing), (true, Vec::new()));
    let called = callback_input(bad, &[store, n(5), n(9)]);
    assert_eq!(
        read(&mut interp, STORE, 5),
        Outcome::Halted(Halt::Revert(called))
    );
    assert_eq!(logs(&interp), []);
    // A mapping hook can't join a store hook.
    let mapping = handled(hex!("12d14123"), &[store, n(1), selector(good)]);
    let refused = ouroboros_evm::cheats::cheatcode_error(
        "cannot register mapping SSTORE hook: raw SSTORE hook already exists for target",
    );
    assert_eq!(answer(&mut interp, &mapping), (false, refused));
}

#[test]
fn a_mapping_hook_calls_back_a_store_at_a_slot_hashed_from_its_root_in_the_transaction() {
    let n = |value: u64| U256::from(value);
    let mapping = U256::from_be_slice(MAPPING.as_slice());
    let good = hex!("11111111");
    let mut selector = [0; 32];
    selector[..4].copy_from_slice(&good);
    let selector = U256::from_be_bytes(selector);
    let mut interp = storing(Semantics::Forge, Vec::new());
    let register = handled(hex!("12d14123"), &[mapping, n(1), selector]);
    assert_eq!(answer(&mut interp, &register), (true, Vec::new()));
    // A hook at another root, which a store at a slot hashed from root 1 doesn't run.
    let mut bad = [0; 32];
    bad[..4].copy_from_slice(&hex!("22222222"));
    let other = handled(hex!("12d14123"), &[mapping, n(0), U256::from_be_bytes(bad)]);
    assert_eq!(answer(&mut interp, &other), (true, Vec::new()));
    let store_hook = handled(hex!("e0c3bdd9"), &[mapping, selector]);
    let refused = ouroboros_evm::cheats::cheatcode_error(
        "cannot register raw SSTORE hook: mapping SSTORE hooks already exist for target",
    );
    assert_eq!(answer(&mut interp, &store_hook), (false, refused));
    let hash = |key: U256, parent: U256| {
        let mut data = key.to_be_bytes::<32>().to_vec();
        data.extend(parent.to_be_bytes::<32>());
        U256::from_be_bytes(keccak256(data).0)
    };
    let slot = hash(n(5), hash(n(4), n(1)));
    let words = |words: &[U256]| {
        let mut input = Vec::new();
        for word in words {
            input.extend(word.to_be_bytes::<32>());
        }
        input
    };
    let store = |interp: &mut Interp<'_, Record>, input: Vec<u8>| {
        let outcome = interp.transact(&Tx {
            input,
            ..call(MAPPING)
        });
        assert_eq!(outcome, Outcome::Halted(Halt::Stop));
        let logs: Vec<_> = interp.logs.iter().map(|log| log.data.clone()).collect();
        logs
    };
    // The root, the keys' offset, the old and new values, and the keys, the root's first.
    let called = callback_input(
        good,
        &[mapping, slot, n(1), n(192), n(0), n(9), n(2), n(4), n(5)],
    );
    assert_eq!(store(&mut interp, words(&[n(4), n(5), n(9)])), [called]);
    // Not at a slot hashed in an earlier transaction.
    let direct = words(&[n(0), n(0), n(7), slot]);
    assert_eq!(store(&mut interp, direct), Vec::<Vec<u8>>::new());
    // Nor at the root itself.
    let root = words(&[n(0), n(0), n(7), n(1)]);
    assert_eq!(store(&mut interp, root), Vec::<Vec<u8>>::new());
}

const PANICKER: Address = address!("0x1300000000000000000000000000000000000013");
const PANIC_RELAY: Address = address!("0x1400000000000000000000000000000000000014");

#[test]
fn panics_below_the_transaction_s_own_frame_are_collected_each_transaction() {
    // Reverts with `Panic(0x11)`, short by as many bytes as its calldata has.
    let panicker = [
        0x63, 0x4e, 0x48, 0x7b, 0x71, 0x60, 0xe0, 0x1b, 0x5f, 0x52, 0x60, 0x11, 0x60, 0x04, 0x52,
        0x36, 0x60, 0x24, 0x03, 0x5f, 0xfd,
    ];
    let mut interp = interp_with(
        &[(PANICKER, &panicker), (PANIC_RELAY, &relay(PANICKER))],
        Config::default(),
    );
    let mut panic = hex!("4e487b71").to_vec();
    panic.extend(word_of(U256::from(0x11)));
    assert_eq!(
        interp.transact(&call(PANICKER)),
        Outcome::Halted(Halt::Revert(panic.clone()))
    );
    assert_eq!(interp.nested_panics, Vec::<U256>::new());
    assert_eq!(
        interp.transact(&call(PANIC_RELAY)),
        Outcome::Halted(Halt::Return(panic.clone()))
    );
    assert_eq!(interp.nested_panics, [U256::from(0x11)]);
    let short = Tx {
        input: vec![0],
        ..call(PANIC_RELAY)
    };
    assert_eq!(
        interp.transact(&short),
        Outcome::Halted(Halt::Return(panic[..35].to_vec()))
    );
    assert_eq!(interp.nested_panics, Vec::<U256>::new());
}

#[test]
fn a_revert_to_a_snapshot_notes_a_ds_test_failure_it_clears() {
    let n = |value: u64| U256::from(value);
    let mut failed = [0u8; 32];
    failed[..6].copy_from_slice(b"failed");
    let failed = U256::from_be_bytes(failed);
    let mut interp = storing(Semantics::Forge, Vec::new());
    let take = relayed(CHEATS, hex!("9cd23835"), &[]);
    assert_eq!(answer(&mut interp, &take), (true, word_of(n(0))));
    let revert = |id: u64| relayed(CHEATS, hex!("c2527405"), &[n(id)]);
    assert_eq!(answer(&mut interp, &revert(0)), (true, word_of(n(1))));
    assert!(!interp.snapshot_failure());
    let cheats = U256::from_be_slice(CHEATS.as_slice());
    let unset = relayed(CHEATS, hex!("70ca10bb"), &[cheats, failed, n(0)]);
    assert_eq!(answer(&mut interp, &unset), (true, Vec::new()));
    assert_eq!(answer(&mut interp, &revert(0)), (true, word_of(n(1))));
    assert!(!interp.snapshot_failure());
    let fail = relayed(CHEATS, hex!("70ca10bb"), &[cheats, failed, n(1)]);
    assert_eq!(answer(&mut interp, &fail), (true, Vec::new()));
    // Not by a revert to a snapshot there isn't.
    assert_eq!(answer(&mut interp, &revert(9)), (true, word_of(n(0))));
    assert!(!interp.snapshot_failure());
    assert_eq!(answer(&mut interp, &revert(0)), (true, word_of(n(1))));
    assert!(interp.snapshot_failure());
    // The flag's account didn't exist at the snapshot.
    assert!(interp.world.accounts.get(&CHEATS).is_none());
    assert_eq!(answer(&mut interp, &revert(0)), (true, word_of(n(1))));
    assert!(interp.snapshot_failure());
}

#[test]
fn between_transactions_a_replay_can_roll_set_balances_and_put_nonces_back() {
    let n = |value: u64| U256::from(value);
    let mut interp = interp_with(
        &[(ouroboros_evm::HISTORY, ouroboros_evm::HISTORY_CODE)],
        Config::default(),
    );
    let history = |interp: &Interp<'_, Record>, block: u64| {
        interp.world.accounts[&ouroboros_evm::HISTORY]
            .storage
            .get(&n(block))
            .copied()
    };
    interp.block.number = n(10);
    // Forward: the hashes of the blocks passed, by default of their number in decimal.
    interp.roll(n(13));
    assert_eq!(interp.block.number, n(13));
    for block in 10..13 {
        let hash = U256::from_be_bytes(keccak256(block.to_string()).0);
        assert_eq!(history(&interp, block), Some(hash), "block {block}");
    }
    assert_eq!(history(&interp, 13), None);
    // Back: nothing.
    interp.roll(n(5));
    assert_eq!(interp.block.number, n(5));
    assert_eq!(history(&interp, 5), None);
    let funded = address!("0x1500000000000000000000000000000000000015");
    interp.set_balance(funded, n(7));
    assert_eq!(interp.world.accounts[&funded].balance, n(7));
    // A create from a sender whose nonce was put back deploys where that nonce says.
    interp.set_nonce(SENDER, 5);
    let create = Tx {
        to: ouroboros_concrete::To::Create,
        ..call(TARGET)
    };
    assert_eq!(
        interp.transact(&create),
        Outcome::Halted(Halt::Return(Vec::new()))
    );
    assert!(interp.world.accounts.contains_key(&SENDER.create(5)));
    assert_eq!(interp.world.accounts[&SENDER].nonce, 6);
}

/// `vm.label` names an address the interpreter lists, as the engine's state does, and a
/// transaction that reverts doesn't take the name back: an invariant run sends from the
/// labelled actors too, whatever their labels' calls did.
#[test]
fn a_label_is_listed_and_kept_through_a_revert() {
    let (named, reverted) = (PRANKED, OTHER);
    let mut interp = cheating_with(Semantics::Engine);
    assert_eq!(
        interp.transact(&label(U256::from_be_slice(named.as_slice()))),
        Outcome::Halted(Halt::Stop)
    );
    let reverting = Tx {
        to: ouroboros_concrete::To::Call(REVERTER),
        ..label(U256::from_be_slice(reverted.as_slice()))
    };
    assert_eq!(
        interp.transact(&reverting),
        Outcome::Halted(Halt::Revert(Vec::new()))
    );
    let mut expected = [named, reverted];
    expected.sort();
    assert_eq!(interp.labels().collect::<Vec<_>>(), expected);
}

#[test]
fn resuming_carried_cheat_state_undoes_the_pranks_and_labels_made_since() {
    let pranked = U256::from_be_slice(PRANKED.as_slice());
    let target = U256::from_be_slice(TARGET.as_slice());
    let mut interp = cheating();
    let before = interp.carried();
    assert_eq!(
        interp.transact(&cheat_call(hex!("06447d56"), &[pranked])),
        Outcome::Halted(Halt::Stop)
    );
    assert_eq!(
        interp.transact(&label(pranked)),
        Outcome::Halted(Halt::Stop)
    );
    let pranking = interp.carried();
    interp.resume(before);
    assert_eq!(interp.labels().count(), 0);
    interp.transact(&label(target));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [target, target]);
    // And forward again: the prank `startPrank` made applies once more.
    interp.resume(pranking);
    interp.transact(&label(target));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [pranked, pranked]);
    let mut labelled = [PRANKED, TARGET];
    labelled.sort();
    assert_eq!(interp.labels().collect::<Vec<_>>(), labelled);
}

#[test]
fn a_tree_state_brings_back_the_pranks_in_force_there() {
    let pranked = U256::from_be_slice(PRANKED.as_slice());
    let target = U256::from_be_slice(TARGET.as_slice());
    let mut interp = cheating();
    let mut tree = ouroboros_concrete::Tree::new(&interp);
    interp.transact(&cheat_call(hex!("06447d56"), &[pranked]));
    let pranking = tree.keep(&interp);
    // A call from the root runs unpranked, and one discarded leaves the prank in force.
    tree.load(&mut interp, ouroboros_concrete::State::ROOT);
    interp.transact(&label(target));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [target, target]);
    tree.discard(&mut interp);
    tree.load(&mut interp, pranking);
    interp.transact(&label(target));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [pranked, pranked]);
    tree.discard(&mut interp);
    // `stopPrank` ends it, and discarding that call puts it back.
    interp.transact(&cheat_call(hex!("90c5013b"), &[]));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [target, target]);
    tree.discard(&mut interp);
    interp.transact(&label(target));
    assert_eq!([slot(&interp, 1), slot(&interp, 2)], [pranked, pranked]);
}

/// The delegation cheats sign on any fork, but attach only from Prague on: before it, forge
/// refuses with its message and writes no code.
#[test]
fn a_delegation_attaches_only_from_prague_on() {
    let implementation = U256::from_be_slice(TARGET.as_slice());
    let key = U256::from_be_bytes(hex!(
        "59c6995e998f97a5a0044966f0945389dc9e86dae88c7a8412f4603b6b78690d"
    ));
    let alice = address!("0x70997970C51812dc3A010C7d01b50e0d17dc79C8");
    let sign = relayed(CHEATS, hex!("5b593c7b"), &[implementation, key]);
    let sign_and_attach = relayed(CHEATS, hex!("c7fa7288"), &[implementation, key]);
    for hardfork in [Hardfork::Cancun, Hardfork::Prague] {
        let config = Config {
            cheatcodes: true,
            hardfork,
            ..Config::default()
        };
        let mut interp = interp_with(&[(CHEATS_RELAY, &relay(CHEATS))], config);
        let (signed, data) = answer(&mut interp, &sign);
        assert!(signed && data.len() == 5 * 32, "{hardfork:?}");
        let attached = answer(&mut interp, &sign_and_attach);
        let code = interp
            .world
            .accounts
            .get(&alice)
            .map(|account| account.code.bytes().to_vec());
        if hardfork >= Hardfork::Prague {
            assert!(attached.0, "{attached:?}");
            assert_eq!(code, Some(ouroboros_evm::cheats::delegation_code(TARGET)));
        } else {
            // forge 1.9.0's words (`script.rs`, `write_delegation`).
            let message = "vm.signAndAttachDelegation: delegations are not supported before \
                           the Prague hard fork; see EIP-7702: \
                           https://eips.ethereum.org/EIPS/eip-7702";
            assert_eq!(
                attached,
                (false, ouroboros_evm::cheats::cheatcode_error(message))
            );
            assert!(code.as_ref().is_none_or(Vec::is_empty), "{code:?}");
        }
    }
}

/// `blobhashes` and `getBlobhashes` refuse before Cancun with forge's message, and from it on
/// set and read the hashes.
#[test]
fn blob_hash_cheats_refuse_before_cancun() {
    let n = |value: u64| U256::from(value);
    let set = relayed(CHEATS, hex!("129de7eb"), &[n(32), n(1), n(0xb1)]);
    let get = relayed(CHEATS, hex!("f56ff18b"), &[]);
    for hardfork in [Hardfork::Shanghai, Hardfork::Cancun] {
        let config = Config {
            cheatcodes: true,
            hardfork,
            ..Config::default()
        };
        let mut interp = interp_with(&[(CHEATS_RELAY, &relay(CHEATS))], config);
        let (set, get) = (answer(&mut interp, &set), answer(&mut interp, &get));
        if hardfork >= Hardfork::Cancun {
            assert_eq!(set, (true, Vec::new()));
            let words = [n(32), n(1), n(0xb1)];
            let encoded = words.iter().flat_map(U256::to_be_bytes::<32>).collect();
            assert_eq!(get, (true, encoded));
        } else {
            // forge 1.10.1's words (`evm.rs`).
            for (name, refused) in [("blobhashes", set), ("getBlobhashes", get)] {
                let message = format!(
                    "vm.{name}: `{name}` is not supported before the Cancun hard fork; see \
                     EIP-4844: https://eips.ethereum.org/EIPS/eip-4844"
                );
                assert_eq!(
                    refused,
                    (false, ouroboros_evm::cheats::cheatcode_error(&message))
                );
            }
        }
    }
}
