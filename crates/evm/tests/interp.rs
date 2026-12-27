//! Decoding and the exact outcome of each kind of halt and stuck path. The comparison
//! with evm2 (`vs_evm2.rs`) can't check these where it merges them, nor anything symbolic.

#![allow(
    clippy::panic,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::collections::BTreeMap;

use alloy_primitives::{Address, B256, U256, address};
use ouroboros_branch::Budget;
use ouroboros_evm::ReturnData;
use ouroboros_evm::{
    Access, Account, Branch, Byte, Calldata, Comparison, Config, Created, Env, Exploration, Halt,
    Hardfork, InitialStorage, Input, MAX_BASE_ENTRIES, MemSize, Opcode, Outcome, Path, Pc, Program,
    Slot, Stuck, StuckReason, Word, explore,
};
use ouroboros_expr::{ExprPool, Value, eval};

fn concrete(bytes: &[u8]) -> Vec<Byte> {
    bytes.iter().copied().map(Byte::Concrete).collect()
}

/// Return data that must be concrete, as a word.
fn word_of(data: &[Byte]) -> U256 {
    let mut bytes = Vec::with_capacity(data.len());
    for byte in data {
        let Some(byte) = byte.concrete() else {
            panic!("expected concrete return data, got {data:?}");
        };
        bytes.push(byte);
    }
    U256::from_be_slice(&bytes)
}

/// Every input concrete, with empty calldata and storage.
fn concrete_env() -> Env {
    Env {
        caller: Input::Concrete(Address::repeat_byte(0xca)),
        origin: Input::Concrete(Address::repeat_byte(0x0e)),
        callvalue: Input::Concrete(U256::ZERO),
        calldata: Calldata::Concrete(Vec::new()),
        coinbase: Input::Concrete(Address::ZERO),
        timestamp: Input::Concrete(U256::from(1u8)),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::from(100u8)),
        ..Env::default()
    }
}

/// The one path through `code`, which must not fork.
fn single(exploration: Exploration) -> Path {
    let [path] = <[Path; 1]>::try_from(exploration.paths).unwrap_or_else(|paths| {
        panic!("expected one path, got {paths:?}");
    });
    path
}

fn outcome_with(code: &[u8], config: &Config) -> Outcome {
    single(explore(
        &mut ExprPool::new(),
        &Program::decode(code),
        &concrete_env(),
        config,
    ))
    .outcome
}

fn outcome(code: &[u8]) -> Outcome {
    outcome_with(code, &Config::default())
}

fn halted(code: &[u8]) -> Halt {
    match outcome(code) {
        Outcome::Halted(halt) => halt,
        Outcome::Stuck(stuck) => panic!("expected a halt, got {stuck:?}"),
        other @ (Outcome::AssertionFailed { pc: _ } | Outcome::AssumedAway) => {
            panic!("expected a halt, got {other:?}")
        }
    }
}

/// `code` followed by returning the word it leaves on top of the stack.
fn returned_word(code: &[u8]) -> U256 {
    let mut code = code.to_vec();
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend_from_slice(&[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    match halted(&code) {
        Halt::Return(ReturnData::Bytes(data)) => word_of(&data),
        other @ (Halt::Stop
        | Halt::Return(ReturnData::Returned(_))
        | Halt::Revert(_)
        | Halt::InvalidOpcode(_)
        | Halt::InvalidJump
        | Halt::StackUnderflow
        | Halt::StackOverflow
        | Halt::MemoryLimit
        | Halt::StateChangeInStaticCall
        | Halt::ReturnDataOutOfBounds
        | Halt::InitCodeSizeLimit
        | Halt::InvalidDeployedCode
        | Halt::CreateCollision) => panic!("expected a return, got {other:?}"),
    }
}

#[test]
fn push_data_is_read_and_skipped() {
    let program = Program::decode(&[0x61, 0x12, 0x34, 0x5f, 0x00]);
    let ops: Vec<(usize, Opcode)> = program
        .instrs()
        .iter()
        .map(|instr| (instr.pc.get(), instr.op.clone()))
        .collect();
    assert_eq!(
        ops,
        vec![
            (
                0,
                Opcode::Push {
                    size: 2,
                    value: U256::from(0x1234u16)
                }
            ),
            (
                3,
                Opcode::Push {
                    size: 0,
                    value: U256::ZERO
                }
            ),
            (4, Opcode::Stop),
        ]
    );
}

#[test]
fn dup_swap_and_log_carry_their_operand() {
    let ops: Vec<Opcode> = Program::decode(&[0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xa4])
        .instrs()
        .iter()
        .map(|instr| instr.op.clone())
        .collect();
    let depth = |op: &Opcode| {
        let (Opcode::Dup(depth) | Opcode::Swap(depth)) = op else {
            panic!("expected DUP or SWAP, got {op:?}");
        };
        depth.get()
    };
    let depths: Vec<usize> = ops[..4].iter().map(depth).collect();
    assert_eq!(depths, [1, 16, 1, 16]);
    assert_eq!(ops[0], Program::decode(&[0x80]).instrs()[0].op);
    assert_ne!(ops[0], ops[2], "DUP1 and SWAP1 differ");
    assert_eq!(ops[4], Opcode::Log { topics: 0 });
    assert_eq!(ops[5], Opcode::Log { topics: 4 });
}

#[test]
fn truncated_push_data_reads_as_zeros_on_the_right() {
    let program = Program::decode(&[0x62, 0xaa]);
    assert_eq!(
        program.instrs()[0].op,
        Opcode::Push {
            size: 3,
            value: U256::from(0xaa_0000u32)
        }
    );
    assert_eq!(program.instrs().len(), 1);
}

#[test]
fn a_jumpdest_byte_inside_push_data_is_not_a_destination() {
    // PUSH1 0x5b JUMPDEST
    let program = Program::decode(&[0x60, 0x5b, 0x5b]);
    assert_eq!(program.jump_dest(U256::from(1u8)), None);
    assert_eq!(program.jump_dest(U256::from(2u8)), Some(1));
    // PUSH1 1 JUMP: into the push data.
    assert_eq!(halted(&[0x60, 0x01, 0x56, 0x5b]), Halt::InvalidJump);
}

#[test]
fn only_jumpdests_inside_the_code_are_destinations() {
    // JUMPDEST STOP JUMPDEST
    let program = Program::decode(&[0x5b, 0x00, 0x5b]);
    assert_eq!(program.jump_dest(U256::ZERO), Some(0));
    assert_eq!(program.jump_dest(U256::from(1u8)), None);
    assert_eq!(program.jump_dest(U256::from(2u8)), Some(2));
    assert_eq!(program.jump_dest(U256::from(3u8)), None);
    assert_eq!(program.jump_dest(U256::MAX), None);
    assert_eq!(Program::decode(&[]).jump_dest(U256::ZERO), None);
}

#[test]
fn a_jumpdest_after_an_undetermined_byte_is_not_a_destination() {
    let mut pool = ExprPool::new();
    let byte = pool.fresh_var(
        "b",
        ouroboros_expr::Sort::BitVec(ouroboros_expr::Width::BYTE),
    );
    // JUMPDEST <symbolic> JUMPDEST: whether the second 0x5b starts an instruction depends
    // on the symbolic byte.
    let program = Program::from_bytes(&[
        Byte::Concrete(0x5b),
        Byte::Symbolic(byte),
        Byte::Concrete(0x5b),
    ]);
    assert_eq!(program.jump_dest(U256::ZERO), Some(0));
    assert_eq!(program.jump_dest(U256::from(2u8)), None);
}

#[test]
fn jump_targets_must_be_jumpdests() {
    // PUSH1 4 JUMP INVALID JUMPDEST STOP
    assert_eq!(halted(&[0x60, 0x04, 0x56, 0xfe, 0x5b, 0x00]), Halt::Stop);
    // PUSH1 3 JUMP INVALID (offset 3 is INVALID, not a JUMPDEST)
    assert_eq!(halted(&[0x60, 0x03, 0x56, 0xfe]), Halt::InvalidJump);
    // A target beyond any code.
    let mut far = vec![0x7f];
    far.extend_from_slice(&U256::MAX.to_be_bytes::<32>());
    far.push(0x56);
    assert_eq!(halted(&far), Halt::InvalidJump);
}

#[test]
fn a_jumpi_not_taken_ignores_its_target() {
    // PUSH0 PUSH1 0xff JUMPI STOP: condition 0, target invalid.
    assert_eq!(halted(&[0x5f, 0x60, 0xff, 0x57, 0x00]), Halt::Stop);
    // PUSH1 1 PUSH1 0xff JUMPI: taken, so the target is checked.
    assert_eq!(halted(&[0x60, 0x01, 0x60, 0xff, 0x57]), Halt::InvalidJump);
    // PUSH1 1 PUSH1 6 JUMPI INVALID JUMPDEST STOP
    assert_eq!(
        halted(&[0x60, 0x01, 0x60, 0x06, 0x57, 0xfe, 0x5b, 0x00]),
        Halt::Stop
    );
}

#[test]
fn undefined_bytes_and_invalid_halt_with_their_byte() {
    assert_eq!(halted(&[0x0c]), Halt::InvalidOpcode(0x0c));
    assert_eq!(halted(&[0xfe]), Halt::InvalidOpcode(0xfe));
    assert_eq!(
        Program::decode(&[0xef]).instrs()[0].op,
        Opcode::Unknown(0xef)
    );
}

#[test]
fn running_past_the_end_stops() {
    assert_eq!(halted(&[]), Halt::Stop);
    assert_eq!(halted(&[0x5f]), Halt::Stop);
}

#[test]
fn return_and_revert_carry_memory() {
    // PUSH1 0xab PUSH0 MSTORE8 PUSH1 2 PUSH0 RETURN
    let code = [0x60, 0xab, 0x5f, 0x53, 0x60, 0x02, 0x5f];
    let mut ret = code.to_vec();
    ret.push(0xf3);
    let mut rev = code.to_vec();
    rev.push(0xfd);
    assert_eq!(halted(&ret), Halt::Return(concrete(&[0xab, 0x00]).into()));
    assert_eq!(halted(&rev), Halt::Revert(concrete(&[0xab, 0x00]).into()));
}

#[test]
fn operands_are_taken_in_stack_order() {
    // PUSH1 3 PUSH1 10 SUB: 10 - 3.
    assert_eq!(
        returned_word(&[0x60, 0x03, 0x60, 0x0a, 0x03]),
        U256::from(7u8)
    );
    // PUSH1 3 PUSH1 10 LT: 10 < 3 is false; GT is true.
    assert_eq!(returned_word(&[0x60, 0x03, 0x60, 0x0a, 0x10]), U256::ZERO);
    assert_eq!(
        returned_word(&[0x60, 0x03, 0x60, 0x0a, 0x11]),
        U256::from(1u8)
    );
    // PUSH1 1 PUSH0 SUB is -1; PUSH0 SLT: -1 < 0; SGT is the reverse.
    let minus_one = [0x60, 0x01, 0x5f, 0x03];
    let mut slt = vec![0x5f];
    slt.extend_from_slice(&minus_one);
    let mut sgt = slt.clone();
    slt.push(0x12);
    sgt.push(0x13);
    assert_eq!(returned_word(&slt), U256::from(1u8));
    assert_eq!(returned_word(&sgt), U256::ZERO);
    // PUSH1 2 PUSH1 3 PUSH1 4 ADDMOD: (4 + 3) % 2; MULMOD: (4 * 3) % 5.
    assert_eq!(
        returned_word(&[0x60, 0x02, 0x60, 0x03, 0x60, 0x04, 0x08]),
        U256::from(1u8)
    );
    assert_eq!(
        returned_word(&[0x60, 0x05, 0x60, 0x03, 0x60, 0x04, 0x09]),
        U256::from(2u8)
    );
}

#[test]
fn dup_and_swap_reach_the_right_depth() {
    // PUSH1 1 PUSH1 2 PUSH1 3 DUP3: copies 1.
    assert_eq!(
        returned_word(&[0x60, 0x01, 0x60, 0x02, 0x60, 0x03, 0x82]),
        U256::from(1u8)
    );
    // PUSH1 1 PUSH1 2 PUSH1 3 SWAP2: 1 comes to the top, 3 goes down.
    assert_eq!(
        returned_word(&[0x60, 0x01, 0x60, 0x02, 0x60, 0x03, 0x91]),
        U256::from(1u8)
    );
    // ... SWAP2 POP POP: 3 is now at the bottom.
    assert_eq!(
        returned_word(&[0x60, 0x01, 0x60, 0x02, 0x60, 0x03, 0x91, 0x50, 0x50]),
        U256::from(3u8)
    );
}

#[test]
fn too_few_items_underflow() {
    assert_eq!(halted(&[0x01]), Halt::StackUnderflow);
    assert_eq!(halted(&[0x5f, 0x01]), Halt::StackUnderflow);
    assert_eq!(halted(&[0x50]), Halt::StackUnderflow);
    // PUSH0 DUP2, PUSH0 SWAP1: each needs one more item.
    assert_eq!(halted(&[0x5f, 0x81]), Halt::StackUnderflow);
    assert_eq!(halted(&[0x5f, 0x90]), Halt::StackUnderflow);
    assert_eq!(halted(&[0x5f, 0x5f, 0x90, 0x00]), Halt::Stop);
}

#[test]
fn too_few_items_underflow_before_memory_is_sized() {
    // PUSH0 CALLDATALOAD MSTORE, and a STATICCALL to ecrecover with its input past the memory
    // cap and no output operands: evm2 checks the stack first.
    for code in [
        vec![0x5f, 0x35, 0x52],
        vec![
            0x60, 0x01, 0x64, 0xff, 0xff, 0xff, 0xff, 0xff, 0x60, 0x01, 0x5f, 0xfa,
        ],
    ] {
        let exploration = explore(
            &mut ExprPool::new(),
            &Program::decode(&code),
            &Env::default(),
            &Config::default(),
        );
        assert_eq!(
            outcomes(exploration),
            [Outcome::Halted(Halt::StackUnderflow)],
            "{code:x?}"
        );
    }
}

#[test]
fn the_stack_holds_1024_items() {
    let full = vec![0x5f; 1024];
    assert_eq!(halted(&full), Halt::Stop);
    let mut over = full.clone();
    over.push(0x5f);
    assert_eq!(halted(&over), Halt::StackOverflow);
    let mut dup = full;
    dup.push(0x80);
    assert_eq!(halted(&dup), Halt::StackOverflow);
}

#[test]
fn memory_grows_in_words_and_reads_zeros() {
    // PUSH1 33 MLOAD POP MSIZE: reading 33..65 grows memory to 96 bytes.
    assert_eq!(
        returned_word(&[0x60, 0x21, 0x51, 0x50, 0x59]),
        U256::from(96u8)
    );
    // PUSH1 1 PUSH0 MSTORE8 PUSH0 MLOAD: the byte is the word's top byte.
    assert_eq!(
        returned_word(&[0x60, 0x01, 0x5f, 0x53, 0x5f, 0x51]),
        U256::from(1u8) << 248
    );
}

#[test]
fn mcopy_handles_overlap() {
    // Bytes 0..4 = 01 02 03 04, then MCOPY(dst 1, src 0, len 3) gives 01 01 02 03.
    let mut code = Vec::new();
    for (i, byte) in [1u8, 2, 3, 4].into_iter().enumerate() {
        code.extend_from_slice(&[0x60, byte, 0x60, u8::try_from(i).unwrap(), 0x53]);
    }
    // PUSH1 3 PUSH0 PUSH1 1 MCOPY PUSH1 4 PUSH0 RETURN
    code.extend_from_slice(&[0x60, 0x03, 0x5f, 0x60, 0x01, 0x5e, 0x60, 0x04, 0x5f, 0xf3]);
    assert_eq!(halted(&code), Halt::Return(concrete(&[1, 1, 2, 3]).into()));
}

#[test]
fn a_zero_size_access_touches_no_memory() {
    // PUSH0 PUSH32 MAX RETURN: size 0 at a huge offset returns nothing.
    let mut code = vec![0x5f, 0x7f];
    code.extend_from_slice(&U256::MAX.to_be_bytes::<32>());
    code.push(0xf3);
    assert_eq!(halted(&code), Halt::Return(ReturnData::empty()));
    // PUSH0 PUSH0 PUSH32 MAX MCOPY MSIZE: still no memory.
    let mut code = vec![0x5f, 0x5f, 0x7f];
    code.extend_from_slice(&U256::MAX.to_be_bytes::<32>());
    code.extend_from_slice(&[0x5e, 0x59]);
    assert_eq!(returned_word(&code), U256::ZERO);
}

#[test]
fn memory_past_the_limit_halts() {
    let config = Config {
        memory_limit: MemSize::new(64),
        ..Config::default()
    };
    // PUSH1 32 MLOAD: memory up to 64, at the limit.
    assert_eq!(
        outcome_with(&[0x60, 0x20, 0x51, 0x00], &config),
        Outcome::Halted(Halt::Stop)
    );
    // PUSH1 33 MLOAD: memory up to 96.
    assert_eq!(
        outcome_with(&[0x60, 0x21, 0x51, 0x00], &config),
        Outcome::Halted(Halt::MemoryLimit)
    );
    // PUSH32 MAX MLOAD: the end overflows.
    let mut code = vec![0x7f];
    code.extend_from_slice(&U256::MAX.to_be_bytes::<32>());
    code.push(0x51);
    assert_eq!(halted(&code), Halt::MemoryLimit);
    // An offset beyond usize.
    let mut code = vec![0x5f, 0x7f];
    code.extend_from_slice(&(U256::from(1u8) << 200usize).to_be_bytes::<32>());
    code.push(0x53);
    assert_eq!(halted(&code), Halt::MemoryLimit);
}

#[test]
fn a_loop_that_never_exits_hits_the_step_limit() {
    let config = Config {
        step_limit: 100,
        ..Config::default()
    };
    // JUMPDEST PUSH0 JUMP: after 100 steps the next instruction is the 100 % 3 = 1st.
    let code = [0x5b, 0x5f, 0x56];
    assert_eq!(
        outcome_with(&code, &config),
        Outcome::Stuck(Stuck {
            pc: pc_of(&code, 1),
            reason: StuckReason::StepLimit,
        })
    );
    // A limit of 3 lets exactly 3 instructions run.
    let config = Config {
        step_limit: 3,
        ..Config::default()
    };
    assert_eq!(
        outcome_with(&[0x5f, 0x5f, 0x00], &config),
        Outcome::Halted(Halt::Stop)
    );
    assert_eq!(
        outcome_with(&[0x5f, 0x5f, 0x5f, 0x00], &config),
        Outcome::Stuck(Stuck {
            pc: pc_of(&[0x5f, 0x5f, 0x5f, 0x00], 3),
            reason: StuckReason::StepLimit,
        })
    );
}

#[test]
fn pc_pushes_its_own_offset() {
    // PUSH2 0 0 PC: PC is at offset 3.
    assert_eq!(returned_word(&[0x61, 0x00, 0x00, 0x58]), U256::from(3u8));
}

#[test]
fn selfdestruct_ends_the_frame_as_stop_does() {
    // PUSH0 SELFDESTRUCT
    assert_eq!(halted(&[0x5f, 0xff]), Halt::Stop);
}

fn pc_of(code: &[u8], index: usize) -> Pc {
    Program::decode(code).instrs()[index].pc
}

#[test]
fn gas_is_a_fresh_symbol_each_time() {
    let mut pool = ExprPool::new();
    // GAS GAS EQ PUSH1 6 JUMPI JUMPDEST: two GAS reads differ, so EQ stays symbolic and
    // the JUMPI forks.
    let code = [0x5a, 0x5a, 0x14, 0x60, 0x06, 0x57, 0x5b];
    let exploration = explore(
        &mut pool,
        &Program::decode(&code),
        &concrete_env(),
        &Config::default(),
    );
    assert_eq!(exploration.paths.len(), 2);
    assert!(!pool.is_empty());
}

#[test]
fn a_symbolic_jump_target_splits_into_the_destinations() {
    // A jump table: CALLVALUE PUSH1 3 SWAP1 MOD PUSH1 9 MUL PUSH1 12 ADD JUMP, then at 12,
    // 21 and 30 a block returning its index: JUMPDEST PUSH1 i PUSH0 MSTORE PUSH1 32 PUSH0
    // RETURN.
    let mut code = vec![
        0x34, 0x60, 0x03, 0x90, 0x06, 0x60, 0x09, 0x02, 0x60, 0x0c, 0x01, 0x56,
    ];
    for index in 0..3u8 {
        code.extend_from_slice(&[0x5b, 0x60, index, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    }
    let mut returned: Vec<U256> = outcomes(explore_in(&code, &Env::default()))
        .into_iter()
        .filter_map(|outcome| match outcome {
            Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => Some(word_of(&data)),
            Outcome::Halted(Halt::InvalidJump) => None,
            other @ (Outcome::Halted(_)
            | Outcome::Stuck(_)
            | Outcome::AssertionFailed { pc: _ }
            | Outcome::AssumedAway) => panic!("{other:?}"),
        })
        .collect();
    returned.sort();
    assert_eq!(returned, [U256::ZERO, U256::from(1u8), U256::from(2u8)]);
    // GAS JUMP: no JUMPDEST at all, so only the invalid jump is left.
    assert_eq!(halted(&[0x5a, 0x56]), Halt::InvalidJump);
    // PUSH1 1 GAS JUMPI JUMPDEST STOP: taken with a symbolic target, which may be 4, the
    // JUMPDEST, or no destination.
    assert_eq!(
        outcomes(explore_in(
            &[0x60, 0x01, 0x5a, 0x57, 0x5b, 0x00],
            &concrete_env()
        )),
        [
            Outcome::Halted(Halt::InvalidJump),
            Outcome::Halted(Halt::Stop)
        ]
    );
}

#[test]
fn symbolic_values_stop_where_they_must_be_concrete() {
    // PUSH0 GAS JUMPI STOP: not taken, so the target doesn't matter.
    assert_eq!(halted(&[0x5f, 0x5a, 0x57, 0x00]), Halt::Stop);
    // GAS PUSH0 RETURN: a symbolic size forks on the memory limit, and within it the
    // return data is the memory it is in, when the size splits into no values.
    let code = [0x5a, 0x5f, 0xf3];
    let ends = outcomes(explore_with(&code, &concrete_env(), &unsplit()));
    assert!(
        matches!(
            ends.as_slice(),
            [
                Outcome::Halted(Halt::MemoryLimit),
                Outcome::Halted(Halt::Return(ReturnData::Returned(_))),
            ]
        ),
        "{ends:?}"
    );
    // PUSH0 GAS RETURN: size 0, so the symbolic offset doesn't matter.
    assert_eq!(
        halted(&[0x5f, 0x5a, 0xf3]),
        Halt::Return(ReturnData::empty())
    );
}

#[test]
fn symbolic_arithmetic_folds_back_to_concrete() {
    // GAS PUSH0 MUL: x * 0 folds to 0, so the JUMPI isn't taken.
    assert_eq!(
        halted(&[0x5a, 0x5f, 0x02, 0x60, 0xff, 0x57, 0x00]),
        Halt::Stop
    );
    // GAS DUP1 EQ: x == x folds to 1, so the JUMPI is taken to the JUMPDEST.
    assert_eq!(
        halted(&[0x5a, 0x80, 0x14, 0x60, 0x07, 0x57, 0xfe, 0x5b, 0x00]),
        Halt::Stop
    );
}

#[test]
fn gas_reads_stay_distinct_across_runs_on_one_pool() {
    let mut pool = ExprPool::new();
    // GAS POP
    let program = Program::decode(&[0x5a, 0x50]);
    for _ in 0..2 {
        assert_eq!(
            single(explore(
                &mut pool,
                &program,
                &concrete_env(),
                &Config::default()
            ))
            .outcome,
            Outcome::Halted(Halt::Stop)
        );
    }
    // Two variables: a shared name would have made both runs read one.
    assert_eq!(pool.len(), 2);
}

#[test]
fn a_store_past_the_memory_limit_halts_whatever_its_value() {
    // GAS PUSH32 MAX MSTORE, and the same with MSTORE8.
    for op in [0x52, 0x53] {
        let mut code = vec![0x5a, 0x7f];
        code.extend_from_slice(&U256::MAX.to_be_bytes::<32>());
        code.push(op);
        assert_eq!(halted(&code), Halt::MemoryLimit, "opcode {op:#04x}");
    }
}

fn explore_in(code: &[u8], env: &Env) -> Exploration {
    explore_with(code, env, &Config::default())
}

fn explore_with(code: &[u8], env: &Env, config: &Config) -> Exploration {
    explore(&mut ExprPool::new(), &Program::decode(code), env, config)
}

/// A symbolic size that must be concrete is split into no values, so its path is stuck.
fn unsplit() -> Config {
    Config {
        size_values: 0,
        ..Config::default()
    }
}

fn outcomes(exploration: Exploration) -> Vec<Outcome> {
    exploration
        .paths
        .into_iter()
        .map(|path| path.outcome)
        .collect()
}

fn path_in(code: &[u8], env: &Env) -> Path {
    single(explore_in(code, env))
}

/// `code` run in `env`, then returning the word it leaves on top of the stack.
fn returned_word_in(code: &[u8], env: &Env) -> U256 {
    let mut code = code.to_vec();
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend_from_slice(&[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    match path_in(&code, env).outcome {
        Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => word_of(&data),
        other @ (Outcome::Halted(_)
        | Outcome::Stuck(_)
        | Outcome::AssertionFailed { pc: _ }
        | Outcome::AssumedAway) => {
            panic!("expected a return, got {other:?}")
        }
    }
}

#[test]
fn environment_opcodes_push_the_environment() {
    let env = Env {
        address: Address::repeat_byte(0xaa),
        caller: Input::Concrete(Address::repeat_byte(0xca)),
        origin: Input::Concrete(Address::repeat_byte(0x0e)),
        callvalue: Input::Concrete(U256::from(5u8)),
        calldata: Calldata::Concrete(vec![1, 2, 3]),
        gasprice: U256::from(7u8),
        coinbase: Input::Concrete(Address::repeat_byte(0xcb)),
        timestamp: Input::Concrete(U256::from(11u8)),
        number: U256::from(13u8),
        prevrandao: U256::from(17u8),
        gaslimit: U256::from(19u8),
        chainid: U256::from(23u8),
        basefee: U256::from(29u8),
        blobbasefee: U256::from(31u8),
        storage: InitialStorage::Symbolic,
        balance: Input::Concrete(U256::from(37u8)),
        nonce: 1,
        accounts: BTreeMap::new(),
    };
    let address = |byte: u8| U256::from_be_slice(Address::repeat_byte(byte).as_slice());
    let cases = [
        (0x30, address(0xaa)),
        (0x32, address(0x0e)),
        (0x33, address(0xca)),
        (0x34, U256::from(5u8)),
        (0x36, U256::from(3u8)),
        (0x3a, U256::from(7u8)),
        (0x41, address(0xcb)),
        (0x42, U256::from(11u8)),
        (0x43, U256::from(13u8)),
        (0x44, U256::from(17u8)),
        (0x45, U256::from(19u8)),
        (0x46, U256::from(23u8)),
        (0x48, U256::from(29u8)),
        (0x4a, U256::from(31u8)),
        (0x47, U256::from(37u8)),
    ];
    for (op, expected) in cases {
        assert_eq!(returned_word_in(&[op], &env), expected, "opcode {op:#04x}");
    }
}

#[test]
fn concrete_inputs_add_no_constraints() {
    // CALLDATASIZE CALLER POP POP STOP
    let path = path_in(&[0x36, 0x33, 0x50, 0x50, 0x00], &concrete_env());
    assert_eq!(path.outcome, Outcome::Halted(Halt::Stop));
    assert_eq!(path.state.constraints().len(), 0);
}

#[test]
fn blobhash_reads_zero() {
    // PUSH0 BLOBHASH
    assert_eq!(returned_word_in(&[0x5f, 0x49], &concrete_env()), U256::ZERO);
}

#[test]
fn calldata_reads_zeros_past_its_end() {
    let env = Env {
        calldata: Calldata::Concrete((1..=40).collect()),
        ..concrete_env()
    };
    let load = |offset: &[u8]| {
        let mut code = vec![0x7f];
        let mut word = [0u8; 32];
        word[32 - offset.len()..].copy_from_slice(offset);
        code.extend_from_slice(&word);
        code.push(0x35);
        returned_word_in(&code, &env)
    };
    let expected: Vec<u8> = (1..=32).collect();
    assert_eq!(load(&[0]), U256::from_be_slice(&expected));
    let mut expected = [0u8; 32];
    expected[..12].copy_from_slice(&(29..=40).collect::<Vec<u8>>());
    assert_eq!(load(&[28]), U256::from_be_bytes(expected));
    assert_eq!(load(&[40]), U256::ZERO);
    assert_eq!(load(&[0xff; 32]), U256::ZERO);
}

#[test]
fn copies_pad_with_zeros() {
    let env = Env {
        calldata: Calldata::Concrete(vec![0xc1, 0xc2, 0xc3]),
        ..concrete_env()
    };
    // PUSH1 4 PUSH1 1 PUSH0 CALLDATACOPY PUSH0 MLOAD
    let word = returned_word_in(&[0x60, 0x04, 0x60, 0x01, 0x5f, 0x37, 0x5f, 0x51], &env);
    let mut expected = [0u8; 32];
    expected[..2].copy_from_slice(&[0xc2, 0xc3]);
    assert_eq!(word, U256::from_be_bytes(expected));

    // PUSH1 4 PUSH1 3 PUSH0 CODECOPY PUSH0 MLOAD, then the return sequence: the copied
    // bytes are the copy's own CODECOPY PUSH0 MLOAD PUSH0.
    let word = returned_word_in(&[0x60, 0x04, 0x60, 0x05, 0x5f, 0x39, 0x5f, 0x51], &env);
    let mut expected = [0u8; 32];
    expected[..4].copy_from_slice(&[0x39, 0x5f, 0x51, 0x5f]);
    assert_eq!(word, U256::from_be_bytes(expected));
}

#[test]
fn codesize_is_the_length_of_the_code() {
    // CODESIZE, then the 6-byte return sequence.
    assert_eq!(returned_word_in(&[0x38], &concrete_env()), U256::from(7u8));
}

#[test]
fn a_codecopy_past_the_end_reads_zeros() {
    // PUSH1 32 PUSH2 0xffff PUSH0 CODECOPY PUSH0 MLOAD
    let code = [0x60, 0x20, 0x61, 0xff, 0xff, 0x5f, 0x39, 0x5f, 0x51];
    assert_eq!(returned_word_in(&code, &concrete_env()), U256::ZERO);
}

#[test]
fn defaults_leave_the_transaction_symbolic() {
    let path = path_in(&[0x00], &Env::default());
    assert_eq!(path.state.constraints().len(), 1, "the calldata size bound");
    // CALLER, ORIGIN, CALLVALUE, CALLDATASIZE, COINBASE, TIMESTAMP, and a word of calldata.
    for input in [
        &[0x33][..],
        &[0x32],
        &[0x34],
        &[0x36],
        &[0x41],
        &[0x42],
        &[0x5f, 0x35],
    ] {
        // <input> PUSH1 <dest> JUMPI JUMPDEST
        let mut code = input.to_vec();
        let dest = u8::try_from(code.len() + 3).unwrap();
        code.extend_from_slice(&[0x60, dest, 0x57, 0x5b]);
        let exploration = explore_in(&code, &Env::default());
        assert_eq!(exploration.paths.len(), 2, "input {input:02x?}");
    }
}

#[test]
fn default_block_values_are_foundrys() {
    let env = Env::default();
    let foundry_test_contract =
        U256::from_be_slice(address!("0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496").as_slice());
    let cases = [
        (0x30, foundry_test_contract),
        (0x3a, U256::ZERO),
        (0x43, U256::from(1u8)),
        (0x44, U256::ZERO),
        (0x45, U256::from(i64::MAX)),
        (0x46, U256::from(31337u16)),
        (0x48, U256::ZERO),
        (0x4a, U256::from(1u8)),
    ];
    for (op, expected) in cases {
        assert_eq!(returned_word_in(&[op], &env), expected, "opcode {op:#04x}");
    }
}

/// `code` run in the default, symbolic environment, then returning `size` bytes of memory
/// from offset 0.
fn returned_symbolic(code: &[u8], size: u8) -> Vec<Byte> {
    let mut code = code.to_vec();
    // PUSH1 size PUSH0 RETURN
    code.extend_from_slice(&[0x60, size, 0x5f, 0xf3]);
    match path_in(&code, &Env::default()).outcome {
        Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => data,
        other @ (Outcome::Halted(_)
        | Outcome::Stuck(_)
        | Outcome::AssertionFailed { pc: _ }
        | Outcome::AssumedAway) => {
            panic!("expected a return, got {other:?}")
        }
    }
}

fn is_symbolic(byte: Byte) -> bool {
    byte.concrete().is_none()
}

#[test]
fn a_stored_symbolic_word_loads_back_as_itself() {
    // CALLER PUSH0 MSTORE PUSH0 MLOAD CALLER EQ: the comparison folds to 1.
    let code = [0x33, 0x5f, 0x52, 0x5f, 0x51, 0x33, 0x14];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(1u8));
    // The same at an unaligned offset: CALLER PUSH1 5 MSTORE PUSH1 5 MLOAD CALLER EQ.
    let code = [0x33, 0x60, 0x05, 0x52, 0x60, 0x05, 0x51, 0x33, 0x14];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(1u8));
}

#[test]
fn symbolic_bytes_reach_the_return_data() {
    // CALLER PUSH0 MSTORE: an address's top 12 bytes are zero, the rest symbolic.
    let data = returned_symbolic(&[0x33, 0x5f, 0x52], 32);
    assert_eq!(data[..12], concrete(&[0; 12]));
    assert!(data[12..].iter().all(|&byte| is_symbolic(byte)), "{data:?}");
    // CALLVALUE PUSH1 1 MSTORE8: only byte 1 is symbolic.
    let data = returned_symbolic(&[0x34, 0x60, 0x01, 0x53], 3);
    assert_eq!(data[0], Byte::Concrete(0));
    assert!(is_symbolic(data[1]));
    assert_eq!(data[2], Byte::Concrete(0));
}

#[test]
fn concrete_writes_replace_symbolic_bytes() {
    // CALLVALUE PUSH0 MSTORE PUSH1 7 PUSH0 MSTORE
    let data = returned_symbolic(&[0x34, 0x5f, 0x52, 0x60, 0x07, 0x5f, 0x52], 32);
    assert_eq!(word_of(&data), U256::from(7u8));
    // CALLVALUE PUSH0 MSTORE PUSH1 0xaa PUSH1 31 MSTORE8: only the last byte is replaced.
    let data = returned_symbolic(&[0x34, 0x5f, 0x52, 0x60, 0xaa, 0x60, 0x1f, 0x53], 32);
    assert!(data[..31].iter().all(|&byte| is_symbolic(byte)), "{data:?}");
    assert_eq!(data[31], Byte::Concrete(0xaa));
}

#[test]
fn mcopy_moves_symbolic_bytes() {
    // CALLVALUE PUSH1 32 MSTORE, then PUSH1 32 PUSH1 32 PUSH0 MCOPY PUSH0 MLOAD CALLVALUE EQ.
    let code = [
        0x34, 0x60, 0x20, 0x52, 0x60, 0x20, 0x60, 0x20, 0x5f, 0x5e, 0x5f, 0x51, 0x34, 0x14,
    ];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(1u8));
}

#[test]
fn copied_calldata_matches_loaded_calldata() {
    // PUSH1 32 PUSH1 4 PUSH0 CALLDATACOPY PUSH0 MLOAD PUSH1 4 CALLDATALOAD EQ
    let code = [
        0x60, 0x20, 0x60, 0x04, 0x5f, 0x37, 0x5f, 0x51, 0x60, 0x04, 0x35, 0x14,
    ];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(1u8));
}

#[test]
fn copying_symbolic_calldata_reads_symbolic_bytes() {
    // PUSH1 3 PUSH0 PUSH0 CALLDATACOPY
    let data = returned_symbolic(&[0x60, 0x03, 0x5f, 0x5f, 0x37], 4);
    assert!(data[..3].iter().all(|&byte| is_symbolic(byte)), "{data:?}");
    assert_eq!(data[3], Byte::Concrete(0));
    // From 2^256 - 2, so the third byte's index wraps to 0:
    // PUSH1 3 PUSH32 (2^256 - 2) PUSH0 CALLDATACOPY
    let mut code = vec![0x60, 0x03, 0x7f];
    code.extend_from_slice(&[0xff; 31]);
    code.extend_from_slice(&[0xfe, 0x5f, 0x37]);
    let data = returned_symbolic(&code, 3);
    assert!(is_symbolic(data[0]), "{data:?}");
    // Byte 2^256 - 1 is past any size, which the comparison folds to.
    assert_eq!(data[1..], concrete(&[0, 0]));
}

#[test]
fn concrete_accesses_next_to_symbolic_bytes() {
    // CALLVALUE PUSH1 64 MSTORE puts symbolic bytes at 64..96, then PUSH1 7 PUSH0 MSTORE
    // PUSH0 MLOAD reads a concrete word beside them.
    let code = [0x34, 0x60, 0x40, 0x52, 0x60, 0x07, 0x5f, 0x52, 0x5f, 0x51];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(7u8));
    // PUSH1 33 MLOAD after the same store overlaps the symbolic bytes from 64 on.
    let code = [
        0x34, 0x60, 0x40, 0x52, 0x60, 0x21, 0x51, 0x60, 0x01, 0x57, 0x5b,
    ];
    assert_eq!(explore_in(&code, &Env::default()).paths.len(), 2);
    // A concrete MSTORE over the symbolic word makes that word concrete again:
    // CALLVALUE PUSH1 64 MSTORE PUSH1 9 PUSH1 64 MSTORE PUSH1 64 MLOAD
    let code = [
        0x34, 0x60, 0x40, 0x52, 0x60, 0x09, 0x60, 0x40, 0x52, 0x60, 0x40, 0x51,
    ];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(9u8));
}

#[test]
fn copying_concrete_bytes_over_symbolic_bytes_replaces_them() {
    // CALLVALUE PUSH0 MSTORE, then PUSH1 32 PUSH1 64 PUSH0 MCOPY copies untouched (zero)
    // memory over it, and PUSH0 MLOAD reads zero.
    let code = [
        0x34, 0x5f, 0x52, 0x60, 0x20, 0x60, 0x40, 0x5f, 0x5e, 0x5f, 0x51,
    ];
    assert_eq!(returned_word_in(&code, &Env::default()), U256::ZERO);
    // The same with CODECOPY: CALLVALUE PUSH0 MSTORE PUSH1 32 PUSH0 PUSH0 CODECOPY PUSH0 MLOAD
    let code = [0x34, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0x5f, 0x39, 0x5f, 0x51];
    let mut expected = [0u8; 32];
    // The copied code, then the 6-byte return sequence, then zeros.
    let mut full = code.to_vec();
    full.extend_from_slice(&[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    expected[..full.len()].copy_from_slice(&full);
    assert_eq!(
        returned_word_in(&code, &Env::default()),
        U256::from_be_bytes(expected)
    );
}

/// `PUSH0 CALLDATALOAD PUSH1 0x1f AND`: a symbolic offset or size from 0 to 31, small
/// enough that every access with it stays in bounds without a fork.
const SMALL_SYMBOL: [u8; 5] = [0x5f, 0x35, 0x60, 0x1f, 0x16];

fn with_small_symbols(parts: &[&[u8]]) -> Vec<u8> {
    let mut code = Vec::new();
    for part in parts {
        if part.is_empty() {
            code.extend_from_slice(&SMALL_SYMBOL);
        } else {
            code.extend_from_slice(part);
        }
    }
    code
}

#[test]
fn a_store_at_a_symbolic_offset_loads_back() {
    // PUSH1 7, the offset, MSTORE, then the offset, MLOAD.
    let code = with_small_symbols(&[&[0x60, 0x07], &[], &[0x52], &[], &[0x51]]);
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(7u8));
}

#[test]
fn a_concrete_store_after_a_symbolic_one_replaces_it() {
    // PUSH1 7, the offset, MSTORE, then PUSH1 9 PUSH0 MSTORE PUSH0 MLOAD.
    let code = with_small_symbols(&[
        &[0x60, 0x07],
        &[],
        &[0x52, 0x60, 0x09, 0x5f, 0x52, 0x5f, 0x51],
    ]);
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(9u8));
}

#[test]
fn a_copy_after_a_symbolic_store_goes_in_the_chain() {
    // PUSH1 7, the offset, MSTORE, then PUSH1 32 PUSH0 PUSH0 CODECOPY PUSH0 MLOAD: the
    // copy covers the store wherever it is, so the word is the code.
    let code = with_small_symbols(&[
        &[0x60, 0x07],
        &[],
        &[0x52, 0x60, 0x20, 0x5f, 0x5f, 0x39, 0x5f, 0x51],
    ]);
    let mut full = code.clone();
    // The return sequence `returned_word_in` appends.
    full.extend_from_slice(&[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let mut expected = [0u8; 32];
    expected[..full.len()].copy_from_slice(&full);
    assert_eq!(
        returned_word_in(&code, &Env::default()),
        U256::from_be_bytes(expected)
    );
}

#[test]
fn a_copy_with_a_symbolic_size_leaves_bytes_past_its_bound_zero() {
    // The size, then PUSH0 PUSH0 CALLDATACOPY: at most 31 bytes, so byte 31 on stays zero.
    let code = with_small_symbols(&[&[], &[0x5f, 0x5f, 0x37]]);
    let data = returned_symbolic(&code, 64);
    assert!(data[..31].iter().all(|&byte| is_symbolic(byte)), "{data:?}");
    assert_eq!(data[31..], concrete(&[0; 33]));
}

#[test]
fn an_unbounded_symbolic_offset_forks_at_the_memory_limit() {
    // PUSH0 CALLDATALOAD MLOAD, then return the loaded word.
    let code = [0x5f, 0x35, 0x51, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];
    let exploration = explore_in(&code, &Env::default());
    let [over, within] = exploration.paths.as_slice() else {
        panic!("expected two paths, got {:?}", exploration.paths);
    };
    assert_eq!(over.outcome, Outcome::Halted(Halt::MemoryLimit));
    assert!(
        matches!(&within.outcome, Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) if data.len() == 32),
        "{within:?}"
    );
    assert_eq!(
        within.state.constraints().len(),
        over.state.constraints().len()
    );
}

#[test]
fn reads_past_many_unrelated_stores_stay_cheap() {
    // One store at a symbolic offset, then 4000 times: PUSH2 i PUSH2 32i MSTORE, and
    // PUSH2 0x8000 MLOAD POP, a read no store covers. Each read must jump past the
    // concrete stores instead of walking all of them, or this takes minutes.
    let mut code = with_small_symbols(&[&[0x60, 0x07], &[], &[0x52]]);
    for i in 0..4000u16 {
        let [hi, lo] = i.to_be_bytes();
        let [at_hi, at_lo] = (i % 1000 * 32).to_be_bytes();
        code.extend_from_slice(&[0x61, hi, lo, 0x61, at_hi, at_lo, 0x52]);
        code.extend_from_slice(&[0x61, 0x80, 0x00, 0x51, 0x50]);
    }
    code.push(0x00);
    assert_eq!(
        path_in(&code, &Env::default()).outcome,
        Outcome::Halted(Halt::Stop)
    );
}

#[test]
fn storage_and_transient_storage_are_separate() {
    // PUSH1 5 PUSH1 1 SSTORE, PUSH1 6 PUSH1 1 TSTORE, then PUSH1 1 SLOAD PUSH1 1 TLOAD SUB:
    // 6 - 5 only if each load reads its own store.
    let code = [
        0x60, 0x05, 0x60, 0x01, 0x55, 0x60, 0x06, 0x60, 0x01, 0x5d, 0x60, 0x01, 0x54, 0x60, 0x01,
        0x5c, 0x03,
    ];
    assert_eq!(returned_word_in(&code, &concrete_env()), U256::from(1u8));
    // An unwritten slot reads the initial storage; an unwritten transient slot reads zero.
    let env = Env {
        storage: InitialStorage::Concrete(BTreeMap::from([(U256::from(2u8), U256::from(7u8))])),
        ..concrete_env()
    };
    // PUSH1 2 SLOAD PUSH1 2 TLOAD SUB: 0 - 7.
    let code = [0x60, 0x02, 0x54, 0x60, 0x02, 0x5c, 0x03];
    assert_eq!(
        returned_word_in(&code, &env),
        U256::ZERO.wrapping_sub(U256::from(7u8))
    );
}

#[test]
fn a_path_reports_its_final_storage() {
    // PUSH1 9 CALLER SSTORE: a store at a symbolic key.
    let code = [0x60, 0x09, 0x33, 0x55];
    let mut pool = ExprPool::new();
    let path = single(explore(
        &mut pool,
        &Program::decode(&code),
        &Env::default(),
        &Config::default(),
    ));
    assert_eq!(path.outcome, Outcome::Halted(Halt::Stop));
    let keys = path
        .state
        .storage(Env::default().address)
        .unwrap()
        .written_keys();
    let [key] = keys.as_slice() else {
        panic!("expected one written key, got {keys:?}");
    };
    assert!(key.concrete().is_none());
    assert_eq!(
        path.state.storage(Env::default().address).unwrap().load(
            &mut pool,
            *key,
            &mut ouroboros_evm::alias::NoFacts
        ),
        Ok(ouroboros_evm::Word::Concrete(U256::from(9u8)))
    );
}

#[test]
fn a_failed_transaction_leaves_storage_as_it_was() {
    let env = Env {
        storage: InitialStorage::Concrete(BTreeMap::from([(U256::ZERO, U256::from(4u8))])),
        ..concrete_env()
    };
    let slot_zero = |code: &[u8]| {
        let mut pool = ExprPool::new();
        let path = single(explore(
            &mut pool,
            &Program::decode(code),
            &env,
            &Config::default(),
        ));
        let value = path.state.storage(Env::default().address).unwrap().load(
            &mut pool,
            ouroboros_evm::Word::Concrete(U256::ZERO),
            &mut ouroboros_evm::alias::NoFacts,
        );
        (path.outcome, value.unwrap().concrete())
    };
    // PUSH1 1 PUSH0 SSTORE, then STOP, PUSH0 PUSH0 REVERT, INVALID, or a jump to pc 0.
    let store = [0x60, 0x01, 0x5f, 0x55];
    let cases = [
        (vec![0x00], Outcome::Halted(Halt::Stop), 1u8),
        (
            vec![0x5f, 0x5f, 0xfd],
            Outcome::Halted(Halt::Revert(ReturnData::empty())),
            4,
        ),
        (vec![0xfe], Outcome::Halted(Halt::InvalidOpcode(0xfe)), 4),
        (vec![0x5f, 0x56], Outcome::Halted(Halt::InvalidJump), 4),
    ];
    for (end, outcome, expected) in cases {
        let mut code = store.to_vec();
        code.extend(end);
        assert_eq!(
            slot_zero(&code),
            (outcome, Some(U256::from(expected))),
            "code {code:02x?}"
        );
    }
}

#[test]
fn a_mapping_slot_hashed_twice_is_one_slot() {
    // CALLER PUSH0 MSTORE PUSH1 64 PUSH0 KECCAK256: the slot of `balances[msg.sender]`
    // with `balances` at slot 0, then PUSH1 7 SWAP1 SSTORE, and the same hash again
    // SLOAD. The two hashes are one term, so the load reads 7 back.
    let hash = [0x33, 0x5f, 0x52, 0x60, 0x40, 0x5f, 0x20];
    let mut code = hash.to_vec();
    code.extend_from_slice(&[0x60, 0x07, 0x90, 0x55]);
    code.extend_from_slice(&hash);
    code.push(0x54);
    assert_eq!(returned_word_in(&code, &Env::default()), U256::from(7u8));
}

#[test]
fn keccak_of_concrete_memory_is_the_hash() {
    // PUSH1 0xab PUSH0 MSTORE8 PUSH1 1 PUSH0 KECCAK256
    let code = [0x60, 0xab, 0x5f, 0x53, 0x60, 0x01, 0x5f, 0x20];
    let expected = U256::from_be_bytes(alloy_primitives::keccak256([0xab]).0);
    assert_eq!(returned_word_in(&code, &concrete_env()), expected);
}

#[test]
fn a_symbolic_keccak_or_log_size_is_stuck() {
    // PUSH0 CALLDATALOAD PUSH1 0x1f AND PUSH0 KECCAK256, and the same with LOG0.
    for (op, reason) in [
        (0x20, StuckReason::SymbolicKeccakSize),
        (0xa0, StuckReason::SymbolicLogSize),
    ] {
        let code = [0x5f, 0x35, 0x60, 0x1f, 0x16, 0x5f, op];
        let path = single(explore_with(&code, &Env::default(), &unsplit()));
        assert_eq!(
            path.outcome,
            Outcome::Stuck(Stuck {
                pc: pc_of(&code, 5),
                reason,
            })
        );
    }
}

#[test]
fn a_symbolic_size_splits_into_its_smallest_values() {
    // PUSH0 CALLDATALOAD PUSH2 mask AND PUSH0 KECCAK256 PUSH0 MSTORE PUSH1 32 PUSH0
    // RETURN: the size's low bits that the mask clears set the step between values.
    // Stage 2B proves that `size & 0x1f` has no value past the 32 tried, but not that the
    // multiples of 32 below 1024 are all there are, so that side stays possible.
    let open = [StuckReason::SymbolicKeccakSize];
    for (mask, step, stuck_after) in [(0x001f_u16, 1_usize, &[][..]), (0x03e0, 32, &open[..])] {
        let [high, low] = mask.to_be_bytes();
        let code = [
            0x5f, 0x35, 0x61, high, low, 0x16, 0x5f, 0x20, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
        ];
        let mut hashes = BTreeMap::new();
        let mut stuck = Vec::new();
        for outcome in outcomes(explore_in(&code, &Env::default())) {
            match outcome {
                Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => {
                    *hashes.entry(word_of(&data)).or_insert(0) += 1;
                }
                Outcome::Stuck(at) => stuck.push(at.reason),
                other @ (Outcome::Halted(_)
                | Outcome::AssertionFailed { pc: _ }
                | Outcome::AssumedAway) => panic!("unexpected {other:?}"),
            }
        }
        let expected: BTreeMap<U256, i32> = (0..32)
            .map(|n| {
                let hash = alloy_primitives::keccak256(vec![0u8; n * step]);
                (U256::from_be_bytes(hash.0), 1)
            })
            .collect();
        assert_eq!(hashes, expected, "mask {mask:#x}");
        assert_eq!(stuck, stuck_after, "mask {mask:#x}");
    }
    // PUSH0 CALLDATALOAD PUSH1 0x1f AND PUSH0 PUSH0 CREATE: zeros as initcode, which stop
    // at once, so each size deploys, and none is left past the 32.
    let code = [0x5f, 0x35, 0x60, 0x1f, 0x16, 0x5f, 0x5f, 0xf0, 0x00];
    let outcomes = outcomes(explore_in(&code, &Env::default()));
    assert_eq!(outcomes, vec![Outcome::Halted(Halt::Stop); 32]);
}

/// A host that can't solve for a model, counting how often it is asked.
#[derive(Default)]
struct NoModel {
    asked: std::cell::Cell<u32>,
}

impl ouroboros_evm::Host for NoModel {
    fn artifact(&self, _id: &str) -> Option<Vec<u8>> {
        None
    }

    fn model(
        &self,
        _pool: &mut ExprPool,
        _constraints: &[ouroboros_expr::ExprId],
    ) -> ouroboros_evm::Solved {
        self.asked.set(self.asked.get() + 1);
        ouroboros_evm::Solved::Unknown
    }
}

#[test]
fn an_exploration_asks_for_at_most_its_budget_of_models() {
    // PUSH0 CALLDATALOAD DUP1 DUP1 MUL PUSH2 1600 EQ PUSH1 13 JUMPI STOP JUMPDEST PUSH0
    // KECCAK256 STOP: hashing x bytes where x * x == 1600, which the branch checker can't
    // solve with stage 2B off, so the path has no witness and each side the size splits
    // into asks for a model again.
    let code = [
        0x5f, 0x35, 0x80, 0x80, 0x02, 0x61, 0x06, 0x40, 0x14, 0x60, 0x0d, 0x57, 0x00, 0x5b, 0x5f,
        0x20, 0x00,
    ];
    let env = Env::default();
    let mut outcomes_by_budget = Vec::new();
    for budget in [0, 1, 3] {
        let mut pool = ExprPool::new();
        let state = ouroboros_evm::State::new(&mut pool, &Program::decode(&code), &env);
        let host = NoModel::default();
        // Few values, as each one's branch check works on the square for a while.
        let config = Config {
            size_values: 8,
            model_queries: budget,
            branch_budget: Budget {
                exact: false,
                ..Budget::default()
            },
            ..Config::default()
        };
        let exploration = ouroboros_evm::explore_tx(
            &mut pool,
            &state,
            &ouroboros_evm::TxInput::new(&env),
            &config,
            &host,
        );
        assert_eq!(host.asked.get(), budget);
        outcomes_by_budget.push(outcomes(exploration));
    }
    // An unknown model leaves the smallest values to split on, whatever the budget.
    assert!(
        outcomes_by_budget.windows(2).all(|pair| pair[0] == pair[1]),
        "{outcomes_by_budget:?}"
    );
}

#[test]
fn logs_carry_symbolic_topics_and_vanish_on_revert() {
    // CALLER PUSH1 1 PUSH0 LOG1: one byte of data, the caller as its topic.
    let log = [0x33, 0x60, 0x01, 0x5f, 0xa1];
    let mut code = log.to_vec();
    code.push(0x00);
    let path = path_in(&code, &Env::default());
    let [event] = path.logs.as_slice() else {
        panic!("expected one log, got {:?}", path.logs);
    };
    assert_eq!(
        event.address.concrete(),
        Some(Env::default().address.into_word().into())
    );
    assert_eq!(event.data, concrete(&[0]));
    let [topic] = event.topics.as_slice() else {
        panic!("expected one topic, got {:?}", event.topics);
    };
    assert!(topic.concrete().is_none());
    // The same, then PUSH0 PUSH0 REVERT.
    let mut code = log.to_vec();
    code.extend_from_slice(&[0x5f, 0x5f, 0xfd]);
    assert_eq!(path_in(&code, &Env::default()).logs, Vec::new());
}

const CALLEE: Address = address!("0x2000000000000000000000000000000000000002");
const OTHER: Address = address!("0x3000000000000000000000000000000000000003");

/// `op` to `to`, passing `args` bytes from memory at 0 and copying up to `ret` bytes of
/// return data to memory at 0. `CALL` and `CALLCODE` send `value`.
fn call(op: u8, to: Address, value: u8, args: u8, ret: u8) -> Vec<u8> {
    // PUSH1 ret PUSH0 PUSH1 args PUSH0
    let mut code = vec![0x60, ret, 0x5f, 0x60, args, 0x5f];
    if matches!(op, 0xf1 | 0xf2) {
        code.extend([0x60, value]);
    }
    code.push(0x73);
    code.extend_from_slice(to.as_slice());
    // GAS op
    code.extend([0x5a, op]);
    code
}

/// `env` with `code` at each address, its storage concrete and empty.
fn with_accounts(env: Env, accounts: &[(Address, &[u8])]) -> Env {
    let accounts = accounts
        .iter()
        .map(|&(address, code)| {
            let account = Account {
                code: code.to_vec(),
                storage: InitialStorage::Concrete(BTreeMap::new()),
                balance: Input::Concrete(U256::ZERO),
                nonce: 0,
            };
            (address, account)
        })
        .collect();
    Env { accounts, ..env }
}

/// The word each path returns, sorted. Every path must return.
fn returned_words(code: &[u8], env: &Env) -> Vec<U256> {
    let mut code = code.to_vec();
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend_from_slice(&[0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let mut words: Vec<U256> = explore_in(&code, env)
        .paths
        .iter()
        .map(|path| match &path.outcome {
            Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) => word_of(data),
            other @ (Outcome::Halted(_)
            | Outcome::Stuck(_)
            | Outcome::AssertionFailed { pc: _ }
            | Outcome::AssumedAway) => {
                panic!("expected a return, got {other:?}")
            }
        })
        .collect();
    words.sort();
    words
}

fn stuck_in(code: &[u8], env: &Env) -> StuckReason {
    match single(explore_in(code, env)).outcome {
        Outcome::Stuck(stuck) => stuck.reason,
        Outcome::Halted(halt) => panic!("expected a stuck path, got {halt:?}"),
        other @ (Outcome::AssertionFailed { pc: _ } | Outcome::AssumedAway) => {
            panic!("expected a stuck path, got {other:?}")
        }
    }
}

#[test]
fn calls_and_copies_of_symbolic_size_run_on() {
    let symbolic = with_accounts(Env::default(), &[(CALLEE, &[0x00])]);
    // PUSH0 PUSH0 PUSH0 CALLDATASIZE PUSH0 PUSH20 callee GAS STATICCALL: the arguments
    // are as long as the calldata.
    let mut sized = vec![0x5f, 0x5f, 0x36, 0x5f, 0x73];
    sized.extend_from_slice(CALLEE.as_slice());
    sized.extend([0x5a, 0xfa]);
    // The size is still symbolic when it splits into no values, with no bound below the
    // memory limit: the callee gets a view of memory and the path runs on.
    assert_eq!(
        outcomes(explore_with(&sized, &symbolic, &unsplit())),
        [Outcome::Halted(Halt::Stop)]
    );
    // PUSH0 CALLDATASIZE PUSH0 PUSH0 PUSH20 callee GAS STATICCALL: an output of the
    // calldata's size, copied as the shorter of it and the callee's empty return data.
    let mut out_sized = vec![0x5f, 0x36, 0x5f, 0x5f, 0x73];
    out_sized.extend_from_slice(CALLEE.as_slice());
    out_sized.extend([0x5a, 0xfa]);
    assert_eq!(
        outcomes(explore_with(&out_sized, &symbolic, &unsplit())),
        [Outcome::Halted(Halt::Stop)]
    );
    // PUSH1 31 CALLDATASIZE AND PUSH0 PUSH0 RETURNDATACOPY: a symbolic size of the empty
    // return data copied, below 32 so that memory can't run out. Only 0 is in bounds.
    assert_eq!(
        outcomes(explore_with(
            &[0x60, 0x1f, 0x36, 0x16, 0x5f, 0x5f, 0x3e],
            &symbolic,
            &unsplit()
        )),
        [
            Outcome::Halted(Halt::ReturnDataOutOfBounds),
            Outcome::Halted(Halt::Stop),
        ]
    );
}

/// `STATICCALL(GAS, CALLDATALOAD(0), 0, 0, 0, 0)` then `RETURNDATASIZE` and `STOP`, after
/// `prefix`.
fn call_to_calldata_address(prefix: &[u8]) -> Vec<u8> {
    let mut code = prefix.to_vec();
    // PUSH0 PUSH0 PUSH0 PUSH0 PUSH0 CALLDATALOAD GAS STATICCALL RETURNDATASIZE STOP
    code.extend([0x5f, 0x5f, 0x5f, 0x5f, 0x5f, 0x35, 0x5a, 0xfa, 0x3d, 0x00]);
    code
}

#[test]
fn the_code_size_of_a_symbolic_address_is_a_choice_and_not_a_path_for_each_account() {
    // PUSH0 CALLDATALOAD EXTCODESIZE PUSH1 7 JUMPI STOP JUMPDEST STOP
    let code = [0x5f, 0x35, 0x3b, 0x60, 0x07, 0x57, 0x00, 0x5b, 0x00];
    let exploration = explore_in(&code[..], &Env::default());
    let all_stop =
        (exploration.paths.iter()).all(|path| path.outcome == Outcome::Halted(Halt::Stop));
    assert!(all_stop, "{:?}", exploration.paths);
    // The accounts with code on one side, every other address on the other, however many there are.
    assert_eq!(exploration.paths.len(), 2);
}

#[test]
fn a_call_to_a_symbolic_address_splits_on_each_precompile() {
    let exploration = explore_in(&call_to_calldata_address(&[]), &Env::default());
    // The account running, each precompile, which runs on the empty input, then an
    // account with no code.
    let precompiles = ouroboros_evm::precompiles().count();
    assert_eq!(exploration.paths.len(), 1 + precompiles + 1);
    assert!(
        exploration
            .paths
            .iter()
            .all(|path| path.outcome == Outcome::Halted(Halt::Stop)),
        "{:?}",
        exploration.paths
    );
}

#[test]
fn modexp_fails_on_a_length_its_concrete_bytes_put_past_the_limit() {
    // PUSH0 CALLDATALOAD PUSH0 MSTORE: a symbolic base length.
    let symbolic_length = [0x5f, 0x35, 0x5f, 0x52];
    // STATICCALL(GAS, 0x05, 0, 96, 0, 0)
    let call = [0x5f, 0x5f, 0x60, 0x60, 0x5f, 0x60, 0x05, 0x5a, 0xfa];
    // PUSH1 1 PUSH0 MSTORE8: its top byte, as a selector's would be.
    let mut high = symbolic_length.to_vec();
    high.extend([0x60, 0x01, 0x5f, 0x53]);
    high.extend(call);
    assert_eq!(returned_word_in(&high, &Env::default()), U256::ZERO);
    // MSTORE8(30, 0x04) MSTORE8(31, 0x01): its low two bytes are 1025.
    let mut low = symbolic_length.to_vec();
    low.extend([0x60, 0x04, 0x60, 0x1e, 0x53, 0x60, 0x01, 0x60, 0x1f, 0x53]);
    low.extend(call);
    assert_eq!(returned_word_in(&low, &Env::default()), U256::ZERO);
    // A length that may be within the limit stays stuck.
    let mut open = symbolic_length.to_vec();
    open.extend(call);
    assert_eq!(
        stuck_in(&open, &Env::default()),
        StuckReason::SymbolicModexpLength
    );
}

#[test]
fn a_call_to_a_symbolic_address_splits_on_the_forks_precompiles() {
    let cancun = Config {
        hardfork: Hardfork::Cancun,
        ..Config::default()
    };
    let exploration = explore_with(&call_to_calldata_address(&[]), &Env::default(), &cancun);
    // The account running, the ten precompiles up to point evaluation, then an account
    // with no code.
    assert_eq!(exploration.paths.len(), 1 + 10 + 1);
}

#[test]
fn modexp_past_the_limit_before_osaka_is_stuck() {
    // MSTORE(0, 1025): a base length past EIP-7823's limit, which forks before Osaka take
    // but evm2's Osaka `modexp`, which witnesses compute with, refuses.
    let mut code = vec![0x61, 0x04, 0x01, 0x5f, 0x52];
    // STATICCALL(GAS, 0x05, 0, 96, 0, 0)
    code.extend([0x5f, 0x5f, 0x60, 0x60, 0x5f, 0x60, 0x05, 0x5a, 0xfa]);
    let prague = Config {
        hardfork: Hardfork::Prague,
        ..Config::default()
    };
    assert_eq!(
        outcomes(explore_with(&code, &Env::default(), &prague)),
        [Outcome::Stuck(Stuck {
            pc: pc_of(&code, 9),
            reason: StuckReason::UnsupportedCallee(address!(
                "0x0000000000000000000000000000000000000005"
            )),
        })]
    );
    // Under Osaka the call fails.
    code.extend([0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    assert_eq!(returned_word_in(&code, &Env::default()), U256::ZERO);
    // A base or modulus length of 2^64 or more fails before Osaka too, as when a selector
    // starts the base length; an exponent length that large doesn't, as with no base and
    // no modulus evm2's Prague `modexp` succeeds.
    for (at, fails) in [(0x00, true), (0x57, true), (0x37, false)] {
        // MSTORE8(at, 1), then the call, returning its success flag.
        let mut code = vec![0x60, 0x01, 0x60, at, 0x53];
        code.extend([0x5f, 0x5f, 0x60, 0x60, 0x5f, 0x60, 0x05, 0x5a, 0xfa]);
        code.extend([0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
        let outcome = outcomes(explore_with(&code, &Env::default(), &prague));
        if fails {
            assert_eq!(
                outcome,
                [Outcome::Halted(Halt::Return(concrete(&[0; 32]).into()))],
                "length byte at {at}"
            );
        } else {
            assert!(
                matches!(outcome.as_slice(), [Outcome::Stuck(_)]),
                "{outcome:?}"
            );
        }
    }
}

#[test]
fn a_symbolic_callee_is_none_of_the_test_only_addresses() {
    for test_only in [
        address!("0x7109709ECfa91a80626fF3989D68f67F5b1DD12D"),
        address!("0xF3993A62377BCD56AE39D773740A5390411E8BC9"),
        address!("0x000000000000000000636F6e736F6c652e6c6f67"),
    ] {
        // PUSH0 CALLDATALOAD PUSH20 address EQ PUSH1 dest JUMPI STOP JUMPDEST: the call
        // runs only when the callee is that address.
        let mut prefix = vec![0x5f, 0x35, 0x73];
        prefix.extend_from_slice(test_only.as_slice());
        prefix.extend([0x14, 0x60, 0x1c, 0x57, 0x00, 0x5b]);
        let mut pool = ExprPool::new();
        let code = call_to_calldata_address(&prefix);
        let exploration = explore(
            &mut pool,
            &Program::decode(&code),
            &Env::default(),
            &Config::default(),
        );
        // The side that skips the call, and any path past it the branch checker couldn't
        // rule out, which the callee's assumption leaves unsatisfiable.
        let feasible = exploration
            .paths
            .iter()
            .filter(|path| satisfiable(&mut pool, path.state.constraints()))
            .count();
        assert_eq!(feasible, 1, "{test_only}");
    }
}

/// Whether Bitwuzla finds `constraints` satisfiable.
fn satisfiable(pool: &mut ExprPool, constraints: &[ouroboros_expr::ExprId]) -> bool {
    let mut query = pool.bool_const(true);
    for &constraint in constraints {
        query = pool.and(query, constraint).unwrap();
    }
    let script = ouroboros_smt::print(pool, query).unwrap();
    match ouroboros_smt::Solver::default()
        .check(pool, &script)
        .unwrap()
    {
        ouroboros_smt::Verdict::Sat(_) => true,
        ouroboros_smt::Verdict::Unsat => false,
        verdict @ (ouroboros_smt::Verdict::SatAbstracted(_)
        | ouroboros_smt::Verdict::Unknown { .. }) => {
            panic!("{verdict:?}")
        }
    }
}

#[test]
fn a_call_to_an_account_without_code_succeeds_with_no_data() {
    let env = with_accounts(concrete_env(), &[(OTHER, &[])]);
    for to in [OTHER, Address::with_last_byte(0x12), Address::ZERO] {
        let mut code = call(0xf1, to, 0, 0, 32);
        // RETURNDATASIZE ADD
        code.extend([0x3d, 0x01]);
        assert_eq!(returned_words(&code, &env), [U256::from(1u8)]);
    }
}

#[test]
fn calls_fail_past_1024_frames() {
    // Calls itself, copying back 32 bytes, and returns what came back plus one: the
    // innermost call fails, with nothing copied.
    let mut code = call(0xfa, Env::default().address, 0, 0, 32);
    // POP PUSH0 MLOAD PUSH1 1 ADD
    code.extend([0x50, 0x5f, 0x51, 0x60, 0x01, 0x01]);
    assert_eq!(
        returned_words(&code, &concrete_env()),
        [U256::from(1025u16)]
    );
    // Calls itself, then an account without code, and returns what came back plus that
    // call's success: the innermost frame's call to no code fails too.
    let mut code = call(0xfa, Env::default().address, 0, 0, 32);
    // POP
    code.push(0x50);
    code.extend(call(0xfa, OTHER, 0, 0, 0));
    // PUSH0 MLOAD ADD
    code.extend([0x5f, 0x51, 0x01]);
    assert_eq!(
        returned_words(&code, &concrete_env()),
        [U256::from(1024u16)]
    );
}

#[test]
fn a_static_call_can_change_nothing() {
    let store = [0x60, 0x01, 0x5f, 0x55];
    let tstore = [0x60, 0x01, 0x5f, 0x5d];
    let log = [0x5f, 0x5f, 0xa0];
    // A call with value fails inside a static call before the engine is stuck on it.
    let send = call(0xf1, OTHER, 1, 0, 0);
    for callee in [&store[..], &tstore, &log, &send] {
        let env = with_accounts(concrete_env(), &[(CALLEE, callee), (OTHER, &store)]);
        assert_eq!(
            returned_words(&call(0xfa, CALLEE, 0, 0, 0), &env),
            [U256::ZERO],
            "callee {callee:x?}"
        );
        let path = path_in(&call(0xfa, CALLEE, 0, 0, 0), &env);
        assert_eq!(path.logs, []);
        assert_eq!(path.state.storage(OTHER).unwrap().written_keys(), []);
    }
    // A plain call inside inherits the static context: OTHER's store halts it, and the
    // callee returns that call's failure.
    let mut callee = call(0xf1, OTHER, 0, 0, 0);
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    callee.extend([0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let env = with_accounts(concrete_env(), &[(CALLEE, &callee), (OTHER, &store)]);
    let mut code = call(0xfa, CALLEE, 0, 0, 32);
    // PUSH0 MLOAD ADD: the static call's success plus what it returned.
    code.extend([0x5f, 0x51, 0x01]);
    assert_eq!(returned_words(&code, &env), [U256::from(1u8)]);
}

#[test]
fn returndatacopy_past_the_return_data_halts() {
    // PUSH1 1 PUSH0 PUSH0 RETURNDATACOPY, and PUSH0 PUSH1 1 PUSH0 RETURNDATACOPY
    assert_eq!(
        halted(&[0x60, 0x01, 0x5f, 0x5f, 0x3e]),
        Halt::ReturnDataOutOfBounds
    );
    assert_eq!(
        halted(&[0x5f, 0x60, 0x01, 0x5f, 0x3e]),
        Halt::ReturnDataOutOfBounds
    );
    // PUSH0 PUSH0 PUSH0 RETURNDATACOPY copies nothing.
    assert_eq!(halted(&[0x5f, 0x5f, 0x5f, 0x3e]), Halt::Stop);
    // A size no memory could hold: PUSH32 2^255 PUSH0 PUSH0 RETURNDATACOPY.
    let mut huge = vec![0x7f, 0x80];
    huge.extend([0; 31]);
    huge.extend([0x5f, 0x5f, 0x3e]);
    assert_eq!(halted(&huge), Halt::MemoryLimit);
}

/// `PUSH1 32 PUSH0 PUSH0 CALLDATACOPY`, then a static call to [`CALLEE`] passing those
/// 32 bytes of symbolic calldata.
fn call_with_calldata() -> Vec<u8> {
    let mut code = vec![0x60, 0x20, 0x5f, 0x5f, 0x37];
    code.extend(call(0xfa, CALLEE, 0, 32, 0));
    code
}

#[test]
fn a_callee_forks_on_what_it_was_passed() {
    let calldata = Env {
        calldata: Calldata::Symbolic {
            max_size: MemSize::new(64),
        },
        ..concrete_env()
    };
    // PUSH0 CALLDATALOAD PUSH1 7 JUMPI STOP: pc 7 is no JUMPDEST, so the jump fails
    // the call.
    let jumps = [0x5f, 0x35, 0x60, 0x07, 0x57, 0x00];
    // PUSH0 CALLDATALOAD MLOAD: past the memory limit only the call fails.
    let loads = [0x5f, 0x35, 0x51];
    for callee in [&jumps[..], &loads] {
        let env = with_accounts(calldata.clone(), &[(CALLEE, callee)]);
        assert_eq!(
            returned_words(&call_with_calldata(), &env),
            [U256::ZERO, U256::from(1u8)],
            "callee {callee:x?}"
        );
    }
}

/// `PUSH20 address BALANCE`
fn balance_of(address: Address) -> Vec<u8> {
    let mut code = vec![0x73];
    code.extend_from_slice(address.as_slice());
    code.push(0x31);
    code
}

#[test]
fn calls_move_value_the_caller_can_pay() {
    // A callee that reverts: PUSH0 PUSH0 REVERT
    let env = with_accounts(concrete_env(), &[(CALLEE, &[0x5f, 0x5f, 0xfd])]);
    // Each call's success, then the balances: SELFBALANCE, BALANCE(OTHER), BALANCE(CALLEE)
    // packed as success + 2 * self + 512 * other + 2^17 * callee.
    let pack = |code: &mut Vec<u8>| {
        code.extend([0x47, 0x60, 0x02, 0x02, 0x01]);
        code.extend(balance_of(OTHER));
        code.extend([0x61, 0x02, 0x00, 0x02, 0x01]);
        code.extend(balance_of(CALLEE));
        code.extend([0x62, 0x02, 0x00, 0x00, 0x02, 0x01]);
    };
    let packed = |success: u32, own: u32, other: u32, callee: u32| {
        U256::from(success + 2 * own + 512 * other + (1 << 17) * callee)
    };
    // CALL with 30 to an account without code, which exists afterwards.
    let mut code = call(0xf1, OTHER, 30, 0, 0);
    pack(&mut code);
    assert_eq!(returned_words(&code, &env), [packed(1, 70, 30, 0)]);
    let mut code = call(0xf1, OTHER, 30, 0, 0);
    code.extend([0x50, 0x73]);
    code.extend_from_slice(OTHER.as_slice());
    // POP PUSH20 OTHER EXTCODEHASH: the hash of no code, not zero.
    code.push(0x3f);
    assert_eq!(
        returned_words(&code, &env),
        [U256::from_be_bytes(alloy_primitives::keccak256([]).0)]
    );
    // More than the caller holds fails and moves nothing.
    let mut code = call(0xf1, OTHER, 101, 0, 0);
    pack(&mut code);
    assert_eq!(returned_words(&code, &env), [packed(0, 100, 0, 0)]);
    // A callee that reverts sends the value back.
    let mut code = call(0xf1, CALLEE, 30, 0, 0);
    pack(&mut code);
    assert_eq!(returned_words(&code, &env), [packed(0, 100, 0, 0)]);
    // CALLCODE sends to the account running, which must still hold the value.
    let mut code = call(0xf2, OTHER, 100, 0, 0);
    pack(&mut code);
    assert_eq!(returned_words(&code, &env), [packed(1, 100, 0, 0)]);
    let mut code = call(0xf2, OTHER, 101, 0, 0);
    pack(&mut code);
    assert_eq!(returned_words(&code, &env), [packed(0, 100, 0, 0)]);
}

#[test]
fn a_symbolic_balance_splits_a_call_with_value() {
    let env = with_accounts(
        Env {
            balance: Input::Symbolic,
            ..concrete_env()
        },
        &[],
    );
    let exploration = explore_in(&call(0xf1, OTHER, 30, 0, 0), &env);
    let outcomes: Vec<_> = exploration.paths.iter().map(|path| &path.outcome).collect();
    assert_eq!(outcomes, [&Outcome::Halted(Halt::Stop); 2]);
    assert_eq!(
        returned_words(&call(0xf1, OTHER, 30, 0, 0), &env),
        [U256::ZERO, U256::from(1u8)]
    );
}

/// Initcode that returns `runtime`, at most 32 bytes.
fn initcode(runtime: &[u8]) -> Vec<u8> {
    let len = u8::try_from(runtime.len()).unwrap();
    // PUSHn runtime PUSH0 MSTORE PUSH1 len PUSH1 32-len RETURN
    let mut code = vec![0x5f + len];
    code.extend_from_slice(runtime);
    code.extend([0x5f, 0x52, 0x60, len, 0x60, 32 - len, 0xf3]);
    code
}

/// Stores `initcode`, at most 32 bytes, in memory at 0 and creates from it, sending
/// `value`; `CREATE2` uses `salt`.
fn create(initcode: &[u8], value: u8, salt: Option<u8>) -> Vec<u8> {
    let mut word = [0u8; 32];
    word[..initcode.len()].copy_from_slice(initcode);
    // PUSH32 word PUSH0 MSTORE
    let mut code = vec![0x7f];
    code.extend(word);
    code.extend([0x5f, 0x52]);
    if let Some(salt) = salt {
        code.extend([0x60, salt]);
    }
    let len = u8::try_from(initcode.len()).unwrap();
    // PUSH1 len PUSH0 PUSH1 value CREATE(2)
    code.extend([
        0x60,
        len,
        0x5f,
        0x60,
        value,
        if salt.is_some() { 0xf5 } else { 0xf0 },
    ]);
    code
}

/// Runtime code that returns 42.
const ANSWER: [u8; 8] = [0x60, 0x2a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3];

fn address_value(address: Address) -> U256 {
    U256::from_be_slice(address.as_slice())
}

#[test]
fn create_deploys_what_the_initcode_returns() {
    let env = concrete_env();
    let target = env.address;
    let init = initcode(&ANSWER);
    // The address CREATE makes from the nonce, which the next CREATE bumps.
    let mut code = create(&init, 0, None);
    code.extend(create(&init, 0, None));
    code.push(0x50);
    assert_eq!(
        returned_words(&code, &env),
        [address_value(target.create(1))]
    );
    let mut code = create(&init, 0, None);
    code.extend(create(&init, 0, None));
    // SWAP1 POP
    code.extend([0x90, 0x50]);
    assert_eq!(
        returned_words(&code, &env),
        [address_value(target.create(2))]
    );
    // CREATE2's address, and a second CREATE2 with the same salt colliding.
    let create2 = target.create2(B256::with_last_byte(7), alloy_primitives::keccak256(&init));
    assert_eq!(
        returned_words(&create(&init, 0, Some(7)), &env),
        [address_value(create2)]
    );
    let mut code = create(&init, 0, Some(7));
    code.extend(create(&init, 0, Some(7)));
    // SWAP1 POP
    code.extend([0x90, 0x50]);
    assert_eq!(returned_words(&code, &env), [U256::ZERO]);
    // The new contract runs: STATICCALL it, copying its answer back to memory at 0.
    let mut code = create(&init, 0, None);
    // PUSH1 32 PUSH0 PUSH0 PUSH0 DUP5 GAS STATICCALL POP POP PUSH0 MLOAD
    code.extend([
        0x60, 0x20, 0x5f, 0x5f, 0x5f, 0x84, 0x5a, 0xfa, 0x50, 0x50, 0x5f, 0x51,
    ]);
    assert_eq!(returned_words(&code, &env), [U256::from(42u8)]);
    // EXTCODESIZE of it.
    let mut code = create(&init, 0, None);
    code.push(0x3b);
    assert_eq!(returned_words(&code, &env), [U256::from(ANSWER.len())]);
    // The value sent is the new contract's.
    let mut code = create(&init, 30, None);
    // BALANCE SELFBALANCE PUSH2 0x100 MUL ADD
    code.extend([0x31, 0x47, 0x61, 0x01, 0x00, 0x02, 0x01]);
    assert_eq!(returned_words(&code, &env), [U256::from(30 + 70 * 256)]);
}

#[test]
fn a_failed_create_pushes_zero_and_keeps_the_nonce_bumped() {
    let env = concrete_env();
    let target = env.address;
    // Initcode that reverts with 3 bytes: PUSH1 3 PUSH0 REVERT
    let reverts = [0x60, 0x03, 0x5f, 0xfd];
    let mut code = create(&reverts, 0, None);
    // RETURNDATASIZE ADD
    code.extend([0x3d, 0x01]);
    assert_eq!(returned_words(&code, &env), [U256::from(3u8)]);
    let mut code = create(&reverts, 0, None);
    code.extend(create(&initcode(&ANSWER), 0, None));
    code.extend([0x90, 0x50]);
    assert_eq!(
        returned_words(&code, &env),
        [address_value(target.create(2))]
    );
    // Code starting with 0xef, code past 24576 bytes, INVALID, and more value than the
    // contract holds all fail.
    let too_long = [0x61, 0x60, 0x01, 0x5f, 0xf3];
    for failing in [initcode(&[0xef]), too_long.to_vec(), vec![0xfe]] {
        assert_eq!(
            returned_words(&create(&failing, 0, None), &env),
            [U256::ZERO],
            "initcode {failing:x?}"
        );
    }
    let mut code = create(&initcode(&ANSWER), 101, None);
    // SELFBALANCE ADD
    code.extend([0x47, 0x01]);
    assert_eq!(returned_words(&code, &env), [U256::from(100u8)]);
    // Inside a static call, CREATE halts the callee.
    let callee = create(&initcode(&ANSWER), 0, None);
    let env = with_accounts(concrete_env(), &[(CALLEE, &callee)]);
    assert_eq!(
        returned_words(&call(0xfa, CALLEE, 0, 0, 0), &env),
        [U256::ZERO]
    );
}

#[test]
fn creates_the_engine_cannot_follow() {
    // PUSH3 0xc001 PUSH0 PUSH0 CREATE: more initcode than EIP-3860 allows.
    assert_eq!(
        halted(&[0x62, 0x00, 0xc0, 0x01, 0x5f, 0x5f, 0xf0]),
        Halt::InitCodeSizeLimit
    );
    // PUSH2 0xc000 PUSH0 PUSH0 CREATE: the most allowed, all zeros, which stop at once.
    assert_eq!(halted(&[0x61, 0xc0, 0x00, 0x5f, 0x5f, 0xf0]), Halt::Stop);
    let symbolic = Env {
        calldata: Calldata::Symbolic {
            max_size: MemSize::new(64),
        },
        ..concrete_env()
    };
    // PUSH0 CALLDATALOAD PUSH0 MSTORE PUSH1 32 PUSH0 PUSH0 CREATE: initcode whose first
    // instruction is symbolic.
    let code = [0x5f, 0x35, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0x5f, 0xf0];
    assert_eq!(stuck_in(&code, &symbolic), StuckReason::SymbolicCode);
    // Initcode of 32 bytes, symbolic from calldata but for a concrete prefix written over
    // them: PUSH0 CALLDATALOAD PUSH0 MSTORE, then PUSH1 byte PUSH1 at MSTORE8 for each
    // prefix byte, then PUSH1 32 PUSH0 PUSH0 CREATE.
    let creating = |prefix: &[u8]| {
        let mut code = vec![0x5f, 0x35, 0x5f, 0x52];
        for (at, &byte) in prefix.iter().enumerate() {
            code.extend([0x60, byte, 0x60, u8::try_from(at).unwrap(), 0x53]);
        }
        code.extend([0x60, 0x20, 0x5f, 0x5f, 0xf0]);
        code
    };
    // PUSH2 whose second byte is symbolic: the PUSH runs, and the path is stuck at the
    // next instruction, whose byte is symbolic.
    let Outcome::Stuck(stuck) = single(explore_in(&creating(&[0x61, 0x00]), &symbolic)).outcome
    else {
        panic!("an instruction of symbolic bytes is stuck");
    };
    assert_eq!(
        stuck,
        Stuck {
            // The instruction after PUSH2, at byte 3 of the initcode.
            pc: pc_of(&[0x61, 0x00, 0x00, 0x00], 1),
            reason: StuckReason::SymbolicCode
        }
    );
    // PUSH1 5 JUMP: past the concrete prefix, where a JUMPDEST may or may not be.
    assert_eq!(
        stuck_in(&creating(&[0x60, 0x05, 0x56]), &symbolic),
        StuckReason::SymbolicCode
    );
    // PUSH1 32 JUMP: past the end of all 32 bytes, which no symbolic byte makes valid. The
    // creating frame continues with a failed create, and stops.
    assert_eq!(
        single(explore_in(&creating(&[0x60, 0x20, 0x56]), &symbolic)).outcome,
        Outcome::Halted(Halt::Stop)
    );
    // PUSH1 4 JUMP PUSH0 JUMPDEST STOP: a jump within the prefix runs.
    assert!(matches!(
        single(explore_in(
            &creating(&[0x60, 0x04, 0x56, 0x5f, 0x5b, 0x00]),
            &symbolic
        ))
        .outcome,
        Outcome::Halted(Halt::Stop)
    ));
    // PUSH0 CALLDATALOAD PUSH0 PUSH0 CREATE: a symbolic size, split into no values;
    // PUSH1 1 PUSH0 CALLDATALOAD PUSH0 CREATE: a symbolic offset. Either splits on the
    // memory limit first.
    for code in [
        &[0x5f, 0x35, 0x5f, 0x5f, 0xf0][..],
        &[0x60, 0x01, 0x5f, 0x35, 0x5f, 0xf0],
    ] {
        let outcomes = outcomes(explore_with(code, &symbolic, &unsplit()));
        assert!(
            matches!(&outcomes[..], [Outcome::Halted(Halt::MemoryLimit), Outcome::Stuck(stuck)]
                if stuck.reason == StuckReason::SymbolicInitCode),
            "{outcomes:?}"
        );
    }
    // A symbolic salt or symbolic initcode gives a symbolic address, which no account has
    // yet: one path, which deploys. PUSH0 CALLDATALOAD PUSH1 1 PUSH0 PUSH0 CREATE2, a
    // symbolic salt; PUSH1 1 PUSH0 MSTORE8 PUSH0 CALLDATALOAD PUSH1 1 MSTORE PUSH0 PUSH1 33
    // PUSH0 PUSH0 CREATE2, initcode 0x01 then symbolic bytes, with a concrete salt.
    for code in [
        &[0x5f, 0x35, 0x60, 0x01, 0x5f, 0x5f, 0xf5][..],
        &[
            0x60, 0x01, 0x5f, 0x53, 0x5f, 0x35, 0x60, 0x01, 0x52, 0x5f, 0x60, 0x21, 0x5f, 0x5f,
            0xf5,
        ],
    ] {
        let path = path_in(code, &symbolic);
        assert_eq!(path.outcome, Outcome::Halted(Halt::Stop));
    }
    // Initcode returning GAS, a fresh symbol: GAS PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    let code = create(&[0x5a, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3], 0, None);
    let stuck = match single(explore_in(&code, &concrete_env())).outcome {
        Outcome::Stuck(stuck) => stuck,
        Outcome::Halted(halt) => panic!("expected a stuck path, got {halt:?}"),
        other @ (Outcome::AssertionFailed { pc: _ } | Outcome::AssumedAway) => {
            panic!("expected a stuck path, got {other:?}")
        }
    };
    assert_eq!(stuck.reason, StuckReason::SymbolicDeployedCode);
    assert_eq!(stuck.pc, pc_of(&code, 6));
}

#[test]
fn an_instruction_that_splits_counts_one_step() {
    let env = with_accounts(
        Env {
            balance: Input::Symbolic,
            ..concrete_env()
        },
        &[],
    );
    // Eight instructions, the last a CALL with value, which splits and runs again.
    let code = call(0xf1, OTHER, 30, 0, 0);
    for step_limit in [8, 9] {
        let config = Config {
            step_limit,
            ..Config::default()
        };
        let mut pool = ExprPool::new();
        let exploration = explore(&mut pool, &Program::decode(&code), &env, &config);
        let outcomes: Vec<_> = exploration.paths.iter().map(|path| &path.outcome).collect();
        assert_eq!(
            outcomes,
            [&Outcome::Halted(Halt::Stop); 2],
            "limit {step_limit}"
        );
    }
}

#[test]
fn creates_fail_past_1024_frames() {
    // Calls itself, copying back 32 bytes, then creates from no initcode, and returns what
    // came back plus whether the create made an account: the innermost create fails too.
    let mut code = call(0xf1, Env::default().address, 0, 0, 32);
    // POP PUSH0 PUSH0 PUSH0 CREATE ISZERO ISZERO PUSH0 MLOAD ADD
    code.extend([0x50, 0x5f, 0x5f, 0x5f, 0xf0, 0x15, 0x15, 0x5f, 0x51, 0x01]);
    assert_eq!(
        returned_words(&code, &concrete_env()),
        [U256::from(1024u16)]
    );
}

#[test]
fn create_collides_with_code_or_a_nonce_but_not_an_empty_account() {
    let env = concrete_env();
    let next = env.address.create(1);
    let account = |code: &[u8], nonce: u64| Account {
        code: code.to_vec(),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::ZERO),
        nonce,
    };
    let cases = [
        (account(&[], 0), address_value(next)),
        (account(&[0x00], 0), U256::ZERO),
        (account(&[], 1), U256::ZERO),
    ];
    for (existing, expected) in cases {
        let env = Env {
            accounts: BTreeMap::from([(next, existing.clone())]),
            ..concrete_env()
        };
        assert_eq!(
            returned_words(&create(&initcode(&ANSWER), 0, None), &env),
            [expected],
            "existing {existing:?}"
        );
    }
}

/// `prefix`, then a `JUMPI` on `cond`, then `tail` on both sides.
fn on_both_sides(prefix: &[u8], cond: &[u8], tail: &[u8]) -> Vec<u8> {
    let mut code = prefix.to_vec();
    code.extend_from_slice(cond);
    let dest = code.len() + 3 + tail.len();
    // PUSH1 dest JUMPI tail JUMPDEST tail
    code.extend([0x60, u8::try_from(dest).unwrap(), 0x57]);
    code.extend_from_slice(tail);
    code.push(0x5b);
    code.extend_from_slice(tail);
    code
}

/// What each path with a witness returns, as words evaluated under it, sorted. A path
/// without one may be infeasible. Every path must return.
fn witness_words(code: &[u8], env: &Env) -> Vec<Vec<U256>> {
    let mut pool = ExprPool::new();
    let exploration = explore(&mut pool, &Program::decode(code), env, &Config::default());
    words_under_witnesses(&pool, &exploration)
}

/// What each path of `exploration` with a witness returns, as in [`witness_words`].
fn words_under_witnesses(pool: &ExprPool, exploration: &Exploration) -> Vec<Vec<U256>> {
    let mut words: Vec<Vec<U256>> = exploration
        .paths
        .iter()
        .filter_map(|path| {
            let Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) = &path.outcome else {
                panic!("expected a return, got {:?}", path.outcome)
            };
            let witness = path.state.witness()?;
            let bytes: Vec<u8> = data
                .iter()
                .map(|&byte| match byte {
                    Byte::Concrete(byte) => byte,
                    Byte::Symbolic(id) => match eval(pool, witness, id) {
                        Value::Bv { value, width: _ } => u8::try_from(value).unwrap(),
                        other @ (Value::Bool(_) | Value::Array(_)) => {
                            panic!("a byte evaluated to {other:?}")
                        }
                    },
                })
                .collect();
            Some(bytes.chunks(32).map(U256::from_be_slice).collect())
        })
        .collect();
    words.sort();
    words
}

fn code_hash_of(address: Address) -> Vec<u8> {
    let mut code = vec![0x73];
    code.extend_from_slice(address.as_slice());
    code.push(0x3f);
    code
}

/// `address`'s code hash, then `PUSH0 MSTORE PUSH1 32 PUSH0 RETURN`.
fn return_code_hash(address: Address) -> Vec<u8> {
    let mut code = code_hash_of(address);
    code.extend([0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    code
}

#[test]
fn an_empty_account_hashes_to_zero() {
    let empty_code = U256::from_be_bytes(alloy_primitives::keccak256([]).0);
    let account = |balance: u8, nonce: u64| Account {
        code: Vec::new(),
        storage: InitialStorage::Concrete(BTreeMap::new()),
        balance: Input::Concrete(U256::from(balance)),
        nonce,
    };
    let cases = [
        (account(0, 0), U256::ZERO),
        (account(1, 0), empty_code),
        (account(0, 1), empty_code),
    ];
    for (account, expected) in cases {
        let env = Env {
            accounts: BTreeMap::from([(OTHER, account)]),
            ..concrete_env()
        };
        assert_eq!(returned_words(&code_hash_of(OTHER), &env), [expected]);
    }
    // With a symbolic balance, the hash is zero exactly when the balance is.
    let env = Env {
        accounts: BTreeMap::from([(
            OTHER,
            Account {
                balance: Input::Symbolic,
                ..account(0, 0)
            },
        )]),
        ..concrete_env()
    };
    let mut balance_is_zero = balance_of(OTHER);
    balance_is_zero.push(0x15);
    assert_eq!(
        witness_words(
            &on_both_sides(&[], &balance_is_zero, &return_code_hash(OTHER)),
            &env
        ),
        [vec![U256::ZERO], vec![empty_code]]
    );
    // An account a call creates by sending a symbolic value is empty if the value is zero.
    let env = Env {
        callvalue: Input::Symbolic,
        ..concrete_env()
    };
    // PUSH0 PUSH0 PUSH0 PUSH0 CALLVALUE PUSH20 OTHER GAS CALL POP
    let mut send = vec![0x5f, 0x5f, 0x5f, 0x5f, 0x34, 0x73];
    send.extend_from_slice(OTHER.as_slice());
    send.extend([0x5a, 0xf1, 0x50]);
    // CALLVALUE ISZERO
    let code = on_both_sides(&send, &[0x34, 0x15], &return_code_hash(OTHER));
    assert_eq!(
        witness_words(&code, &env),
        [vec![U256::ZERO], vec![U256::ZERO], vec![empty_code]]
    );
}

#[test]
fn a_log_from_an_account_at_a_symbolic_address_carries_that_address() {
    let symbolic = Env {
        calldata: Calldata::Symbolic {
            max_size: MemSize::new(64),
        },
        ..concrete_env()
    };
    // PUSH4 initcode PUSH0 MSTORE, initcode PUSH0 PUSH0 LOG0 STOP at memory 28; PUSH0
    // CALLDATALOAD PUSH1 4 PUSH1 28 PUSH0 CREATE2, a symbolic salt; PUSH0 MSTORE PUSH1 32
    // PUSH0 RETURN, the address.
    let code = [
        0x63, 0x5f, 0x5f, 0xa0, 0x00, 0x5f, 0x52, 0x5f, 0x35, 0x60, 0x04, 0x60, 0x1c, 0x5f, 0xf5,
        0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    ];
    let path = path_in(&code, &symbolic);
    let [log] = path.logs.as_slice() else {
        panic!("expected one log, got {:?}", path.logs);
    };
    assert!(
        matches!(path.outcome, Outcome::Halted(Halt::Return(_))),
        "{:?}",
        path.outcome
    );
    // The emitter is the account's symbolic address, never its concrete id.
    assert!(log.address.concrete().is_none(), "{log:?}");
}

#[test]
fn a_symbolic_key_over_too_many_slots_is_stuck() {
    // PUSH0 CALLDATALOAD SLOAD STOP
    let code = [0x5f, 0x35, 0x54, 0x00];
    let with_slots = |count: usize| Env {
        calldata: Calldata::Symbolic {
            max_size: MemSize::new(32),
        },
        storage: InitialStorage::Concrete(
            (0..count as u64)
                .map(|slot| (U256::from(slot), U256::from(slot + 1)))
                .collect(),
        ),
        ..concrete_env()
    };
    let outcome = |env: &Env| {
        single(explore(
            &mut ExprPool::new(),
            &Program::decode(&code),
            env,
            &Config::default(),
        ))
        .outcome
    };
    assert_eq!(
        outcome(&with_slots(MAX_BASE_ENTRIES)),
        Outcome::Halted(Halt::Stop)
    );
    assert_eq!(
        outcome(&with_slots(MAX_BASE_ENTRIES + 1)),
        Outcome::Stuck(Stuck {
            pc: pc_of(&code, 2),
            reason: StuckReason::StorageSlotLimit,
        })
    );
}

/// The instruction ranges each path of `code` ran, as `(first, last)` indices, with
/// symbolic calldata.
fn ranges(code: &[u8]) -> Vec<Vec<(usize, usize)>> {
    let config = Config {
        trail: true,
        ..Config::default()
    };
    let program = Program::decode(code);
    explore(&mut ExprPool::new(), &program, &Env::default(), &config)
        .paths
        .iter()
        .map(|path| {
            path.trail
                .as_ref()
                .unwrap()
                .segments()
                .iter()
                .map(|segment| {
                    assert_eq!(*segment.program, program);
                    (segment.first, segment.last)
                })
                .collect()
        })
        .collect()
}

#[test]
fn a_trail_records_the_code_each_path_ran() {
    // PUSH1 1 PUSH1 6 JUMPI STOP JUMPDEST STOP: a jump that is always taken.
    let jumps = [0x60, 0x01, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00];
    assert_eq!(ranges(&jumps), [vec![(0, 2), (4, 5)]]);
    // PUSH1 0 PUSH1 6 JUMPI STOP JUMPDEST STOP: never taken, so one run to the STOP.
    let falls = [0x60, 0x00, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00];
    assert_eq!(ranges(&falls), [vec![(0, 3)]]);
    // PUSH0 CALLDATALOAD PUSH1 6 JUMPI STOP JUMPDEST STOP: each side of a fork on its own.
    let forks = [0x5f, 0x35, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00];
    let mut sides = ranges(&forks);
    sides.sort();
    assert_eq!(sides, [vec![(0, 3), (4, 4)], vec![(0, 3), (5, 6)]]);
    // Without `trail`, no trail.
    let paths = explore(
        &mut ExprPool::new(),
        &Program::decode(&forks),
        &Env::default(),
        &Config::default(),
    )
    .paths;
    assert!(paths.iter().all(|path| path.trail.is_none()));
}

#[test]
fn a_trail_follows_a_call_into_the_callee_and_back() {
    // The callee: PUSH0 POP STOP.
    let callee: &[u8] = &[0x5f, 0x50, 0x00];
    let env = with_accounts(concrete_env(), &[(CALLEE, callee)]);
    // STATICCALL the callee, then POP STOP.
    let mut code = call(0xfa, CALLEE, 0, 0, 0);
    code.extend([0x50, 0x00]);
    let caller = Program::decode(&code);
    let config = Config {
        trail: true,
        ..Config::default()
    };
    let path = single(explore(&mut ExprPool::new(), &caller, &env, &config));
    let segments: Vec<(bool, usize, usize, usize)> = path
        .trail
        .unwrap()
        .segments()
        .iter()
        .map(|segment| {
            (
                *segment.program == caller,
                segment.first,
                segment.last,
                segment.depth,
            )
        })
        .collect();
    // PUSH1 PUSH0 PUSH1 PUSH0 PUSH20 GAS STATICCALL, the callee one call deep, then POP
    // STOP.
    assert_eq!(
        segments,
        [(true, 0, 6, 0), (false, 0, 2, 1), (true, 7, 8, 0)]
    );
}

/// The access record of each path of `code` in `env`.
fn accesses(code: &[u8], env: &Env) -> Vec<Access> {
    let config = Config {
        access: true,
        ..Config::default()
    };
    explore(&mut ExprPool::new(), &Program::decode(code), env, &config)
        .paths
        .into_iter()
        .map(|path| path.access.unwrap())
        .collect()
}

fn only_access(code: &[u8], env: &Env) -> Access {
    let [access] = <[Access; 1]>::try_from(accesses(code, env)).unwrap();
    access
}

fn slot(account: Address, key: u8) -> Slot {
    Slot {
        account,
        key: Word::Concrete(U256::from(key)),
    }
}

#[test]
fn access_records_reads_writes_and_branches() {
    let env = concrete_env();
    // PUSH1 1 SLOAD POP PUSH1 5 PUSH1 2 SSTORE PUSH1 1 PUSH1 15 JUMPI STOP JUMPDEST STOP
    let code = [
        0x60, 0x01, 0x54, 0x50, 0x60, 0x05, 0x60, 0x02, 0x55, 0x60, 0x01, 0x60, 0x0f, 0x57, 0x00,
        0x5b, 0x00,
    ];
    let access = only_access(&code, &env);
    assert_eq!(
        access.reads.iter().copied().collect::<Vec<_>>(),
        [slot(env.address, 1)]
    );
    assert_eq!(
        access.writes.iter().copied().collect::<Vec<_>>(),
        [slot(env.address, 2)]
    );
    assert_eq!(
        access.branches.iter().copied().collect::<Vec<_>>(),
        [Branch {
            account: env.address,
            code: env.address,
            pc: pc_of(&code, 8),
            jumped: true,
        }]
    );
    // Without `access`, no record.
    let paths = explore(
        &mut ExprPool::new(),
        &Program::decode(&code),
        &env,
        &Config::default(),
    )
    .paths;
    assert!(paths.iter().all(|path| path.access.is_none()));
}

#[test]
fn access_records_how_far_each_concrete_comparison_was_from_flipping() {
    let code = [
        0x60, 0x03, 0x60, 0x05, 0x10, 0x50, // PUSH1 3 PUSH1 5 LT POP: 5 < 3 fails by 3
        0x60, 0x03, 0x60, 0x05, 0x11, 0x50, // PUSH1 3 PUSH1 5 GT POP: 5 > 3 holds by 2
        0x60, 0x01, 0x5f, 0x19, 0x12, 0x50, // PUSH1 1 PUSH0 NOT SLT POP: -1 < 1 holds by 2
        0x60, 0x07, 0x60, 0x07, 0x14, 0x50, // PUSH1 7 PUSH1 7 EQ POP: holds by 1
        0x60, 0x04, 0x15, 0x50, // PUSH1 4 ISZERO POP: fails by 4
        0x5f, 0x35, 0x60, 0x01, 0x10, 0x50, // PUSH0 CALLDATALOAD PUSH1 1 LT POP: symbolic
        0x60, 0x00, 0x5f, 0x19, 0x10, 0x50, // PUSH1 0 PUSH0 NOT LT POP: max < 0, saturated
        0x00,
    ];
    let env = Env::default();
    let access = only_access(&code, &env);
    let compared = |index, held, distance| Comparison {
        account: env.address,
        pc: pc_of(&code, index),
        held,
        distance,
    };
    assert_eq!(
        access.comparisons.iter().copied().collect::<Vec<_>>(),
        [
            compared(2, false, U256::from(3)),
            compared(6, true, U256::from(2)),
            compared(11, true, U256::from(2)),
            compared(15, true, U256::from(1)),
            compared(18, false, U256::from(4)),
            compared(28, false, U256::MAX),
        ]
    );
}

#[test]
fn access_records_the_side_each_path_of_a_fork_took() {
    // PUSH0 CALLDATALOAD PUSH1 6 JUMPI STOP JUMPDEST STOP
    let code = [0x5f, 0x35, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00];
    let env = Env::default();
    let mut sides: Vec<Vec<Branch>> = accesses(&code, &env)
        .iter()
        .map(|access| access.branches.iter().copied().collect())
        .collect();
    sides.sort_by_key(|branches| {
        branches
            .iter()
            .map(|branch| branch.jumped)
            .collect::<Vec<_>>()
    });
    let side = |jumped| Branch {
        account: env.address,
        code: env.address,
        pc: pc_of(&code, 3),
        jumped,
    };
    assert_eq!(sides, [vec![side(false)], vec![side(true)]]);
}

#[test]
fn only_storage_a_path_changes_counts_as_written() {
    let env = concrete_env();
    // PUSH0 PUSH1 2 SSTORE STOP: zero into a slot that reads zero changes nothing.
    let same = only_access(&[0x5f, 0x60, 0x02, 0x55, 0x00], &env);
    assert!(same.writes.is_empty());
    // PUSH1 5 PUSH1 2 TSTORE PUSH1 2 TLOAD POP STOP: transient storage is gone by the next
    // transaction, so no later call can read it.
    let transient = only_access(
        &[0x60, 0x05, 0x60, 0x02, 0x5d, 0x60, 0x02, 0x5c, 0x50, 0x00],
        &env,
    );
    assert!(transient.reads.is_empty() && transient.writes.is_empty());
    // PUSH1 7 PUSH1 3 SSTORE PUSH0 PUSH0 REVERT: a failed transaction keeps no writes.
    let reverted = only_access(&[0x60, 0x07, 0x60, 0x03, 0x55, 0x5f, 0x5f, 0xfd], &env);
    assert!(reverted.writes.is_empty());
}

#[test]
fn a_failed_call_keeps_its_reads_and_drops_its_writes() {
    // PUSH1 1 SLOAD POP PUSH1 7 PUSH1 3 SSTORE, then the callee's end.
    let body = [0x60, 0x01, 0x54, 0x50, 0x60, 0x07, 0x60, 0x03, 0x55];
    // CALL the callee, then POP STOP.
    let mut code = call(0xf1, CALLEE, 0, 0, 0);
    code.extend([0x50, 0x00]);
    for (end, written) in [(&[0x5f, 0x5f, 0xfd][..], false), (&[0x00][..], true)] {
        let callee = [&body[..], end].concat();
        let env = with_accounts(concrete_env(), &[(CALLEE, &callee)]);
        let access = only_access(&code, &env);
        assert_eq!(
            access.reads.iter().copied().collect::<Vec<_>>(),
            [slot(CALLEE, 1)]
        );
        let writes: Vec<Slot> = access.writes.iter().copied().collect();
        let expected = if written {
            vec![slot(CALLEE, 3)]
        } else {
            Vec::new()
        };
        assert_eq!(writes, expected, "callee ending {end:02x?}");
    }
}

#[test]
fn each_symbolic_jumpi_counts_its_forks() {
    // PUSH0 CALLDATALOAD PUSH1 6 JUMPI STOP JUMPDEST STOP: both sides of one fork.
    let forks = [0x5f, 0x35, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00];
    let exploration = explore_in(&forks, &Env::default());
    let counted: Vec<(Pc, u64, u64)> = exploration
        .forks
        .iter()
        .map(|((_, pc), fork)| (*pc, fork.both, fork.branches.feasible))
        .collect();
    assert_eq!(counted, [(pc_of(&forks, 3), 1, 2)]);
    assert_eq!(
        exploration.branches,
        exploration.forks.values().next().unwrap().branches
    );
    // PUSH1 1 PUSH1 6 JUMPI STOP JUMPDEST STOP: decided, so no fork.
    let decided = [0x60, 0x01, 0x60, 0x06, 0x57, 0x00, 0x5b, 0x00];
    assert!(explore_in(&decided, &Env::default()).forks.is_empty());
}

#[test]
fn every_memory_access_splits_on_the_limit_for_symbolic_operands() {
    // Each opcode with its memory operands fresh symbols (GAS): one side of the split on
    // the memory limit halts. An opcode the interpreter wrongly took to leave memory alone
    // would never split there. With concrete operands the access checks the limit itself.
    let memory_ops = [
        0x20, 0x37, 0x39, 0x3c, 0x3e, 0x51, 0x52, 0x53, 0x5e, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xf0,
        0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xfa, 0xfd,
    ];
    for op in memory_ops {
        // The calls get a concrete gas, address (an empty account) and value on top, so
        // only their memory operands are symbolic: a call with a symbolic address and
        // value grows past gigabytes on the side within the limit.
        let concrete_top = match op {
            0xf1 | 0xf2 => 3,
            0xf4 | 0xfa => 2,
            _ => 0,
        };
        let mut code = vec![0x5a; 7 - concrete_top];
        code.extend(std::iter::repeat_n(0x5f, concrete_top));
        code.push(op);
        // Few paths: symbolic sizes and calls would split far past the one split needed.
        let config = Config {
            size_values: 1,
            path_limit: 8,
            ..Config::default()
        };
        let outcomes = outcomes(explore_with(&code, &concrete_env(), &config));
        assert!(
            outcomes.contains(&Outcome::Halted(Halt::MemoryLimit)),
            "opcode {op:#04x}: {outcomes:?}"
        );
    }
}

/// The byte offsets of the `JUMPI`s where both sides went on when `code` ran on symbolic calldata
/// under `config`, and what each path with a witness returns, as in [`witness_words`].
fn forks_and_words(code: &[u8], config: &Config) -> (Vec<usize>, Vec<Vec<U256>>) {
    let mut pool = ExprPool::new();
    let exploration = explore(&mut pool, &Program::decode(code), &Env::default(), config);
    let forked = exploration
        .forks
        .iter()
        .filter(|(_, fork)| fork.both > 0)
        .map(|(&(_, pc), _)| pc.get())
        .collect();
    (forked, words_under_witnesses(&pool, &exploration))
}

fn merging(merge_diamonds: bool) -> Config {
    Config {
        merge_diamonds,
        ..Config::default()
    }
}

/// `x = c ? a : a ^ 1` for `c` the first calldata word and `a` the second, with `fell`
/// and `jumped` run first on each side, on the stack `a, a ^ 1, c`; `jumped` must leave
/// three words, of which the first becomes `a`, and `fell` must leave the stack as it was
/// or never come back. Then a second `JUMPI` on `c`, whose sides each return `x`, `c` and
/// `a`, so no merge joins them: each side's witness tells `c` apart. The first `JUMPI` is
/// at pc 12, and the side that jumps starts at pc `18 + fell.len()`.
fn ternary(fell: &[u8], jumped: &[u8]) -> Vec<u8> {
    let target = u8::try_from(18 + fell.len()).unwrap();
    let join = target + u8::try_from(1 + jumped.len() + 3).unwrap();
    // PUSH1 32 CALLDATALOAD DUP1 PUSH1 1 XOR PUSH0 CALLDATALOAD DUP1 PUSH1 target JUMPI
    let mut code = vec![
        0x60, 0x20, 0x35, 0x80, 0x60, 0x01, 0x18, 0x5f, 0x35, 0x80, 0x60, target, 0x57,
    ];
    // Falls through: fell SWAP2 POP PUSH1 join JUMP, leaving `c, a ^ 1`.
    code.extend_from_slice(fell);
    code.extend([0x91, 0x50, 0x60, join, 0x56]);
    // Jumps: JUMPDEST jumped SWAP1 POP SWAP1, leaving `c, a`.
    code.push(0x5b);
    code.extend_from_slice(jumped);
    code.extend([0x90, 0x50, 0x90]);
    // JUMPDEST PUSH0 MSTORE DUP1 PUSH1 32 MSTORE PUSH1 32 CALLDATALOAD PUSH1 64 MSTORE
    code.extend([
        0x5b, 0x5f, 0x52, 0x80, 0x60, 0x20, 0x52, 0x60, 0x20, 0x35, 0x60, 0x40, 0x52,
    ]);
    // PUSH1 ret JUMPI, then on each side PUSH1 96 PUSH0 RETURN.
    let ret = join + 20;
    code.extend([0x60, ret, 0x57, 0x60, 0x60, 0x5f, 0xf3]);
    code.extend([0x5b, 0x60, 0x60, 0x5f, 0xf3]);
    code
}

/// Checks that each returned `[x, c, a]` has `x` as `pick` chooses it, and that both
/// values of `c` were returned.
fn assert_picked(words: &[Vec<U256>], pick: impl Fn(U256, U256) -> U256) {
    for word in words {
        let [x, c, a] = word[..] else {
            panic!("expected three words, got {word:?}")
        };
        assert_eq!(x, pick(c, a), "c {c:#x}, a {a:#x}");
    }
    assert!(words.iter().any(|word| word[1].is_zero()), "{words:?}");
    assert!(words.iter().any(|word| !word[1].is_zero()), "{words:?}");
}

#[test]
fn a_merged_diamond_is_one_path_whose_words_are_the_side_the_condition_picks() {
    let code = ternary(&[], &[]);
    let pick = |c: U256, a: U256| if c.is_zero() { a ^ U256::from(1u8) } else { a };
    for merge in [false, true] {
        let (forked, words) = forks_and_words(&code, &merging(merge));
        assert_eq!(forked.contains(&12), !merge, "merge {merge}");
        assert_eq!(words.len(), 2, "merge {merge}: {words:?}");
        assert_picked(&words, pick);
    }
}

#[test]
fn a_diamond_inside_a_side_merges_too() {
    // On `a, a ^ 1, c`: SWAP2 DUP1 PUSH1 1 AND PUSH1 32 JUMPI, then POP DUP1 PUSH1 33 JUMP
    // where `a` is even, JUMPDEST where it is odd, then JUMPDEST SWAP2: `a` stays where it
    // is odd and becomes `a ^ 1` where it is even.
    let inner = [
        0x91, 0x80, 0x60, 0x01, 0x16, 0x60, 32, 0x57, 0x50, 0x80, 0x60, 33, 0x56, 0x5b, 0x5b, 0x91,
    ];
    let code = ternary(&[], &inner);
    let pick = |c: U256, a: U256| {
        if !c.is_zero() && a.bit(0) {
            a
        } else {
            a ^ U256::from(1u8)
        }
    };
    let (forked, words) = forks_and_words(&code, &merging(false));
    assert!(forked.contains(&12) && forked.contains(&26));
    assert_eq!(words.len(), 3, "{words:?}");
    assert_picked(&words, pick);
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert!(!forked.contains(&12) && !forked.contains(&26));
    assert_eq!(words.len(), 2, "{words:?}");
    assert_picked(&words, pick);
}

#[test]
fn a_side_that_writes_memory_forks() {
    // PUSH0 PUSH0 MSTORE on the side that jumps: memory changes, so the sides don't merge.
    let code = ternary(&[], &[0x5f, 0x5f, 0x52]);
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert!(forked.contains(&12), "{forked:?}");
    assert_picked(
        &words,
        |c, a| if c.is_zero() { a ^ U256::from(1u8) } else { a },
    );
}

#[test]
fn sides_that_leave_different_constants_merge_and_split_where_one_is_an_offset() {
    // PUSH0 CALLDATALOAD PUSH1 10 JUMPI PUSH1 2 PUSH1 13 JUMP JUMPDEST PUSH1 1 JUMPDEST:
    // `calldata[0] ? 1 : 2`, the JUMPI at pc 4.
    let diamond = [
        0x5f, 0x35, 0x60, 10, 0x57, 0x60, 0x02, 0x60, 13, 0x56, 0x5b, 0x60, 0x01, 0x5b,
    ];
    // PUSH0 MSTORE PUSH0 CALLDATALOAD PUSH1 32 MSTORE PUSH1 64 PUSH0 RETURN: the constant is
    // a stored value, which needs nothing concrete, so the sides merge into an `ite`.
    let stored = [
        diamond.as_slice(),
        &[
            0x5f, 0x52, 0x5f, 0x35, 0x60, 0x20, 0x52, 0x60, 0x40, 0x5f, 0xf3,
        ],
    ]
    .concat();
    let (forked, words) = forks_and_words(&stored, &merging(false));
    assert_eq!(forked, [4]);
    assert_eq!(words.len(), 2, "{words:?}");
    let (forked, words) = forks_and_words(&stored, &merging(true));
    assert_eq!(forked, [] as [usize; 0]);
    let [word] = &words[..] else {
        panic!("expected one path, got {words:?}")
    };
    let [x, c] = word[..] else {
        panic!("expected two words, got {word:?}")
    };
    assert_eq!(
        x,
        U256::from(if c.is_zero() { 2u8 } else { 1u8 }),
        "c {c:#x}"
    );
    // PUSH1 0xff SWAP1 MSTORE PUSH1 64 PUSH0 RETURN: the constant is a memory offset, which
    // the store needs as a value, so the sides don't merge: they fork as without merging.
    let offset = [
        diamond.as_slice(),
        &[0x60, 0xff, 0x90, 0x52, 0x60, 0x40, 0x5f, 0xf3],
    ]
    .concat();
    let (forked, words) = forks_and_words(&offset, &merging(true));
    assert_eq!(forked, [4]);
    let (_, unmerged) = forks_and_words(&offset, &merging(false));
    assert_eq!(words.len(), 2, "{words:?}");
    assert_eq!(words, unmerged);
}

#[test]
fn a_trail_keeps_each_side_of_a_diamond() {
    let config = Config {
        trail: true,
        ..merging(true)
    };
    let (forked, _) = forks_and_words(&ternary(&[], &[]), &config);
    assert!(forked.contains(&12), "{forked:?}");
}

#[test]
fn sides_join_only_at_the_same_instruction() {
    // A JUMPDEST where the side that falls through starts, with the stack the other side
    // starts with at its own JUMPDEST: the sides meet only at the join after both.
    let code = ternary(&[0x5b], &[]);
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert!(!forked.contains(&12), "{forked:?}");
    assert_picked(
        &words,
        |c, a| if c.is_zero() { a ^ U256::from(1u8) } else { a },
    );
}

#[test]
fn sides_join_only_with_as_many_words() {
    // PUSH0 PUSH1 22 JUMP: the side that falls through runs the other side's code with one
    // more word, so it ends with `0`, `c` it stored as `0` and `x = a ^ 1`, and never meets
    // the other side.
    let code = ternary(&[0x5f, 0x60, 22, 0x56], &[]);
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert!(forked.contains(&12), "{forked:?}");
    assert_picked(
        &words,
        |c, a| if c.is_zero() { a ^ U256::from(1u8) } else { a },
    );
}

/// The fewest steps under which every path of `code` returns.
fn fewest_steps(code: &[u8], merge: bool) -> u64 {
    (1..400)
        .find(|&step_limit| {
            let config = Config {
                step_limit,
                ..merging(merge)
            };
            explore(
                &mut ExprPool::new(),
                &Program::decode(code),
                &Env::default(),
                &config,
            )
            .paths
            .iter()
            .all(|path| matches!(path.outcome, Outcome::Halted(Halt::Return(_))))
        })
        .unwrap()
}

#[test]
fn a_merged_path_counts_the_steps_of_the_side_it_keeps() {
    let code = ternary(&[], &[]);
    assert!(fewest_steps(&code, true) <= fewest_steps(&code, false));
}

#[test]
fn a_side_that_stops_part_way_leaves_the_path_as_it_was() {
    // SWAP1, 33 times PUSH0 POP, SWAP1 on the side that falls through: it moves a word,
    // then runs past the instructions a side may run, and the path forks from the stack,
    // instruction and step count it had at the fork.
    let mut fell = vec![0x90];
    fell.extend([0x5f, 0x50].repeat(33));
    fell.push(0x90);
    let code = ternary(&fell, &[]);
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert!(forked.contains(&12), "{forked:?}");
    assert_picked(
        &words,
        |c, a| if c.is_zero() { a ^ U256::from(1u8) } else { a },
    );
    assert!(fewest_steps(&code, true) <= fewest_steps(&code, false));
}

#[test]
fn a_merged_path_keeps_the_assumptions_of_both_sides() {
    // PUSH0 CALLDATALOAD PUSH0 MSTORE PUSH1 32 PUSH0 KECCAK256 PUSH1 32 CALLDATALOAD
    // PUSH1 19 JUMPI: `h`, the hash of the first calldata word, forked on the second. The
    // side that falls through runs DUP1 PUSH1 5 EQ POP, which assumes no input hashes to 5,
    // into JUMPDEST STOP, where the sides merge.
    let code = [
        0x5f, 0x35, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0x20, 0x60, 0x20, 0x35, 0x60, 19, 0x57, 0x80,
        0x60, 0x05, 0x14, 0x50, 0x5b, 0x00,
    ];
    let exploration = explore(
        &mut ExprPool::new(),
        &Program::decode(&code),
        &Env::default(),
        &merging(true),
    );
    let [path] = &exploration.paths[..] else {
        panic!("{} paths", exploration.paths.len())
    };
    assert!(
        path.state
            .created()
            .contains(&Created::PreimageAssumed(pc_of(&code, 13))),
        "{:?}",
        path.state.created()
    );
}

#[test]
fn a_side_that_stops_part_way_leaves_no_assumption_on_the_other() {
    // PUSH0 CALLDATALOAD PUSH0 MSTORE PUSH1 32 PUSH0 KECCAK256 PUSH1 32 CALLDATALOAD
    // PUSH1 81 JUMPI: `h`, the hash of the first calldata word, forked on the second. The
    // side that falls through runs DUP1 PUSH1 5 EQ POP, which assumes no input hashes to 5,
    // then 31 times PUSH0 POP, past the instructions a side may run, into JUMPDEST STOP.
    let mut code = vec![
        0x5f, 0x35, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0x20, 0x60, 0x20, 0x35, 0x60, 81, 0x57, 0x80,
        0x60, 0x05, 0x14, 0x50,
    ];
    code.extend([0x5f, 0x50].repeat(31));
    code.extend([0x5b, 0x00]);
    let exploration = explore(
        &mut ExprPool::new(),
        &Program::decode(&code),
        &Env::default(),
        &merging(true),
    );
    let assumed: Vec<bool> = exploration
        .paths
        .iter()
        .map(|path| {
            path.state
                .created()
                .contains(&Created::PreimageAssumed(pc_of(&code, 13)))
        })
        .collect();
    assert_eq!(assumed.len(), 2);
    assert_eq!(
        assumed.iter().filter(|&&assumed| assumed).count(),
        1,
        "{assumed:?}"
    );
}

#[test]
fn a_backward_jump_forks_so_the_loop_bound_counts_it() {
    // PUSH0 CALLDATALOAD JUMPDEST PUSH0 SWAP1 PUSH1 2 JUMPI JUMPDEST PUSH0 MSTORE PUSH1 32
    // PUSH0 RETURN: the loop runs again once where the first calldata word is nonzero.
    let code = [
        0x5f, 0x35, 0x5b, 0x5f, 0x90, 0x60, 0x02, 0x57, 0x5b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    ];
    let config = Config {
        loop_bound: Some(0),
        ..merging(true)
    };
    let paths = explore(
        &mut ExprPool::new(),
        &Program::decode(&code),
        &Env::default(),
        &config,
    )
    .paths;
    let outcomes: Vec<Outcome> = paths.into_iter().map(|path| path.outcome).collect();
    assert!(
        outcomes.contains(&Outcome::Stuck(Stuck {
            pc: pc_of(&code, 6),
            reason: StuckReason::LoopBound,
        })),
        "{outcomes:?}"
    );
}

/// `x = p && q`, or `p || q`, as Solidity compiles them, for `p = 10 < a` and `q = 10 < b`
/// with `a` and `b` the first two calldata words. Then `JUMPI`s on `q` and on `p`, whose
/// sides each return `x`, `q` and `p`, so every combination has a path of its own. The
/// `JUMPI` of `&&` or `||` is at pc 18, or 17 for `||`.
fn logic(and: bool) -> Vec<u8> {
    // PUSH0 CALLDATALOAD PUSH1 10 LT PUSH1 32 CALLDATALOAD PUSH1 10 LT DUP2 DUP2 SWAP1:
    // `p, q, q, p`.
    let mut code = vec![
        0x5f, 0x35, 0x60, 0x0a, 0x10, 0x60, 0x20, 0x35, 0x60, 0x0a, 0x10, 0x81, 0x81, 0x90,
    ];
    // DUP1 (ISZERO) PUSH1 join JUMPI POP DUP1 JUMPDEST: `p, q, q, x`.
    let join = u8::try_from(code.len() + 4 + usize::from(and) + 2).unwrap();
    code.push(0x80);
    if and {
        code.push(0x15);
    }
    code.extend([0x60, join, 0x57, 0x50, 0x80, 0x5b]);
    // PUSH0 MSTORE PUSH1 32 MSTORE DUP2 PUSH1 64 MSTORE: `x`, `q` and `p` in memory.
    code.extend([0x5f, 0x52, 0x60, 0x20, 0x52, 0x81, 0x60, 0x40, 0x52]);
    // PUSH1 jumped JUMPI, then on each side PUSH1 96 PUSH0 RETURN.
    let returns = |code: &mut Vec<u8>| {
        let jumped = u8::try_from(code.len() + 7).unwrap();
        code.extend([0x60, jumped, 0x57, 0x60, 0x60, 0x5f, 0xf3]);
        code.extend([0x5b, 0x60, 0x60, 0x5f, 0xf3]);
    };
    let jumped = u8::try_from(code.len() + 15).unwrap();
    code.extend([0x60, jumped, 0x57]);
    returns(&mut code);
    code.push(0x5b);
    returns(&mut code);
    code
}

#[test]
fn merged_truth_values_are_the_condition_and_or_or_means() {
    for and in [true, false] {
        let (forked, words) = forks_and_words(&logic(and), &merging(true));
        assert!(!forked.contains(&(17 + usize::from(and))), "{forked:?}");
        let mut seen = Vec::new();
        for word in &words {
            let [x, q, p] = word[..] else {
                panic!("expected three words, got {word:?}")
            };
            let (p, q) = (!p.is_zero(), !q.is_zero());
            let expected = if and { p && q } else { p || q };
            assert_eq!(x, U256::from(u8::from(expected)), "and {and}, p {p}, q {q}");
            seen.push((p, q));
        }
        seen.sort_unstable();
        assert_eq!(
            seen,
            [(false, false), (false, true), (true, false), (true, true)]
        );
    }
}

/// `x = c ? a : a + 1` for `c` the first calldata word and `a` the second, then `used` on
/// `x`, then `x` returned. The `JUMPI` is at pc 7.
fn diamond_then(used: [u8; 2]) -> Vec<u8> {
    // PUSH1 32 CALLDATALOAD PUSH0 CALLDATALOAD PUSH1 11 JUMPI PUSH1 1 ADD JUMPDEST
    let mut code = vec![
        0x60, 0x20, 0x35, 0x5f, 0x35, 0x60, 0x0b, 0x57, 0x60, 0x01, 0x01, 0x5b,
    ];
    code.extend(used);
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend([0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    code
}

#[test]
fn sides_whose_word_is_squared_after_the_join_fork_and_sides_whose_word_is_returned_merge() {
    // DUP1 MUL squares `x`; DUP1 POP leaves it as it is.
    let (forked, words) = forks_and_words(&diamond_then([0x80, 0x02]), &merging(true));
    assert_eq!(forked, [7]);
    assert_eq!(words.len(), 2, "{words:?}");
    let (forked, words) = forks_and_words(&diamond_then([0x80, 0x50]), &merging(true));
    assert_eq!(forked, Vec::<usize>::new());
    assert_eq!(words.len(), 1, "{words:?}");
}

#[test]
fn the_guard_reads_the_differing_words_slot_counted_from_the_top() {
    // PUSH1 32 CALLDATALOAD PUSH1 64 CALLDATALOAD PUSH0 CALLDATALOAD PUSH1 16 JUMPI: `a, d`,
    // then on the side that falls through SWAP1 PUSH1 1 ADD SWAP1: `a + 1, d`.
    // JUMPDEST DUP1 MUL POP PUSH0 MSTORE PUSH1 32 PUSH0 RETURN: `d` is squared and the
    // merged word below it only returned.
    let code = [
        0x60, 0x20, 0x35, 0x60, 0x40, 0x35, 0x5f, 0x35, 0x60, 0x10, 0x57, 0x90, 0x60, 0x01, 0x01,
        0x90, 0x5b, 0x80, 0x02, 0x50, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
    ];
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert_eq!(forked, Vec::<usize>::new());
    assert_eq!(words.len(), 1, "{words:?}");
}

#[test]
fn sides_that_call_one_helper_merge_after_it_returns() {
    // `x = c ? f(a) + 2 : f(a)` for `f(x) = x + 1`, a helper at 36 each side calls with its
    // own return address (14 and 25); the sides meet at 29, where `x` is returned.
    let code = [
        0x60, 0x20, 0x35, 0x5f, 0x35, 0x60, 0x12, 0x57, 0x60, 0x0e, 0x81, 0x60, 0x24, 0x56, 0x5b,
        0x60, 0x1d, 0x56, 0x5b, 0x60, 0x19, 0x81, 0x60, 0x24, 0x56, 0x5b, 0x60, 0x02, 0x01, 0x5b,
        0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x60, 0x01, 0x01, 0x90, 0x56,
    ];
    let (forked, words) = forks_and_words(&code, &merging(false));
    assert_eq!(forked, [7]);
    assert_eq!(words.len(), 2, "{words:?}");
    let (forked, words) = forks_and_words(&code, &merging(true));
    assert_eq!(forked, Vec::<usize>::new());
    assert_eq!(words.len(), 1, "{words:?}");
}

#[test]
fn a_merged_and_pins_what_each_part_pins() {
    // PUSH0 CALLDATALOAD DUP1 PUSH1 5 EQ PUSH1 32 CALLDATALOAD PUSH1 10 LT: `x, p, q` for
    // `p = x == 5` and `q = 10 < b`. SWAP1 DUP1 ISZERO PUSH1 20 JUMPI POP DUP1 JUMPDEST:
    // `x, q, p && q`, merged at 20. PUSH1 25 JUMPI STOP: the side where `p && q` holds goes
    // on with `x` pinned to 5, so JUMPDEST POP PUSH0 RETURN returns 5 bytes, where a size
    // left symbolic would be stuck, with no values to split it on.
    let code = [
        0x5f, 0x35, 0x80, 0x60, 0x05, 0x14, 0x60, 0x20, 0x35, 0x60, 0x0a, 0x10, 0x90, 0x80, 0x15,
        0x60, 0x14, 0x57, 0x50, 0x80, 0x5b, 0x60, 0x19, 0x57, 0x00, 0x5b, 0x50, 0x5f, 0xf3,
    ];
    let config = Config {
        merge_diamonds: true,
        ..unsplit()
    };
    let outcomes = outcomes(explore_with(&code, &Env::default(), &config));
    assert_eq!(outcomes.len(), 2, "{outcomes:?}");
    assert!(
        outcomes.iter().any(|outcome| matches!(
            outcome,
            Outcome::Halted(Halt::Return(ReturnData::Bytes(data))) if data.len() == 5
        )),
        "{outcomes:?}"
    );
}

#[test]
fn a_pin_in_a_callee_reaches_its_callers_stacks() {
    // Callee: PUSH0 CALLDATALOAD PUSH1 5 EQ PUSH1 9 JUMPI STOP JUMPDEST STOP, a fork on
    // `x == 5` for the word the caller passes.
    let callee = [
        0x5f, 0x35, 0x60, 0x05, 0x14, 0x60, 0x09, 0x57, 0x00, 0x5b, 0x00,
    ];
    // Caller: PUSH0 CALLDATALOAD DUP1 PUSH1 64 MSTORE keeps `x` and passes it from memory
    // at 64; PUSH0 PUSH0 PUSH1 32 PUSH1 64 PUSH0 PUSH20 callee GAS CALL POP; then PUSH1 1
    // SWAP1 PUSH0 CREATE STOP creates from offset `x`. Its one byte is a zero, STOP, only
    // where the callee's pin reached the caller's stack and made `x` concrete.
    let mut code = vec![
        0x5f, 0x35, 0x80, 0x60, 0x40, 0x52, 0x5f, 0x5f, 0x60, 0x20, 0x60, 0x40, 0x5f, 0x73,
    ];
    code.extend_from_slice(CALLEE.as_slice());
    code.extend([0x5a, 0xf1, 0x50, 0x60, 0x01, 0x90, 0x5f, 0xf0, 0x00]);
    let env = with_accounts(Env::default(), &[(CALLEE, &callee)]);
    let outcomes = outcomes(explore_with(&code, &env, &unsplit()));
    assert!(
        outcomes.contains(&Outcome::Halted(Halt::Stop)),
        "{outcomes:?}"
    );
}
