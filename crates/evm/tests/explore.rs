//! Forking at symbolic `JUMPI`s: which sides are explored, what each path records, and
//! the limits on how many paths run.

#![allow(
    clippy::panic,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use ouroboros_branch::{Budget, Stage2};
use ouroboros_evm::ReturnData;
use ouroboros_evm::{
    Branches, Config, Env, Exploration, Halt, NoArtifacts, Outcome, Path, Program, State, Stuck,
    StuckReason, TxInput, explore, explore_tx_until,
};
use ouroboros_expr::{Evaluator, ExprPool, Value};

fn explore_with(pool: &mut ExprPool, code: &[u8], config: &Config) -> Exploration {
    let exploration = explore(pool, &Program::decode(code), &Env::default(), config);
    for path in &exploration.paths {
        assert_witness_holds(pool, path);
    }
    exploration
}

fn explored(code: &[u8]) -> (ExprPool, Exploration) {
    let mut pool = ExprPool::new();
    let exploration = explore_with(&mut pool, code, &Config::default());
    (pool, exploration)
}

fn assert_witness_holds(pool: &ExprPool, path: &Path) {
    let Some(witness) = path.state.witness() else {
        return;
    };
    let mut evaluator = Evaluator::new(pool, witness);
    for &constraint in path.state.constraints() {
        assert_eq!(
            evaluator.eval(constraint),
            Value::Bool(true),
            "the witness of {path:?} breaks a constraint"
        );
    }
}

fn outcomes(exploration: &Exploration) -> Vec<Outcome> {
    exploration
        .paths
        .iter()
        .map(|path| path.outcome.clone())
        .collect()
}

fn pc_of(code: &[u8], index: usize) -> ouroboros_evm::Pc {
    Program::decode(code).instrs()[index].pc
}

#[test]
fn a_symbolic_condition_forks_into_both_sides() {
    // CALLVALUE PUSH1 7 JUMPI PUSH0 PUSH0 REVERT JUMPDEST STOP
    let code = [0x34, 0x60, 0x07, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00];
    let (_, exploration) = explored(&code);
    // The side that falls through runs first.
    assert_eq!(
        outcomes(&exploration),
        [
            Outcome::Halted(Halt::Revert(ReturnData::empty())),
            Outcome::Halted(Halt::Stop)
        ]
    );
    for path in &exploration.paths {
        // The calldata bound, then the side taken.
        assert_eq!(path.state.constraints().len(), 2, "{path:?}");
        assert!(path.state.witness().is_some(), "{path:?}");
    }
    assert_eq!(
        exploration.branches,
        Branches {
            feasible: 2,
            infeasible: 0,
            inconclusive: 0,
            stage2: Stage2::default(),
        }
    );
}

#[test]
fn exploration_stops_once_told_to() {
    // CALLVALUE PUSH1 7 JUMPI PUSH0 PUSH0 REVERT JUMPDEST STOP
    let code = [0x34, 0x60, 0x07, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00];
    let (_, all) = explored(&code);
    assert_eq!(all.paths.len(), 2);
    let mut pool = ExprPool::new();
    let env = Env::default();
    let state = State::new(&mut pool, &Program::decode(&code), &env);
    let mut handed = Vec::new();
    let stopped = explore_tx_until(
        &mut pool,
        &state,
        &TxInput::new(&env),
        &Config::default(),
        &NoArtifacts,
        &mut |_, paths| {
            handed = paths.iter().map(|path| path.outcome.clone()).collect();
            !paths.is_empty()
        },
    );
    // The first path to end stops it, so the other side is never followed.
    assert_eq!(handed, outcomes(&stopped));
    assert_eq!(outcomes(&stopped), outcomes(&all)[..1]);
}

/// `stop` is asked before each machine is followed, not only once a path has ended: told
/// to stop at the first fork, the exploration ends before any path does.
#[test]
fn exploration_stops_at_a_fork_before_any_path_ends() {
    // CALLVALUE PUSH1 7 JUMPI PUSH0 PUSH0 REVERT JUMPDEST STOP
    let code = [0x34, 0x60, 0x07, 0x57, 0x5f, 0x5f, 0xfd, 0x5b, 0x00];
    let mut pool = ExprPool::new();
    let env = Env::default();
    let state = State::new(&mut pool, &Program::decode(&code), &env);
    let mut asked = 0;
    let stopped = explore_tx_until(
        &mut pool,
        &state,
        &TxInput::new(&env),
        &Config::default(),
        &NoArtifacts,
        &mut |_, paths| {
            asked += 1;
            assert_eq!(paths.len(), 0);
            asked == 2
        },
    );
    assert_eq!(asked, 2);
    assert_eq!(stopped.paths.len(), 0);
}

#[test]
fn a_selector_branch_gets_a_witness() {
    // PUSH0 CALLDATALOAD PUSH1 0xe0 SHR PUSH4 0xa9059cbb EQ PUSH1 15 JUMPI STOP, and at 15:
    // JUMPDEST STOP. Calldata starts at its maximum size, so repair can change the
    // selector's bytes.
    let code = [
        0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63, 0xa9, 0x05, 0x9c, 0xbb, 0x14, 0x60, 0x0f, 0x57, 0x00,
        0x5b, 0x00,
    ];
    let (_, exploration) = explored(&code);
    assert_eq!(exploration.paths.len(), 2);
    for path in &exploration.paths {
        assert!(path.state.witness().is_some(), "{path:?}");
    }
    assert_eq!(exploration.branches.feasible, 2);
}

#[test]
fn a_side_the_path_rules_out_is_dropped() {
    // CALLVALUE PUSH1 6 JUMPI STOP, and at 6: JUMPDEST CALLVALUE ISZERO PUSH1 13 JUMPI STOP,
    // then at 13: JUMPDEST INVALID. Having jumped, CALLVALUE is nonzero, so ISZERO can't
    // jump to INVALID.
    let code = [
        0x34, 0x60, 0x06, 0x57, 0x00, 0x00, 0x5b, 0x34, 0x15, 0x60, 0x0d, 0x57, 0x00, 0x5b, 0xfe,
    ];
    let (_, exploration) = explored(&code);
    assert_eq!(
        outcomes(&exploration),
        [Outcome::Halted(Halt::Stop), Outcome::Halted(Halt::Stop)]
    );
    assert_eq!(exploration.branches.infeasible, 1);
}

/// CALLVALUE DUP1 MUL PUSH1 2 EQ PUSH1 11 JUMPI STOP ... JUMPDEST INVALID at 11.
const NO_SQUARE_IS_TWO: [u8; 13] = [
    0x34, 0x80, 0x02, 0x60, 0x02, 0x14, 0x60, 0x0b, 0x57, 0x00, 0x00, 0x5b, 0xfe,
];

#[test]
fn stage_2b_drops_a_side_with_a_product_that_stage_1_cannot() {
    let (_, exploration) = explored(&NO_SQUARE_IS_TWO);
    assert_eq!(outcomes(&exploration), [Outcome::Halted(Halt::Stop)]);
    assert_eq!(exploration.branches.infeasible, 1);
}

/// CALLVALUE DUP1 MUL PUSH1 2 EQ ISZERO PUSH1 11 JUMPI INVALID, and at 11: JUMPDEST STOP. The
/// side that jumps, `x·x ≠ 2`, has a witness; the side that falls through, `x·x = 2`, only
/// stage 2B refutes.
const UNLESS_A_SQUARE_IS_TWO: [u8; 13] = [
    0x34, 0x80, 0x02, 0x60, 0x02, 0x14, 0x15, 0x60, 0x0b, 0x57, 0xfe, 0x5b, 0x00,
];

/// The side the cheap stages leave open waits, unchecked, behind the side with a witness,
/// though depth-first order runs it first: stopped at the first path to end, the exploration
/// never pays stage 2B for it. Followed to the end, stage 2B drops it. Without
/// [`Config::defer_unwitnessed`], depth-first order checks it at the fork.
#[test]
fn a_side_left_to_stage_2b_waits_behind_one_with_a_witness() {
    let (_, all) = explored(&UNLESS_A_SQUARE_IS_TWO);
    assert_eq!(outcomes(&all), [Outcome::Halted(Halt::Stop)]);
    assert_eq!(all.branches.infeasible, 1);
    let first = |config: &Config| {
        let mut pool = ExprPool::new();
        let env = Env::default();
        let state = State::new(&mut pool, &Program::decode(&UNLESS_A_SQUARE_IS_TWO), &env);
        explore_tx_until(
            &mut pool,
            &state,
            &TxInput::new(&env),
            config,
            &NoArtifacts,
            &mut |_, paths| !paths.is_empty(),
        )
    };
    let stopped = first(&Config::default());
    assert_eq!(outcomes(&stopped), [Outcome::Halted(Halt::Stop)]);
    assert_eq!(stopped.branches.infeasible, 0, "{:?}", stopped.branches);
    assert_eq!(stopped.branches.stage2.exact, 0, "{:?}", stopped.branches);
    let in_order = first(&Config {
        defer_unwitnessed: false,
        ..Config::default()
    });
    assert_eq!(outcomes(&in_order), [Outcome::Halted(Halt::Stop)]);
    assert_eq!(in_order.branches.infeasible, 1, "{:?}", in_order.branches);
}

/// Behind eight forks, `x·x = 2` for a word of calldata each, is an `INVALID`, which the checker
/// can't rule out with stage 2B off; the other sides loop over the rest of the calldata, which
/// leaves a path waiting at each word. A hunt's paths without a witness take turns all the same,
/// and one goes on past the next such fork: the hunt is at the `INVALID` within 60 steps, with
/// paths still waiting.
#[test]
fn a_hunt_follows_a_path_without_a_witness_while_others_wait() {
    for by_dives in [false, true] {
        follows_a_path_without_a_witness(by_dives);
    }
}

fn follows_a_path_without_a_witness(by_dives: bool) {
    let loop_at = 8 * 12 + 1;
    let mut code = Vec::new();
    for word in 0..8u8 {
        // PUSH1 32·word CALLDATALOAD DUP1 MUL PUSH1 2 EQ ISZERO PUSH1 loop_at JUMPI
        code.extend([
            0x60,
            32 * word,
            0x35,
            0x80,
            0x02,
            0x60,
            0x02,
            0x14,
            0x15,
            0x60,
            loop_at,
            0x57,
        ]);
    }
    code.push(0xfe);
    // JUMPDEST PUSH2 256, then: JUMPDEST DUP1 CALLDATALOAD PUSH1 on JUMPI STOP, and at on:
    // JUMPDEST PUSH1 32 ADD PUSH1 back JUMP
    code.extend([0x5b, 0x61, 0x01, 0x00]);
    code.extend([0x5b, 0x80, 0x35, 0x60, loop_at + 11, 0x57, 0x00]);
    code.extend([0x5b, 0x60, 0x20, 0x01, 0x60, loop_at + 4, 0x56]);
    let config = Config {
        branch_budget: Budget {
            exact: false,
            ..Budget::default()
        },
        hunt: Some(60),
        hunt_unwitnessed: !by_dives,
        hunt_dives: by_dives,
        loop_bound: None,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &code, &config);
    assert!(exploration.dropped > 0);
    assert!(
        outcomes(&exploration).contains(&Outcome::Halted(Halt::InvalidOpcode(0xfe))),
        "{:?}",
        exploration.paths
    );
}

/// Each path of six forks, two of them on what the checker can't decide, returns the sides it took:
/// a hunt by dives with room for all of them ends the paths a proof does, each once.
#[test]
fn a_hunt_by_dives_with_room_for_all_paths_ends_each_once() {
    // PUSH0, the sides so far
    let mut code = vec![0x5f];
    for word in 0..6u8 {
        // PUSH1 1 SHL PUSH1 32·word CALLDATALOAD
        code.extend([0x60, 0x01, 0x1b, 0x60, 32 * word, 0x35]);
        if word % 3 == 1 {
            // DUP1 MUL PUSH1 2 EQ
            code.extend([0x80, 0x02, 0x60, 0x02, 0x14]);
        }
        // PUSH1 next JUMPI PUSH1 1 ADD, and at next: JUMPDEST
        let next = u8::try_from(code.len()).unwrap() + 6;
        code.extend([0x60, next, 0x57, 0x60, 0x01, 0x01, 0x5b]);
    }
    // PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
    code.extend([0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]);
    let ended = |hunt: Option<u64>| {
        let config = Config {
            branch_budget: Budget {
                exact: false,
                ..Budget::default()
            },
            hunt,
            hunt_dives: hunt.is_some(),
            merge_diamonds: false,
            ..Config::default()
        };
        let exploration = explore_with(&mut ExprPool::new(), &code, &config);
        assert_eq!(exploration.dropped, 0);
        let mut ended: Vec<String> = (outcomes(&exploration).iter())
            .map(|outcome| format!("{outcome:?}"))
            .collect();
        ended.sort();
        ended
    };
    let all = ended(None);
    assert_eq!(all.len(), 64);
    assert!(all.windows(2).all(|pair| pair[0] != pair[1]), "{all:?}");
    assert_eq!(ended(Some(10_000)), all);
}

/// The side that runs first loops over the calldata and forks at each word, both ways on into the
/// loop, so none of its paths ever ends; the other is an `INVALID`. A hunt that waited for a path
/// to end would never get there.
#[test]
fn a_hunt_leaves_a_side_whose_paths_do_not_end() {
    // PUSH0 CALLDATALOAD PUSH1 failure JUMPI PUSH1 32
    let mut code = vec![0x5f, 0x35, 0x60, 21, 0x57, 0x60, 0x20];
    // JUMPDEST DUP1 CALLDATALOAD PUSH1 on JUMPI, and at on: JUMPDEST PUSH1 32 ADD PUSH1 back JUMP STOP
    code.extend([0x5b, 0x80, 0x35, 0x60, 13, 0x57]);
    code.extend([0x5b, 0x60, 0x20, 0x01, 0x60, 7, 0x56, 0x00]);
    // At failure: JUMPDEST INVALID
    code.extend([0x5b, 0xfe]);
    let config = Config {
        hunt: Some(400),
        hunt_dives: true,
        loop_bound: None,
        merge_diamonds: false,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &code, &config);
    assert!(exploration.dropped > 0);
    assert_eq!(
        outcomes(&exploration),
        [Outcome::Halted(Halt::InvalidOpcode(0xfe))]
    );
}

#[test]
fn a_side_the_checker_cant_decide_is_explored_without_a_witness() {
    // No square is 2 mod 2^256, but stage 1 can't prove that, and stage 2B is off.
    let config = Config {
        branch_budget: Budget {
            exact: false,
            ..Budget::default()
        },
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &NO_SQUARE_IS_TWO, &config);
    let [fell_through, jumped] = exploration.paths.as_slice() else {
        panic!("expected two paths, got {:?}", exploration.paths);
    };
    assert_eq!(fell_through.outcome, Outcome::Halted(Halt::Stop));
    assert!(fell_through.state.witness().is_some());
    assert_eq!(jumped.outcome, Outcome::Halted(Halt::InvalidOpcode(0xfe)));
    assert_eq!(jumped.state.witness(), None);
    assert_eq!(exploration.branches.inconclusive, 1);
}

/// With recording on, the undecided side is kept with its fork's place: the account the
/// code runs as and the `JUMPI`'s pc, after the path's constraints and its condition.
#[test]
fn an_undecided_side_is_recorded_with_its_fork() {
    let config = Config {
        branch_budget: Budget {
            exact: false,
            ..Budget::default()
        },
        record_inconclusive: true,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &NO_SQUARE_IS_TWO, &config);
    let [side] = exploration.inconclusive.as_slice() else {
        panic!("expected one side, got {:?}", exploration.inconclusive);
    };
    assert_eq!(side.pc.get(), 8, "the JUMPI");
    assert_eq!(side.account, Env::default().address);
    let jumped = exploration
        .paths
        .iter()
        .find(|path| path.outcome == Outcome::Halted(Halt::InvalidOpcode(0xfe)))
        .unwrap();
    assert_eq!(side.side.as_slice(), jumped.state.constraints());
}

#[test]
fn the_taken_side_resolves_its_target() {
    // CALLVALUE CALLER JUMPI STOP: a symbolic target on the side that jumps, in code with
    // no JUMPDEST, so that side's jump is invalid.
    let (_, exploration) = explored(&[0x34, 0x33, 0x57, 0x00]);
    assert_eq!(
        outcomes(&exploration),
        [
            Outcome::Halted(Halt::Stop),
            Outcome::Halted(Halt::InvalidJump)
        ]
    );
    // CALLVALUE CALLER JUMPI STOP JUMPDEST STOP: or jumps to 4.
    let (_, exploration) = explored(&[0x34, 0x33, 0x57, 0x00, 0x5b, 0x00]);
    assert_eq!(
        outcomes(&exploration),
        [
            Outcome::Halted(Halt::Stop),
            Outcome::Halted(Halt::InvalidJump),
            Outcome::Halted(Halt::Stop)
        ]
    );
    // CALLVALUE PUSH0 JUMPI STOP: pc 0 is no JUMPDEST.
    let (_, exploration) = explored(&[0x34, 0x5f, 0x57, 0x00]);
    assert_eq!(
        outcomes(&exploration),
        [
            Outcome::Halted(Halt::InvalidJump),
            Outcome::Halted(Halt::Stop)
        ]
    );
}

/// `n` forks one after another, each on its own calldata word and each rejoining the
/// next, so there are 2^n paths: `PUSH1 32i CALLDATALOAD PUSH1 next JUMPI JUMPDEST`.
fn independent_forks(n: u8) -> Vec<u8> {
    let mut code = Vec::new();
    for i in 0..n {
        let next = u8::try_from(code.len() + 6).unwrap();
        code.extend_from_slice(&[0x60, 32 * i, 0x35, 0x60, next, 0x57, 0x5b]);
    }
    code.push(0x00);
    code
}

#[test]
fn independent_forks_give_every_combination() {
    let (_, exploration) = explored(&independent_forks(3));
    assert_eq!(outcomes(&exploration), vec![Outcome::Halted(Halt::Stop); 8]);
    let mut constraints: Vec<_> = exploration
        .paths
        .iter()
        .map(|path| path.state.constraints().to_vec())
        .collect();
    constraints.sort();
    constraints.dedup();
    assert_eq!(constraints.len(), 8, "every path took different sides");
}

#[test]
fn the_path_limit_reports_the_sides_it_cuts() {
    let code = independent_forks(3);
    let config = Config {
        path_limit: 2,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &code, &config);
    // Fork `i`'s JUMPI is instruction 5i + 3. The first fork starts the second path;
    // after that, every fork follows only its fall-through side and reports the jump as
    // cut. Each cut stands for the paths behind it, so 6 paths cover all 8 combinations.
    let cut = |fork: usize| {
        Outcome::Stuck(Stuck {
            pc: pc_of(&code, 5 * fork + 3),
            reason: StuckReason::PathLimit,
        })
    };
    let stop = Outcome::Halted(Halt::Stop);
    assert_eq!(
        outcomes(&exploration),
        [cut(1), cut(2), stop.clone(), cut(1), cut(2), stop]
    );
}

/// Stage 2B, which runs as the limit cuts the side that jumps, refutes it: the side that falls
/// through is still followed.
#[test]
fn the_path_limit_keeps_the_side_beside_an_infeasible_one() {
    let config = Config {
        path_limit: 1,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &NO_SQUARE_IS_TWO, &config);
    assert_eq!(outcomes(&exploration), [Outcome::Halted(Halt::Stop)]);
    assert_eq!(exploration.branches.infeasible, 1);
}

#[test]
fn the_path_limit_bounds_paths_in_total_not_just_live_ones() {
    // Depth-first search never has more than 5 paths pending over 4 forks, but there are
    // 16 combinations: a limit of 5 must cut some of them.
    let config = Config {
        path_limit: 5,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &independent_forks(4), &config);
    let (cut, finished): (Vec<_>, Vec<_>) = exploration.paths.iter().partition(|path| {
        matches!(
            path.outcome,
            Outcome::Stuck(Stuck {
                reason: StuckReason::PathLimit,
                ..
            })
        )
    });
    assert_eq!(finished.len(), 5);
    assert_ne!(cut.len(), 0);
}

#[test]
fn exploration_is_deterministic() {
    let code = independent_forks(4);
    let (_, first) = explored(&code);
    let (_, second) = explored(&code);
    assert_eq!(first, second);
}

/// `for (i = 0x1000; n > i; i++) {}` with `n` from calldata: a fork at every visit to the
/// loop head. `i` starts above the code so it is never a jump destination.
fn symbolic_loop() -> Vec<u8> {
    vec![
        0x61, 0x10, 0x00, // PUSH2 0x1000
        0x5b, // 3: JUMPDEST, the loop head
        0x80, 0x5f, 0x35, 0x11, // DUP1 PUSH0 CALLDATALOAD GT
        0x60, 0x0c, 0x57, // PUSH1 12 JUMPI
        0x00, // STOP
        0x5b, 0x60, 0x01, 0x01, // 12: JUMPDEST PUSH1 1 ADD
        0x60, 0x03, 0x56, // PUSH1 3 JUMP
    ]
}

#[test]
fn the_loop_bound_cuts_the_side_followed_too_often_and_keeps_every_exit() {
    let code = symbolic_loop();
    let config = Config {
        loop_bound: Some(2),
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &code, &config);
    // Each path counts only the sides it took: the loop exits after 0, 1 and 2 iterations,
    // and the third iteration is cut and reported.
    let stop = Outcome::Halted(Halt::Stop);
    let cut = Outcome::Stuck(Stuck {
        pc: pc_of(&code, 7),
        reason: StuckReason::LoopBound,
    });
    assert_eq!(
        outcomes(&exploration),
        [stop.clone(), stop.clone(), cut, stop]
    );
}

#[test]
fn a_loop_bound_of_zero_follows_no_side_of_a_fork() {
    let code = symbolic_loop();
    let config = Config {
        loop_bound: Some(0),
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &code, &config);
    let cut = Outcome::Stuck(Stuck {
        pc: pc_of(&code, 7),
        reason: StuckReason::LoopBound,
    });
    assert_eq!(outcomes(&exploration), [cut.clone(), cut]);
}

#[test]
fn without_a_loop_bound_the_path_limit_ends_a_symbolic_loop() {
    let config = Config {
        path_limit: 5,
        ..Config::default()
    };
    let exploration = explore_with(&mut ExprPool::new(), &symbolic_loop(), &config);
    assert!(exploration.paths.iter().all(|path| !matches!(
        path.outcome,
        Outcome::Stuck(Stuck {
            reason: StuckReason::LoopBound,
            ..
        })
    )));
    assert_eq!(
        exploration
            .paths
            .iter()
            .filter(|path| path.outcome == Outcome::Halted(Halt::Stop))
            .count(),
        5
    );
}
