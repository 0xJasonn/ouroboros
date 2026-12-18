//! The tracker (`ouroboros_concrete::track`) on small programs run by the interpreter:
//! recursion, whose returns need the shadow stack, a loop's iteration pairs and
//! changing writes, a jump the graph can't resolve, a frame that runs out of gas, and
//! Solar's jump-table dispatch.
//! Each walk goes through the same checks as the fuzz-corpus replay (`walkcheck`), and a
//! walk for pruned ids alone, which takes most branches in one step, must agree with it.

#![allow(
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

#[expect(
    dead_code,
    reason = "the replay's whole-transaction checks; these tests check one frame at a time"
)]
mod walkcheck;

use std::rc::Rc;

use Item::{Label, Op, Push};
use alloy_primitives::{Address, B256, U256, address, hex, keccak256};
use ouroboros_concrete::track::{self, Analysis, Detail, FrameWalk, Lost, WalkEnd};
use ouroboros_concrete::{
    Account, Block, Cmp, Code, Condition, Config, Coverage, Event, Interp, PathId, Record, Run,
    Template, Trace, Tx, TxLists, World,
};
use ouroboros_evm::forge_env::CHEATCODES;
use ouroboros_evm::{Hardfork, Leaf, PathEnd};
use walkcheck::Walks;

const TARGET: Address = address!("0x1000000000000000000000000000000000000001");
const SENDER: Address = address!("0x3000000000000000000000000000000000000003");
const SELECTOR: [u8; 4] = [0x11, 0x22, 0x33, 0x44];

#[derive(Clone, Copy)]
enum Item {
    Op(u8),
    /// `PUSH1` of a label's offset.
    Push(u8),
    /// A `JUMPDEST` the label names.
    Label(u8),
}

const PUSH0: u8 = 0x5f;
const PUSH1: u8 = 0x60;
const CALLDATALOAD: u8 = 0x35;
const JUMP: u8 = 0x56;
const JUMPI: u8 = 0x57;
const JUMPDEST: u8 = 0x5b;
const SSTORE: u8 = 0x55;
const STOP: u8 = 0x00;
const POP: u8 = 0x50;
const DUP1: u8 = 0x80;
const DUP2: u8 = 0x81;
const SWAP1: u8 = 0x90;
const ISZERO: u8 = 0x15;
const SUB: u8 = 0x03;
const EQ: u8 = 0x14;
const SHR: u8 = 0x1c;
const REVERT: u8 = 0xfd;

/// A dispatcher for [`SELECTOR`], then `body` at the function's entry (label 0).
fn assemble(body: &[Item]) -> Vec<u8> {
    let mut items = vec![
        Op(PUSH0),
        Op(CALLDATALOAD),
        Op(PUSH1),
        Op(0xe0),
        Op(SHR),
        Op(0x63),
    ];
    items.extend(SELECTOR.map(Op));
    items.extend([
        Op(EQ),
        Push(0),
        Op(JUMPI),
        Op(PUSH0),
        Op(DUP1),
        Op(REVERT),
        Label(0),
    ]);
    items.extend_from_slice(body);
    lay_out(&items)
}

/// `items` as bytes, each label's offset pushed where it is named.
fn lay_out(items: &[Item]) -> Vec<u8> {
    let size = |item: &Item| match item {
        Op(_) | Label(_) => 1,
        Push(_) => 2,
    };
    let mut at = [0u8; 16];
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
            Push(l) => vec![PUSH1, at[usize::from(l)]],
            Label(_) => vec![JUMPDEST],
        })
        .collect()
}

/// `f(n)` recursing down to 0 (`f(n - 1)` for `n > 0`), then a write.
fn recursion() -> Vec<u8> {
    let (r, f, fr, base) = (1, 2, 3, 4);
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Push(r),
        Op(SWAP1),
        Push(f),
        Op(JUMP),
        Label(r),
        Op(PUSH1),
        Op(1),
        Op(PUSH0),
        Op(SSTORE),
        Op(STOP),
        Label(f),
        Op(DUP1),
        Op(ISZERO),
        Push(base),
        Op(JUMPI),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(SUB),
        Push(fr),
        Op(SWAP1),
        Push(f),
        Op(JUMP),
        Label(fr),
        Op(JUMP),
        Label(base),
        Op(POP),
        Op(JUMP),
    ])
}

/// `for (; n > 0; n--) slot0 = n;`
fn countdown() -> Vec<u8> {
    let (head, end) = (1, 2);
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Label(head),
        Op(DUP1),
        Op(ISZERO),
        Push(end),
        Op(JUMPI),
        Op(DUP1),
        Op(PUSH0),
        Op(SSTORE),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(SUB),
        Push(head),
        Op(JUMP),
        Label(end),
        Op(STOP),
    ])
}

/// A jump to the offset in the argument.
fn computed() -> Vec<u8> {
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Op(JUMP),
        Label(1),
        Op(PUSH1),
        Op(1),
        Op(PUSH0),
        Op(SSTORE),
        Op(STOP),
    ])
}

/// Runs `code` on `argument` with `gas`, slot 0 holding `slot0`.
fn run(code: &[u8], argument: u64, gas: u64, slot0: u64) -> Record {
    let mut input = SELECTOR.to_vec();
    input.extend(U256::from(argument).to_be_bytes::<32>());
    call(code, input, gas, slot0)
}

/// Runs `code` on `input` with `gas`, slot 0 holding `slot0`.
fn call(code: &[u8], input: Vec<u8>, gas: u64, slot0: u64) -> Record {
    let mut world = World::default();
    let mut account = Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka)));
    account.storage.insert(U256::ZERO, U256::from(slot0));
    world.accounts.insert(TARGET, account);
    let mut interp = Interp::new(
        world,
        Block::default(),
        Config::default(),
        Record::default(),
    );
    interp.transact(&Tx {
        caller: SENDER,
        origin: SENDER,
        to: ouroboros_concrete::To::Call(TARGET),
        value: U256::ZERO,
        input,
        gas_price: U256::ZERO,
        gas_limit: gas,
        lists: TxLists::default(),
    });
    interp.rec
}

/// The one frame's walk of `record`, checked as the replay checks walks.
fn walk(analysis: &Analysis, record: &Record) -> FrameWalk {
    let walks = track::walk(
        &record.trace,
        &record.writes,
        |code| (code == TARGET).then_some(analysis),
        Detail::Full,
    );
    let [walk] = walks.as_slice() else {
        panic!("{walks:?}");
    };
    let mut checks = Walks::default();
    checks.frame(walk, B256::ZERO, analysis, "test");
    assert!(checks.bugs.is_empty(), "{:#?}", checks.bugs);
    // A walk for the pruned ids alone, as the coverage walks, without the full numbering.
    let pruned = track::walk(
        &record.trace,
        &record.writes,
        |code| (code == TARGET).then_some(analysis),
        Detail::Pruned,
    );
    let ids = |walk: &FrameWalk| {
        let pieces: Vec<_> = walk.pruned.iter().map(|p| (p.start, p.id, p.end)).collect();
        (walk.function, walk.end, pieces)
    };
    assert_eq!(pruned.iter().map(ids).collect::<Vec<_>>(), vec![ids(walk)]);
    walk.clone()
}

const GAS: u64 = 1_000_000;

#[test]
fn recursion_returns_to_each_calls_continuation_without_jump_events() {
    let code = recursion();
    let analysis = Analysis::new(&code);
    assert_eq!(analysis.functions().len(), 1);
    let mut ids = Vec::new();
    for n in [0, 1, 3] {
        let record = run(&code, n, GAS, 0);
        let walked = walk(&analysis, &record);
        assert_eq!(walked.end, WalkEnd::Complete, "{n}");
        assert_eq!(walked.function, Some(0));
        // Without any jump event the shadow stack alone picks every return.
        let mut stripped = record;
        stripped
            .trace
            .retain(|event| !matches!(event, Event::Jump { .. }));
        assert_eq!(walk(&analysis, &stripped), walked, "{n}");
        ids.push(walked.full.iter().map(|piece| piece.id).collect::<Vec<_>>());
    }
    // Depths 0, 1 and 3 take different paths; 3 goes round the inner copy's back edge.
    assert_ne!(ids[0], ids[1]);
    assert!(ids[2].len() > ids[1].len(), "{ids:?}");
}

#[test]
fn a_loop_pairs_its_iterations_and_reports_the_writes_that_change_their_slot() {
    let code = countdown();
    let analysis = Analysis::new(&code);
    let walked = walk(&analysis, &run(&code, 3, GAS, 0));
    assert_eq!(walked.end, WalkEnd::Complete);
    // Entry to the first back edge, two more iterations, and the head to the exit.
    let ends: Vec<PathEnd> = walked.pruned.iter().map(|piece| piece.end).collect();
    assert_eq!(ends.len(), 4, "{ends:?}");
    assert_eq!(ends[3], PathEnd::Leaf(Leaf::Exit));
    let pairs = track::iteration_pairs(&walked.pruned);
    assert_eq!(pairs.len(), 2, "{pairs:?}");
    assert_eq!(
        pairs[0].2, pairs[1].1,
        "consecutive pairs share an iteration"
    );
    assert_eq!(walked.changing_writes.len(), 3);
    // Slot 0 already holding 3: the first write leaves it as it was.
    let unchanged = walk(&analysis, &run(&code, 3, GAS, 3));
    assert_eq!(unchanged.changing_writes.len(), 2);
    assert_eq!(unchanged.changing_writes, walked.changing_writes[1..]);
}

#[test]
fn a_jump_the_graph_cannot_resolve_ends_the_walk_as_unknown() {
    let code = computed();
    let analysis = Analysis::new(&code);
    let dest = code.iter().rposition(|&b| b == JUMPDEST).unwrap();
    let walked = walk(&analysis, &run(&code, u64::try_from(dest).unwrap(), GAS, 0));
    let WalkEnd::Lost(Lost::Unresolved { pc }) = walked.end else {
        panic!("{walked:?}");
    };
    assert_eq!(code[pc as usize], JUMP);
    assert_eq!(
        walked.full.last().map(|piece| piece.end),
        Some(PathEnd::Leaf(Leaf::Unresolved))
    );
}

#[test]
fn a_frame_out_of_gas_mid_loop_is_aborted() {
    let code = countdown();
    let analysis = Analysis::new(&code);
    let record = run(&code, 1000, 60_000, 0);
    assert!(
        record.trace.contains(&Event::Exit { success: false }),
        "{:?}",
        record.trace.last()
    );
    assert_eq!(walk(&analysis, &record).end, WalkEnd::Aborted);
}

/// A branch on the argument's low bit whose sides meet before a write: no target depends
/// on it, so pruning keeps one side.
fn irrelevant_diamond() -> Vec<u8> {
    let (odd, join) = (1, 2);
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Op(PUSH1),
        Op(1),
        Op(0x16), // AND
        Push(odd),
        Op(JUMPI),
        Push(join),
        Op(JUMP),
        Label(odd),
        Label(join),
        Op(PUSH1),
        Op(1),
        Op(PUSH0),
        Op(SSTORE),
        Op(STOP),
    ])
}

#[test]
fn runs_differing_only_at_an_irrelevant_branch_share_their_pruned_id() {
    let code = irrelevant_diamond();
    let analysis = Analysis::new(&code);
    let [odd, even] = [1, 2].map(|argument| walk(&analysis, &run(&code, argument, GAS, 0)));
    for walked in [&odd, &even] {
        assert_eq!(walked.end, WalkEnd::Complete);
    }
    let ids = |pieces: &[track::Piece]| pieces.iter().map(|piece| piece.id).collect::<Vec<_>>();
    assert_ne!(ids(&odd.full), ids(&even.full));
    assert_eq!(ids(&odd.pruned), ids(&even.pruned));
    assert_eq!(analysis.functions()[0].pruned.total(), 1);
}

#[test]
fn a_jump_somewhere_the_graph_does_not_go_loses_the_walk() {
    let code = recursion();
    let analysis = Analysis::new(&code);
    let mut record = run(&code, 1, GAS, 0);
    let jump = record
        .trace
        .iter_mut()
        .find_map(|event| match event {
            Event::Jump { to, .. } => Some(to),
            Event::Enter(_)
            | Event::EnterInit(_)
            | Event::Exit { .. }
            | Event::Branch { .. }
            | Event::Store { .. } => None,
        })
        .expect("a jump event");
    *jump += 1;
    let walks = track::walk(
        &record.trace,
        &record.writes,
        |_| Some(&analysis),
        Detail::Full,
    );
    assert!(
        matches!(walks[0].end, WalkEnd::Lost(Lost::Mismatch { .. })),
        "{walks:?}"
    );
}

#[test]
fn a_frame_must_end_at_the_leaf_its_outcome_names() {
    let code = assemble(&[Op(PUSH0), Op(DUP1), Op(REVERT)]);
    let analysis = Analysis::new(&code);
    let mut record = run(&code, 0, GAS, 0);
    assert_eq!(walk(&analysis, &record).end, WalkEnd::Complete);
    for event in &mut record.trace {
        if let Event::Exit { success } = event {
            *success = true;
        }
    }
    let walks = track::walk(
        &record.trace,
        &record.writes,
        |_| Some(&analysis),
        Detail::Full,
    );
    assert!(
        matches!(walks[0].end, WalkEnd::Lost(Lost::Mismatch { .. })),
        "{walks:?}"
    );
}

/// The selector of [`shared_guard`]'s function that reverts whatever its guard does.
const REVERTS: [u8; 4] = [0x55, 0x66, 0x77, 0x88];

/// Two functions calling one guard, which reverts on a zero argument: [`SELECTOR`]'s writes
/// and stops after it, so the guard decides whether the write runs, and [`REVERTS`]'s
/// reverts after it, so the guard decides nothing there.
fn shared_guard() -> Vec<u8> {
    let (writes, reverts, guard, wrote, reverted, zero) = (0, 1, 2, 3, 4, 5);
    let mut items = vec![
        Op(PUSH0),
        Op(CALLDATALOAD),
        Op(PUSH1),
        Op(0xe0),
        Op(SHR),
        Op(DUP1),
        Op(0x63),
    ];
    items.extend(SELECTOR.map(Op));
    items.extend([Op(EQ), Push(writes), Op(JUMPI), Op(0x63)]);
    items.extend(REVERTS.map(Op));
    items.extend([
        Op(EQ),
        Push(reverts),
        Op(JUMPI),
        Op(PUSH0),
        Op(DUP1),
        Op(REVERT),
        Label(writes),
        Push(wrote),
        Push(guard),
        Op(JUMP),
        Label(wrote),
        Op(PUSH1),
        Op(1),
        Op(PUSH0),
        Op(SSTORE),
        Op(STOP),
        Label(reverts),
        Push(reverted),
        Push(guard),
        Op(JUMP),
        Label(reverted),
        Op(PUSH0),
        Op(DUP1),
        Op(REVERT),
        Label(guard),
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Op(ISZERO),
        Push(zero),
        Op(JUMPI),
        Op(JUMP),
        Label(zero),
        Op(PUSH0),
        Op(DUP1),
        Op(REVERT),
    ]);
    lay_out(&items)
}

#[test]
fn a_branch_relevant_in_only_some_functions_is_never_novel() {
    let code = shared_guard();
    let analysis = Analysis::new(&code);
    assert_eq!(analysis.functions().len(), 2);
    let guard = code.iter().rposition(|&op| op == JUMPI).unwrap();
    // The guard's side is in the writing function's pruned id and not in the other's.
    let ids = |selector: [u8; 4], argument: u64| {
        let mut input = selector.to_vec();
        input.extend(U256::from(argument).to_be_bytes::<32>());
        let walked = walk(&analysis, &call(&code, input, GAS, 0));
        walked
            .pruned
            .iter()
            .map(|piece| piece.id)
            .collect::<Vec<_>>()
    };
    assert_ne!(ids(SELECTOR, 0), ids(SELECTOR, 1));
    assert_eq!(ids(REVERTS, 0), ids(REVERTS, 1));
    // So no side of it is new coverage wherever a call takes it, and neither is new.
    assert!(!analysis.relevant_branches().contains(guard));
    let (world, _) = traced(&code, TARGET, 1, 0);
    let novelty = Coverage::default().novelty(&world);
    assert!(!novelty.side(TARGET, guard, true) && !novelty.side(TARGET, guard, false));
}

/// An internal function `g` (a write) called from two sites, then `STOP`.
fn called_twice() -> Vec<u8> {
    let (r1, r2, g) = (1, 2, 3);
    assemble(&[
        Push(r1),
        Push(g),
        Op(JUMP),
        Label(r1),
        Push(r2),
        Push(g),
        Op(JUMP),
        Label(r2),
        Op(STOP),
        Label(g),
        Op(PUSH1),
        Op(1),
        Op(PUSH0),
        Op(SSTORE),
        Op(JUMP),
    ])
}

#[test]
fn a_jump_reported_on_its_second_visit_only_is_matched_to_that_visit() {
    let code = called_twice();
    let analysis = Analysis::new(&code);
    let record = run(&code, 0, GAS, 0);
    let ret = u32::try_from(code.iter().rposition(|&b| b == JUMP).unwrap()).unwrap();
    let is_return = |event: &Event| matches!(event, Event::Jump { pc, .. } if *pc == ret);
    let walked = walk(&analysis, &record);
    assert_eq!(walked.end, WalkEnd::Complete);
    let mut none = record;
    none.trace.retain(|event| !is_return(event));
    assert_eq!(walk(&analysis, &none), walked);
    // The interpreter reports a jump the graph resolves on some visits only: here the
    // second return, to `r2`, the third `JUMPDEST`, with no event between it and the exit.
    let r2 = code
        .iter()
        .enumerate()
        .filter(|&(_, &b)| b == JUMPDEST)
        .nth(2)
        .unwrap()
        .0;
    let mut second_only = none.clone();
    let exit = second_only.trace.len() - 1;
    assert!(matches!(
        second_only.trace[exit],
        Event::Exit { success: true }
    ));
    second_only.trace.insert(
        exit,
        Event::Jump {
            pc: ret,
            to: u32::try_from(r2).unwrap(),
        },
    );
    assert_eq!(walk(&analysis, &second_only), walked);
}

/// The world and trace `code` at `at` leaves, run on `argument` with slot 0 holding `slot0`.
fn traced(code: &[u8], at: Address, argument: u64, slot0: u64) -> (World, Trace) {
    let mut world = World::default();
    let mut account = Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka)));
    account.storage.insert(U256::ZERO, U256::from(slot0));
    world.accounts.insert(at, account);
    let mut interp = Interp::new(world, Block::default(), Config::default(), Trace::default());
    let mut input = SELECTOR.to_vec();
    input.extend(U256::from(argument).to_be_bytes::<32>());
    interp.transact(&Tx {
        caller: SENDER,
        origin: SENDER,
        to: ouroboros_concrete::To::Call(at),
        value: U256::ZERO,
        input,
        gas_price: U256::ZERO,
        gas_limit: GAS,
        lists: TxLists::default(),
    });
    (
        std::mem::take(&mut interp.world),
        std::mem::take(&mut interp.rec),
    )
}

/// Whether `code` at `at`, run on `argument` with slot 0 holding `slot0`, adds to
/// `coverage`, keeping what it adds if `keep` and forgetting it otherwise.
fn adds(
    coverage: &mut Coverage,
    code: &[u8],
    at: Address,
    argument: u64,
    slot0: u64,
    keep: bool,
) -> bool {
    let (world, trace) = traced(code, at, argument, slot0);
    let adds = coverage.adds(&world, &trace, &[], &[]);
    if keep {
        coverage.keep();
    } else {
        coverage.forget();
    }
    adds
}

#[test]
fn a_call_adds_coverage_with_a_path_or_a_changed_slot_no_kept_call_had() {
    let code = countdown();
    let other = address!("0x1000000000000000000000000000000000000002");
    let mut coverage = Coverage::default();
    // No iteration: the entry to the exit, and no write.
    assert!(adds(&mut coverage, &code, TARGET, 0, 0, true));
    assert!(!adds(&mut coverage, &code, TARGET, 0, 0, true));
    assert_eq!((coverage.paths(), coverage.slots()), (1, 0));
    // One iteration writing over the value already there: new paths, no changed slot.
    assert!(adds(&mut coverage, &code, TARGET, 1, 1, true));
    assert_eq!((coverage.paths(), coverage.slots()), (3, 0));
    // The same paths changing slot 0.
    assert!(adds(&mut coverage, &code, TARGET, 1, 0, true));
    assert_eq!((coverage.paths(), coverage.slots()), (3, 1));
    assert!(!adds(&mut coverage, &code, TARGET, 1, 5, true));
    // Two iterations: the head to the back edge is new.
    assert!(adds(&mut coverage, &code, TARGET, 2, 0, true));
    assert!(!adds(&mut coverage, &code, TARGET, 7, 0, true));
    // The same code at another account, as a handler's `new` deploys it each call, is the
    // same program: it shares the paths and the slots.
    assert!(!adds(&mut coverage, &code, other, 1, 0, true));
    assert_eq!(coverage.slots(), 1);
    // What a call adds counts only once kept.
    assert!(adds(&mut coverage, &gates(), other, 2, 0, false));
    assert!(adds(&mut coverage, &gates(), other, 2, 0, true));
    assert!(!adds(&mut coverage, &gates(), other, 2, 0, true));
    assert_eq!(coverage.slots(), 2);
    // A call forgotten leaves nothing behind for the next one.
    let third = address!("0x1000000000000000000000000000000000000003");
    assert!(adds(&mut coverage, &recursion(), third, 0, 0, false));
    assert!(!adds(&mut coverage, &code, TARGET, 0, 0, true));
    // Calls kept together: each says whether it added, and all of it counts at the keep.
    let fourth = address!("0x1000000000000000000000000000000000000004");
    let fifth = address!("0x1000000000000000000000000000000000000005");
    let before = coverage.slots();
    for (code, at) in [(irrelevant_diamond(), fourth), (called_twice(), fifth)] {
        let (world, trace) = traced(&code, at, 1, 0);
        assert!(coverage.adds(&world, &trace, &[], &[]));
        assert!(!coverage.adds(&world, &trace, &[], &[]), "already staged");
    }
    coverage.keep();
    assert_eq!(coverage.slots(), before + 2);
    // Paths staged once, and the last call's findings retracted while the ones before it
    // stay.
    let sixth = address!("0x1000000000000000000000000000000000000006");
    let (world, trace) = traced(&recursion(), sixth, 1, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    assert!(!coverage.adds(&world, &trace, &[], &[]), "already staged");
    let paths = coverage.paths();
    let (world, trace) = traced(&recursion(), sixth, 3, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    coverage.retract();
    coverage.keep();
    let (world, trace) = traced(&recursion(), sixth, 3, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]), "retracted");
    coverage.forget();
    let (world, trace) = traced(&recursion(), sixth, 1, 0);
    assert!(!coverage.adds(&world, &trace, &[], &[]), "kept");
    assert!(coverage.paths() > paths);
    // Value keys stage, dedupe, retract and keep as the rest do.
    let (world, trace) = traced(&code, TARGET, 0, 0);
    let low = (TARGET, 0, u32::MAX, 0);
    let high = (TARGET, 0, u32::MAX, 2);
    assert!(coverage.adds(&world, &trace, &[low], &[]));
    assert!(
        !coverage.adds(&world, &trace, &[low], &[]),
        "already staged"
    );
    assert!(coverage.adds(&world, &trace, &[high], &[]));
    coverage.retract();
    coverage.keep();
    assert_eq!(coverage.values(), 1);
    assert!(!coverage.adds(&world, &trace, &[low], &[]));
    assert!(coverage.adds(&world, &trace, &[high], &[]));
    coverage.forget();
}

/// Writes, under `k` the argument, `m[k]` and the next slot, a field of the entry, of the
/// mapping `m` at slot 3, then `n[k]` of the mapping `n` that `m[k]` holds.
fn mapping_entries() -> Vec<u8> {
    vec![
        // mstore(0, k); mstore(32, 3); sstore(keccak256(0, 64), 1)
        0x60, 0x04, 0x35, 0x5f, 0x52, 0x60, 0x03, 0x60, 0x20, 0x52, 0x60, 0x01, 0x60, 0x40, 0x5f,
        0x20, 0x55, //
        // sstore(keccak256(0, 64) + 1, 1)
        0x60, 0x01, 0x60, 0x40, 0x5f, 0x20, 0x60, 0x01, 0x01, 0x55, //
        // mstore(32, keccak256(0, 64)); sstore(keccak256(0, 64), 1)
        0x60, 0x40, 0x5f, 0x20, 0x60, 0x20, 0x52, 0x60, 0x01, 0x60, 0x40, 0x5f, 0x20, 0x55, 0x00,
    ]
}

/// A mapping's entries count as one: a call writing the entry under a fresh key, as each new
/// vault or nonce is, adds nothing once a kept call wrote another entry. Its entries' fields
/// and a nested mapping's entries count with it, under its slot, and hashed slots no lookup
/// explains, as an array's elements, as one under their program; slots the layout places
/// still count each.
#[test]
fn a_mapping_s_entries_count_as_one_changed_slot() {
    let other = address!("0x1000000000000000000000000000000000000002");
    // `sstore(calldataload(4) + 2**120, 1)`.
    let mut element = vec![0x60, 0x01, 0x60, 0x04, 0x35, 0x6f, 0x01];
    element.extend([0; 15]);
    element.extend([0x01, 0x55, 0x00]);
    let mut coverage = Coverage::default();
    for (code, at) in [(mapping_entries(), TARGET), (element, other)] {
        let before = coverage.slots();
        assert!(adds(&mut coverage, &code, at, 7, 0, true));
        assert_eq!(coverage.slots(), before + 1);
        for argument in 8..20 {
            assert!(
                !adds(&mut coverage, &code, at, argument, 0, true),
                "{argument}"
            );
        }
    }
    let (world, _) = traced(&mapping_entries(), TARGET, 7, 0);
    let novelty = coverage.novelty(&world);
    assert!(!novelty.slot(TARGET, U256::MAX));
    assert!(novelty.slot(TARGET, U256::from(5)));
    // Slot 0 of another program, written over a value it didn't hold, is new.
    assert!(adds(&mut coverage, &countdown(), TARGET, 1, 0, true));
    assert_eq!(coverage.slots(), 3);
}

/// Two checks on the argument: 0 reverts at the first, 1 at the second, and any other value
/// is written to slot 0.
fn gates() -> Vec<u8> {
    let (past_first, second) = (1, 2);
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Op(DUP1),
        Push(past_first),
        Op(JUMPI),
        Op(PUSH0),
        Op(DUP1),
        Op(REVERT),
        Label(past_first),
        Op(DUP1),
        Op(PUSH1),
        Op(1),
        Op(EQ),
        Push(second),
        Op(JUMPI),
        Op(PUSH0),
        Op(SSTORE),
        Op(STOP),
        Label(second),
        Op(PUSH0),
        Op(DUP1),
        Op(REVERT),
    ])
}

#[test]
fn a_folded_slot_is_no_coverage_of_its_own() {
    let code = gates();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 2, 0);
    assert!(
        coverage.adds(&world, &trace, &[], &[(TARGET, U256::ZERO)]),
        "its path"
    );
    coverage.keep();
    assert_eq!((coverage.paths(), coverage.slots()), (1, 0));
    let (world, trace) = traced(&code, TARGET, 3, 0);
    assert!(!coverage.adds(&world, &trace, &[], &[(TARGET, U256::ZERO)]));
    assert!(coverage.adds(&world, &trace, &[], &[]), "the slot unfolded");
    coverage.forget();
}

/// A failed call's path counts as reached from the state it ran from, and each path no call
/// ran names where the closest call left it: after a call stopped at the first guard, the
/// first `JUMPI`'s jump; after one stopped at the second, the second's fall-through, one
/// shared branch in.
#[test]
fn the_frontier_names_the_branch_where_the_closest_call_left_each_path() {
    let code = gates();
    let jumpis: Vec<u32> = (0..code.len())
        .filter(|&pc| code[pc] == JUMPI)
        .map(|pc| u32::try_from(pc).unwrap())
        .collect();
    // The dispatcher's, then the two guards'.
    let [_, first, second] = jumpis[..] else {
        panic!("{jumpis:?}");
    };
    let mut coverage = Coverage::default();
    coverage.record_reach();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(3, 10));
    // The same paths from the same state again: the first call stays their call.
    coverage.ran(&world, &trace);
    assert!(!coverage.reached_from(3, 20));
    let frontier = coverage.frontier(None);
    let [function] = &frontier[..] else {
        panic!("{frontier:?}");
    };
    // Of the three ids, two end at the guards' reverts; the call stopped at the first ran one.
    assert_eq!(
        (
            function.total,
            function.non_reverting,
            function.reached_non_reverting
        ),
        (3, 1, 0)
    );
    assert!(function.enumerated >= function.total && function.listed);
    assert_eq!(coverage.code_index(keccak256(&code)), Some(function.code));
    assert_eq!(coverage.code(function.code), Some(&code[..]));
    assert_eq!(coverage.code(function.code + 1), None);
    assert_eq!(coverage.code_index(B256::ZERO), None);
    let [
        Run {
            state: 3,
            id: at_first,
            call: 10,
        },
    ] = function.reached[..]
    else {
        panic!("{function:?}");
    };
    assert_eq!(function.gaps.len(), 2);
    for gap in &function.gaps {
        let (run, flip) = gap.closest.unwrap();
        assert_eq!((run.state, run.id, run.call), (3, at_first, 10));
        assert_eq!((flip.pc, flip.side, flip.prefix), (first, 0, 0), "{gap:?}");
    }
    let (world, trace) = traced(&code, TARGET, 1, 0);
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(5, 11));
    let frontier = coverage.frontier(None);
    let [function] = &frontier[..] else {
        panic!("{frontier:?}");
    };
    let by = |state: u32| {
        let ids: Vec<u64> = function
            .reached
            .iter()
            .filter(|run| run.state == state)
            .map(|run| run.id)
            .collect();
        ids
    };
    assert_eq!((by(3), function.reached.len()), (vec![at_first], 2));
    let [at_second] = by(5)[..] else {
        panic!("{function:?}");
    };
    let [gap] = function.gaps[..] else {
        panic!("{function:?}");
    };
    assert_eq!(gap.end, Some(PathEnd::Leaf(Leaf::Exit)));
    let (run, flip) = gap.closest.unwrap();
    assert_eq!((run.state, run.id, run.call), (5, at_second, 11));
    assert_eq!((flip.pc, flip.side, flip.prefix), (second, 1, 1));
    // From state 3 alone, the second guard is a gap again, and the exit's closest call is
    // still the one stopped at the first.
    let frontier = coverage.frontier(Some(3));
    let [function] = &frontier[..] else {
        panic!("{frontier:?}");
    };
    assert_eq!((function.reached.len(), function.gaps.len()), (1, 2));
    assert!(
        function
            .gaps
            .iter()
            .all(|gap| gap.closest.unwrap().1.pc == first)
    );
    // A call that gets through reaches the exit: no gap is left.
    let (world, trace) = traced(&code, TARGET, 2, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    coverage.reached_from(5, 12);
    let frontier = coverage.frontier(None);
    let [function] = &frontier[..] else {
        panic!("{frontier:?}");
    };
    assert_eq!((function.reached.len(), function.gaps.len()), (3, 0));
    assert_eq!(
        (function.non_reverting, function.reached_non_reverting),
        (1, 1)
    );
    // Each id's end, looked up alone, says which reverted.
    let ends: Vec<Option<PathEnd>> = function
        .reached
        .iter()
        .map(|run| coverage.end(function.code, function.function, run.id))
        .collect();
    let guards = ends
        .iter()
        .filter(|&&end| end == Some(PathEnd::Leaf(Leaf::Guard)))
        .count();
    assert_eq!((ends.len(), guards), (3, 2), "{ends:?}");
}

/// A path keeps the first call from each of its 64 lowest states: a higher state's call
/// running the same paths then names none, and a lower one's takes the highest's place, so
/// the frontier holds calls by path, not by state and path, however many states a campaign
/// holds. It takes the lowest state's; once that state is dropped, the next stands in, and a
/// new state's call has room again.
#[test]
fn a_path_keeps_the_calls_of_its_64_lowest_states() {
    let code = gates();
    let mut coverage = Coverage::default();
    coverage.record_reach();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    for state in 3..100 {
        coverage.ran(&world, &trace);
        assert_eq!(
            coverage.reached_from(state, state + 10),
            state < 67,
            "{state}"
        );
    }
    let calls = |coverage: &Coverage| -> Vec<u32> {
        let frontier = coverage.frontier(None);
        let [function] = &frontier[..] else {
            panic!("{frontier:?}");
        };
        function.reached.iter().map(|run| run.call).collect()
    };
    assert_eq!(calls(&coverage), [13]);
    // A lower state's call makes the highest's make way.
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(1, 11));
    assert_eq!(calls(&coverage), [11]);
    let mut reaching: Vec<u32> = coverage.reaching_calls().collect();
    reaching.sort_unstable();
    reaching.dedup();
    assert_eq!(
        reaching,
        std::iter::once(11).chain(13..76).collect::<Vec<u32>>()
    );
    coverage.retain_reach(|state, _| state != 1 && state != 3);
    assert_eq!(calls(&coverage), [14]);
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(2, 20));
    assert_eq!(calls(&coverage), [20]);
}

/// A path stands under every state whose call ran it, the lowest first, each with its call's
/// name, as the frontier knows it by code, function and id; with no reach recorded, none does.
#[test]
fn the_reach_lists_each_paths_states_and_calls() {
    let code = gates();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.ran(&world, &trace);
    assert!(!coverage.reached_from(1, 10));
    assert_eq!(coverage.reaching().count(), 0);
    coverage.record_reach();
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(7, 70));
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(2, 20));
    let reaching: Vec<(PathId, Vec<(u32, u32)>)> = coverage
        .reaching()
        .map(|(key, runs)| (key, runs.to_vec()))
        .collect();
    let frontier = coverage.frontier(None);
    let [function] = &frontier[..] else {
        panic!("{frontier:?}");
    };
    let [run] = function.reached[..] else {
        panic!("{function:?}");
    };
    assert_eq!(
        reaching,
        [(
            (function.code, function.function, run.id),
            vec![(2, 20), (7, 70)]
        )]
    );
}

/// The last call's paths show, as the frontier knows them, until a state takes them; with no
/// reach recorded, none do.
#[test]
fn the_last_calls_paths_show_until_a_state_takes_them() {
    let code = gates();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.ran(&world, &trace);
    assert_eq!(coverage.last_paths().count(), 0);
    coverage.record_reach();
    coverage.ran(&world, &trace);
    let last: Vec<PathId> = coverage.last_paths().collect();
    assert!(coverage.reached_from(7, 70));
    assert_eq!(coverage.last_paths().count(), 0);
    let reaching: Vec<PathId> = coverage.reaching().map(|(key, _)| key).collect();
    assert_eq!((last.len(), &last), (1, &reaching));
}

/// Functions come in the order the lowest states reached them, whatever order their code
/// was met in: the directed calls line gaps up in that order.
#[test]
fn the_frontier_lists_functions_by_the_lowest_state_that_reached_them() {
    let other = address!("0x1000000000000000000000000000000000000002");
    let mut coverage = Coverage::default();
    coverage.record_reach();
    for (code, at, state) in [(gates(), TARGET, 5), (countdown(), other, 2)] {
        let (world, trace) = traced(&code, at, 0, 0);
        coverage.ran(&world, &trace);
        assert!(coverage.reached_from(state, state));
    }
    let frontier = coverage.frontier(None);
    let states: Vec<u32> = frontier
        .iter()
        .map(|function| function.reached[0].state)
        .collect();
    assert_eq!(states, [2, 5], "{frontier:?}");
}

/// Dropping the paths a call ran from a state that is gone leaves each gap's closest call
/// among the calls still kept.
#[test]
fn the_frontier_forgets_the_calls_whose_reach_is_dropped() {
    let code = gates();
    let mut coverage = Coverage::default();
    coverage.record_reach();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(3, 10));
    let (world, trace) = traced(&code, TARGET, 1, 0);
    coverage.ran(&world, &trace);
    assert!(coverage.reached_from(5, 11));
    coverage.retain_reach(|state, call| (state, call) != (5, 11));
    let frontier = coverage.frontier(None);
    let [function] = &frontier[..] else {
        panic!("{frontier:?}");
    };
    assert!(
        function
            .reached
            .iter()
            .all(|run| (run.state, run.call) == (3, 10)),
        "{function:?}"
    );
    assert_eq!(function.gaps.len(), 2, "{function:?}");
    assert!(
        function
            .gaps
            .iter()
            .all(|gap| gap.closest.is_some_and(|(run, _)| run.call == 10)),
        "{function:?}"
    );
}

/// Paths that start at different nodes, a loop's entry and its head, have no point where one
/// leaves the other.
#[test]
fn paths_from_different_starts_have_no_flip() {
    let analysis = Analysis::new(&countdown());
    let [function] = analysis.functions() else {
        panic!("{} functions", analysis.functions().len());
    };
    assert_eq!(function.pruned.starts().count(), 2);
    let ids = 0..function.pruned.total();
    let path = |id: u64| function.pruned.decode(id).unwrap();
    let start = |id: u64| path(id).start;
    for target in ids.clone() {
        assert_eq!(
            analysis.flip(0, &path(target), &path(target)),
            None,
            "the same path"
        );
        for reached in ids
            .clone()
            .filter(|&reached| start(reached) != start(target))
        {
            assert_eq!(
                analysis.flip(0, &path(target), &path(reached)),
                None,
                "{target} {reached}"
            );
        }
    }
}

/// Unless asked for, calls leave no frontier.
#[test]
fn no_frontier_is_kept_unless_asked_for() {
    let code = gates();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.ran(&world, &trace);
    assert!(adds(&mut coverage, &code, TARGET, 2, 0, true));
    assert!(!coverage.reached_from(0, 0));
    assert!(coverage.frontier(None).is_empty());
}

/// Code that pushes `value` as a constructor fills an immutable, then stops: the program, and
/// where the 32 bytes of `value` lie.
fn holding(value: u8) -> (Vec<u8>, (usize, usize)) {
    const PUSH32: u8 = 0x7f;
    let mut body = vec![Op(PUSH32)];
    body.extend([Op(value); 32]);
    body.extend([Op(POP), Op(STOP)]);
    let code = assemble(&body);
    let start = code
        .windows(33)
        .position(|window| window[0] == PUSH32 && window[1..].iter().all(|&byte| byte == value))
        .unwrap()
        + 1;
    (code, (start, 32))
}

#[test]
fn code_differing_only_in_a_templates_ranges_is_one_program() {
    let (first, range) = holding(0xaa);
    let (second, _) = holding(0xbb);
    let template = Template::new(&holding(0).0, vec![range]).unwrap();
    let mut coverage = Coverage::new(vec![template]);
    assert!(adds(&mut coverage, &first, TARGET, 0, 0, true));
    // The second deployment's path is the first's.
    assert!(!adds(&mut coverage, &second, TARGET, 0, 0, true));
    assert_eq!((coverage.programs(), coverage.paths()), (1, 1));
    // A coverage that met the second deployment first names the program alike.
    let mut other = Coverage::new(vec![Template::new(&holding(0).0, vec![range]).unwrap()]);
    assert!(adds(&mut other, &second, TARGET, 0, 0, true));
    assert_eq!(coverage.program_hash(0), other.program_hash(0));
    assert!(coverage.program_hash(0).is_some());
    // Other code is a program of its own.
    assert!(adds(&mut coverage, &countdown(), TARGET, 0, 0, true));
    assert_eq!(coverage.programs(), 2);
    // Without the template, each deployment is new code with new paths.
    let mut coverage = Coverage::default();
    assert!(adds(&mut coverage, &first, TARGET, 0, 0, true));
    assert!(adds(&mut coverage, &second, TARGET, 0, 0, true));
    assert_eq!((coverage.programs(), coverage.paths()), (2, 2));
    assert_ne!(coverage.program_hash(0), coverage.program_hash(1));
    // A range past the code's end makes no template.
    assert!(Template::new(&first, vec![(first.len() - 1, 32)]).is_none());
    assert!(Template::new(&first, Vec::new()).is_none());
}

/// The block of `code` holding the last instruction of each of `ops`, in order.
fn blocks_holding(analysis: &Analysis, code: &[u8], ops: &[u8]) -> Vec<u32> {
    ops.iter()
        .map(|&op| {
            let at = analysis
                .program()
                .instrs()
                .iter()
                .rposition(|instr| code[instr.pc.get()] == op)
                .unwrap();
            analysis.blocks().block_of(at).unwrap()
        })
        .collect()
}

#[test]
fn a_walk_for_lines_lists_the_blocks_its_frame_ran() {
    let code = countdown();
    let analysis = Analysis::new(&code);
    let [revert, store, stop] = blocks_holding(&analysis, &code, &[REVERT, SSTORE, STOP])[..]
    else {
        panic!();
    };
    let lines = |argument: u64, detail: Detail| {
        let record = run(&code, argument, GAS, 0);
        let walks = track::walk(
            &record.trace,
            &record.writes,
            |at| (at == TARGET).then_some(&analysis),
            detail,
        );
        let [walk] = &walks[..] else {
            panic!("{walks:?}");
        };
        walk.blocks.clone()
    };
    let twice = lines(2, Detail::Lines);
    // The loop body twice, each time between two visits of its head, and never the revert.
    assert_eq!(
        twice.iter().filter(|&&b| b == store).count(),
        2,
        "{twice:?}"
    );
    assert_eq!(twice.last(), Some(&stop), "{twice:?}");
    assert!(!twice.contains(&revert), "{twice:?}");
    assert!(twice.windows(2).all(|pair| pair[0] != pair[1]), "{twice:?}");
    assert!(!lines(0, Detail::Lines).contains(&store));
    // The other walks list none.
    assert_eq!(lines(2, Detail::Pruned), [0u32; 0]);
    assert_eq!(lines(2, Detail::Full), [0u32; 0]);
}

#[test]
fn line_coverage_counts_the_blocks_of_calls_that_succeed_and_of_calls_that_fail() {
    let code = countdown();
    let reverting = assemble(&[Op(PUSH0), Op(DUP1), Op(REVERT)]);
    let other = address!("0x1000000000000000000000000000000000000002");
    let mut coverage = Coverage::default();
    // Nothing until lines are asked for, a failed call included.
    let (world, trace) = traced(&code, TARGET, 1, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    coverage.ran(&world, &trace);
    assert!(coverage.lines().is_none());
    coverage.record_lines();
    let (world, trace) = traced(&code, TARGET, 1, 0);
    coverage.adds(&world, &trace, &[], &[]);
    let (world, trace) = traced(&reverting, other, 0, 0);
    coverage.ran(&world, &trace);
    let ran = coverage.lines().unwrap();
    assert_eq!((ran.frames, ran.lost), (2, 0));
    let [
        (counting, ok, failed),
        (reverted, ok_reverted, failed_reverted),
    ] = &ran.programs[..]
    else {
        panic!("{} programs", ran.programs.len());
    };
    let [store] = blocks_holding(counting, &code, &[SSTORE])[..] else {
        panic!();
    };
    assert!(ok.contains(store as usize));
    assert_eq!(failed.count_ones(..), 0);
    let [body] = blocks_holding(reverted, &reverting, &[REVERT])[..] else {
        panic!();
    };
    assert!(failed_reverted.contains(body as usize));
    assert_eq!(ok_reverted.count_ones(..), 0);
}

/// A trace keeps each comparison's and subtraction's operands in stack order, the top first, a
/// comparison with a pushed constant fused into it included, up to `MAX_COMPARES` of them.
#[test]
fn a_trace_keeps_the_operands_of_the_first_comparisons() {
    let compares = |code: &[u8]| traced(code, TARGET, 0, 0).1.compares;
    let (push1, lt, gt, eq, pop, stop) = (0x60, 0x10, 0x11, 0x14, 0x50, 0x00);
    let word = U256::from;
    // 7 < 5, then 9 == 9 with the second push fused into the EQ, then 3 - 8.
    let sub = 0x03;
    let code = [
        push1, 5, push1, 7, lt, pop, push1, 9, push1, 9, eq, pop, push1, 8, push1, 3, sub, pop,
        stop,
    ];
    assert_eq!(
        compares(&code),
        [(word(7), word(5)), (word(9), word(9)), (word(3), word(8))]
    );
    assert_eq!(compares(&[stop]), []);
    // Without a push to fuse: CALLVALUE (0) over CALLDATASIZE (36), in stack order.
    let (slt, sgt, callvalue, calldatasize) = (0x12, 0x13, 0x34, 0x36);
    let unfused: Vec<u8> = [lt, gt, slt, sgt, eq, sub]
        .into_iter()
        .flat_map(|op| [calldatasize, callvalue, op, pop])
        .chain([stop])
        .collect();
    assert_eq!(compares(&unfused), [(U256::ZERO, word(36)); 6]);
    let mut many: Vec<u8> = (0..70u8)
        .flat_map(|n| [push1, n, push1, 1, gt, pop])
        .collect();
    many.push(stop);
    let kept = compares(&many);
    assert_eq!(kept.len(), ouroboros_concrete::MAX_COMPARES);
    assert_eq!(kept.last(), Some(&(word(1), word(63))));
}

/// A trace keeps the comparisons of the transaction's own frame apart, up to
/// `MAX_OWN_COMPARES`: not those of a frame it calls, before or after that call.
/// A comparison of `a` and `b` at `pc` of `address`'s code.
fn condition(address: Address, pc: u32, kind: Cmp, (a, b): (u64, u64)) -> Condition {
    Condition {
        address,
        pc,
        kind,
        a: U256::from(a),
        b: U256::from(b),
    }
}

/// A trace keeps each comparison with the code and pc it ran at, in every frame but
/// initcode's, up to its bound.
#[test]
fn a_trace_keeps_each_comparison_with_where_it_ran() {
    let (push1, push20, lt, pop, gas, call, stop) = (0x60, 0x73, 0x10, 0x50, 0x5a, 0xf1, 0x00);
    let word = U256::from;
    let inner = address!("0x1000000000000000000000000000000000000002");
    // 7 < 5, a call to `inner`, which compares 2 < 3, then 4 < 6.
    let mut outer = vec![push1, 5, push1, 7, lt, pop];
    outer.extend([push1, 0, push1, 0, push1, 0, push1, 0, push1, 0, push20]);
    outer.extend(inner.as_slice());
    outer.extend([gas, call, pop, push1, 6, push1, 4, lt, pop, stop]);
    let callee = [push1, 3, push1, 2, lt, pop, stop];
    let run = |outer: &[u8]| {
        let mut world = World::default();
        for (at, code) in [(TARGET, outer), (inner, &callee[..])] {
            world.accounts.insert(
                at,
                Account::with_code(Rc::new(Code::new(code, Hardfork::Osaka))),
            );
        }
        let mut interp = Interp::new(world, Block::default(), Config::default(), Trace::default());
        interp.transact(&Tx {
            caller: SENDER,
            origin: SENDER,
            to: ouroboros_concrete::To::Call(TARGET),
            value: U256::ZERO,
            input: Vec::new(),
            gas_price: U256::ZERO,
            gas_limit: GAS,
            lists: TxLists::default(),
        });
        interp.rec
    };
    let trace = run(&outer);
    assert_eq!(
        trace.conditions,
        [
            condition(TARGET, 4, Cmp::Lt, (7, 5)),
            condition(inner, 4, Cmp::Lt, (2, 3)),
            condition(TARGET, 44, Cmp::Lt, (4, 6)),
        ]
    );
    assert_eq!(
        trace.compares,
        [(word(7), word(5)), (word(2), word(3)), (word(4), word(6))]
    );
    // The frames entered, as their `Enter` events name them.
    assert_eq!(trace.entered, [TARGET, inner]);
    // A `CREATE` whose initcode compares 8 < 9 is a frame of its own too, then 4 < 6.
    let (push7, mstore, create) = (0x66, 0x52, 0xf0);
    let mut creates = vec![push7, push1, 9, push1, 8, lt, pop, stop, push1, 0, mstore];
    creates.extend([push1, 7, push1, 25, push1, 0, create, pop]);
    creates.extend([push1, 6, push1, 4, lt, pop, stop]);
    let trace = run(&creates);
    assert_eq!(trace.conditions, [condition(TARGET, 23, Cmp::Lt, (4, 6))]);
    assert_eq!(trace.compares, [(word(8), word(9)), (word(4), word(6))]);
    // An initcode frame is no code a walk looks up.
    assert_eq!(trace.entered, [TARGET]);
    let mut many: Vec<u8> = (0..=255u8)
        .cycle()
        .take(ouroboros_concrete::MAX_CONDITIONS + 10)
        .flat_map(|n| [push1, n, push1, 1, lt, pop])
        .collect();
    many.push(stop);
    assert_eq!(
        run(&many).conditions.len(),
        ouroboros_concrete::MAX_CONDITIONS
    );
}

/// An assertion cheat compares in the cheat, not with an opcode of its caller's frame: it records
/// its comparison at the call, one that holds when the comparison fails as that comparison,
/// `assertApproxEqAbs` as its operands' distance against the bound, `assertTrue` (one
/// operand) nothing.
#[test]
fn an_assertion_cheat_records_its_comparison_at_the_call() {
    let (calldatasize, calldatacopy, push20, gas, call) = (0x36, 0x37, 0x73, 0x5a, 0xf1);
    let word = U256::from;
    // Forwards its calldata to the cheat address.
    let mut code = vec![calldatasize, PUSH0, PUSH0, calldatacopy];
    code.extend([PUSH0, PUSH0, calldatasize, PUSH0, PUSH0, push20]);
    code.extend_from_slice(CHEATCODES.as_slice());
    code.extend([gas, call, POP, STOP]);
    let run = |input: &str| {
        let mut world = World::default();
        world.accounts.insert(
            TARGET,
            Account::with_code(Rc::new(Code::new(&code, Hardfork::Osaka))),
        );
        let config = Config {
            cheatcodes: true,
            ..Config::default()
        };
        let mut interp = Interp::new(world, Block::default(), config, Trace::default());
        interp.transact(&Tx {
            caller: SENDER,
            origin: SENDER,
            to: ouroboros_concrete::To::Call(TARGET),
            value: U256::ZERO,
            input: hex::decode(input).unwrap(),
            gas_price: U256::ZERO,
            gas_limit: GAS,
            lists: TxLists::default(),
        });
        interp.rec
    };
    // `cast calldata "assertLt(uint256,uint256)" 4 6`
    let lt = run(concat!(
        "b12fc005",
        "0000000000000000000000000000000000000000000000000000000000000004",
        "0000000000000000000000000000000000000000000000000000000000000006",
    ));
    assert_eq!(lt.conditions, [condition(TARGET, 31, Cmp::Lt, (4, 6))]);
    assert_eq!(lt.compares, [(word(4), word(6))]);
    // `cast calldata "assertGe(int256,int256)" -- -1 2`
    let ge = run(concat!(
        "0a30b771",
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "0000000000000000000000000000000000000000000000000000000000000002",
    ));
    assert_eq!(
        ge.conditions,
        [Condition {
            a: U256::MAX,
            ..condition(TARGET, 31, Cmp::Slt, (0, 2))
        }]
    );
    // `cast calldata "assertNotEq(uint256,uint256)" 3 3`
    let not_eq = run(concat!(
        "b7909320",
        "0000000000000000000000000000000000000000000000000000000000000003",
        "0000000000000000000000000000000000000000000000000000000000000003",
    ));
    assert_eq!(not_eq.conditions, [condition(TARGET, 31, Cmp::Eq, (3, 3))]);
    // `cast calldata "assertApproxEqAbs(uint256,uint256,uint256)" 9 7 3`
    let approx = run(concat!(
        "16d207c6",
        "0000000000000000000000000000000000000000000000000000000000000009",
        "0000000000000000000000000000000000000000000000000000000000000007",
        "0000000000000000000000000000000000000000000000000000000000000003",
    ));
    assert_eq!(approx.conditions, [condition(TARGET, 31, Cmp::Gt, (2, 3))]);
    // `cast calldata "assertTrue(bool)" true`
    let truth = run("0c9fd5810000000000000000000000000000000000000000000000000000000000000001");
    assert_eq!(truth.conditions, []);
    assert_eq!(truth.compares, []);
}

#[test]
fn clearing_a_trace_forgets_its_comparisons() {
    let mut trace = Trace::default();
    trace.compares.push((U256::from(1), U256::from(2)));
    trace.conditions.push(condition(TARGET, 0, Cmp::Eq, (1, 2)));
    trace.entered.push(TARGET);
    trace.clear();
    assert_eq!(trace.entered, Vec::<Address>::new());
    assert_eq!(trace.compares, []);
    assert_eq!(trace.conditions, []);
}

/// Each call counts a hit on every path, changed slot and value key it reached, kept or not,
/// and reports what it found that no kept call had: how rare a state's finds stay.
#[test]
fn each_call_counts_hits_on_what_it_reached_and_reports_its_own_finds() {
    let code = countdown();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 1, 0);
    let value = (TARGET, 0, u32::MAX, 1);
    assert!(coverage.adds(&world, &trace, &[value], &[]));
    let found: Vec<u64> = coverage.last_found().collect();
    // The two paths of one iteration, slot 0, and the value key.
    assert_eq!(found.len(), 4);
    assert!(found.iter().all(|&hash| coverage.hits(hash) == 1));
    // The same call again finds nothing of its own, and every feature has two hits.
    assert!(!coverage.adds(&world, &trace, &[value], &[]));
    assert_eq!(coverage.last_found().count(), 0);
    assert!(found.iter().all(|&hash| coverage.hits(hash) == 2));
    // Forgotten calls still count; a kept chain leaves no finds behind for the next call.
    coverage.forget();
    assert!(coverage.adds(&world, &trace, &[value], &[]));
    coverage.keep();
    assert_eq!(coverage.last_found().count(), 0);
    assert!(found.iter().all(|&hash| coverage.hits(hash) == 3));
    assert_eq!(coverage.hits(0), 0);
}

#[test]
fn a_call_counts_each_path_and_slot_it_reached_once_however_often_it_ran_them() {
    // Three iterations: the loop's path three times, slot 0 written three times.
    let code = countdown();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 3, 0);
    let value = (TARGET, 0, u32::MAX, 1);
    assert!(coverage.adds(&world, &trace, &[value, value], &[]));
    let found: Vec<u64> = coverage.last_found().collect();
    // The first iteration's path from the entry, the later ones' from the loop's head (run
    // twice) and the exit's, slot 0, and the value key, each once.
    assert_eq!(found.len(), 5);
    assert!(found.iter().all(|&hash| coverage.hits(hash) == 1));
}

/// A fixture of the dispatch tests (`crates/evm/tests/fixtures/dispatch`): its code and
/// selectors.
fn dispatch_fixture(contract: &str, mode: &str) -> (Vec<u8>, Vec<[u8; 4]>) {
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../evm/tests/fixtures/dispatch"
    );
    let read = |name: String| std::fs::read_to_string(format!("{dir}/{name}")).unwrap();
    let code = hex::decode(read(format!("{contract}.{mode}.hex")).trim()).unwrap();
    let selectors = read(format!("{contract}.selectors"))
        .lines()
        .map(|line| {
            let bytes = hex::decode(line).unwrap();
            bytes.try_into().unwrap()
        })
        .collect();
    (code, selectors)
}

#[test]
fn a_call_through_a_jump_table_walks_to_its_function() {
    // `MOD` and `AND` tables of buckets, and `BYTE` tables of one-byte targets.
    for (contract, mode) in [
        ("Table", "solar-gas"),
        ("Byte8", "solar-runs"),
        ("Byte16", "solar-runs"),
    ] {
        let (code, selectors) = dispatch_fixture(contract, mode);
        let analysis = Analysis::new(&code);
        let mut functions = Vec::new();
        for selector in selectors {
            let mut input = selector.to_vec();
            input.extend([0u8; 32]);
            let walked = walk(&analysis, &call(&code, input, GAS, 0));
            assert_eq!(walked.end, WalkEnd::Complete, "{contract} {selector:?}");
            functions.push(walked.function.unwrap());
        }
        functions.sort_unstable();
        functions.dedup();
        assert_eq!(functions.len(), analysis.functions().len(), "{contract}");
    }
}

/// Whether calls ran a `JUMPI`'s side, read from line coverage: nothing before lines are
/// recorded or at a pc that isn't a block's `JUMPI`; the loop's body untaken until a call
/// with a count enters it, the exit taken from the first call.
#[test]
fn line_coverage_tells_which_sides_of_a_jumpi_calls_ran() {
    let code = countdown();
    // The loop's, after the selector's.
    let jumpi = code.iter().rposition(|&op| op == JUMPI).unwrap();
    let jumpi = u32::try_from(jumpi).unwrap();
    let mut coverage = Coverage::default();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.adds(&world, &trace, &[], &[]);
    let index = coverage
        .code_index(world.accounts[&TARGET].code.hash())
        .unwrap();
    assert_eq!(coverage.side_ran(index, jumpi, true), None);
    coverage.record_lines();
    let (world, trace) = traced(&code, TARGET, 0, 0);
    coverage.adds(&world, &trace, &[], &[]);
    // The count is zero: the jump to the end, never the body.
    assert_eq!(coverage.side_ran(index, jumpi, true), Some(true));
    assert_eq!(coverage.side_ran(index, jumpi, false), Some(false));
    assert_eq!(coverage.side_ran(index, 0, true), None);
    assert_eq!(coverage.side_ran(index + 1, jumpi, true), None);
    let (world, trace) = traced(&code, TARGET, 2, 0);
    coverage.adds(&world, &trace, &[], &[]);
    assert_eq!(coverage.side_ran(index, jumpi, false), Some(true));
}

/// `do { slot0 = n; n--; } while (n != 0);`: the loop's `JUMPI` is its back edge. Its
/// target is pushed before the condition, so the `JUMPI` isn't fused with the push and
/// reports a jump after the branch.
fn do_while() -> Vec<u8> {
    let head = 1;
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Label(head),
        Op(DUP1),
        Op(PUSH0),
        Op(SSTORE),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(SUB),
        Push(head),
        Op(DUP2),
        Op(SWAP1),
        Op(JUMPI),
        Op(STOP),
    ])
}

#[test]
fn a_loop_whose_branch_is_its_back_edge_ends_a_piece_per_iteration() {
    let code = do_while();
    let analysis = Analysis::new(&code);
    for n in [1, 2, 4] {
        let record = run(&code, n, GAS, 0);
        let backs = usize::try_from(n - 1).unwrap();
        let jumps = record
            .trace
            .iter()
            .filter(|event| matches!(event, Event::Jump { .. }));
        assert_eq!(jumps.count(), backs, "{n}");
        let walked = walk(&analysis, &record);
        assert_eq!(walked.end, WalkEnd::Complete, "{n}");
        let ends: Vec<PathEnd> = walked.pruned.iter().map(|piece| piece.end).collect();
        assert_eq!(ends.len(), backs + 1, "{n} {ends:?}");
        assert!(
            ends[..backs]
                .iter()
                .all(|end| matches!(end, PathEnd::Back { .. })),
            "{n} {ends:?}"
        );
        assert_eq!(ends[backs], PathEnd::Leaf(Leaf::Exit), "{n}");
    }
}

#[test]
fn a_branch_to_an_offset_the_graph_cannot_resolve_ends_the_walk_as_unknown() {
    // Before any dispatcher: `if (1) goto calldata[0];` with a jump destination after it.
    let code = [PUSH1, 1, PUSH0, CALLDATALOAD, JUMPI, STOP, JUMPDEST, STOP];
    let analysis = Analysis::new(&code);
    let input = U256::from(6).to_be_bytes::<32>().to_vec();
    let walked = walk(&analysis, &call(&code, input, GAS, 0));
    assert_eq!(
        walked.end,
        WalkEnd::Lost(Lost::Unresolved { pc: 4 }),
        "{walked:?}"
    );
}

/// [`recursion`] with each return a `JUMPI` whose condition always holds.
fn recursion_returning_by_branch() -> Vec<u8> {
    let (r, f, fr, base) = (1, 2, 3, 4);
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Push(r),
        Op(SWAP1),
        Push(f),
        Op(JUMP),
        Label(r),
        Op(PUSH1),
        Op(1),
        Op(PUSH0),
        Op(SSTORE),
        Op(STOP),
        Label(f),
        Op(DUP1),
        Op(ISZERO),
        Push(base),
        Op(JUMPI),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(SUB),
        Push(fr),
        Op(SWAP1),
        Push(f),
        Op(JUMP),
        Label(fr),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(JUMPI),
        Op(STOP),
        Label(base),
        Op(POP),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(JUMPI),
        Op(STOP),
    ])
}

#[test]
fn recursion_returning_by_branch_returns_to_each_calls_continuation() {
    let code = recursion_returning_by_branch();
    let analysis = Analysis::new(&code);
    for n in [0, 1, 3] {
        let walked = walk(&analysis, &run(&code, n, GAS, 0));
        assert_eq!(walked.end, WalkEnd::Complete, "{n} {walked:?}");
        assert_eq!(walked.function, Some(0));
    }
}

/// `while (n != 0) { slot0 = n; n--; }` with the condition jumping into the body, by a
/// `JUMPI` that isn't fused with its target's push, so it reports a jump after the branch.
fn while_into_body() -> Vec<u8> {
    let (head, body) = (1, 2);
    assemble(&[
        Op(PUSH1),
        Op(4),
        Op(CALLDATALOAD),
        Label(head),
        Push(body),
        Op(DUP2),
        Op(SWAP1),
        Op(JUMPI),
        Op(STOP),
        Label(body),
        Op(DUP1),
        Op(PUSH0),
        Op(SSTORE),
        Op(PUSH1),
        Op(1),
        Op(SWAP1),
        Op(SUB),
        Push(head),
        Op(JUMP),
    ])
}

#[test]
fn the_jump_a_taken_branch_reports_is_the_branch_already_walked() {
    let code = while_into_body();
    let analysis = Analysis::new(&code);
    for n in [1, 3] {
        let record = run(&code, n, GAS, 0);
        let iterations = usize::try_from(n).unwrap();
        let jumps = record
            .trace
            .iter()
            .filter(|event| matches!(event, Event::Jump { .. }));
        assert_eq!(jumps.count(), iterations, "{n}");
        let walked = walk(&analysis, &record);
        assert_eq!(walked.end, WalkEnd::Complete, "{n}");
        assert_eq!(walked.changing_writes.len(), iterations, "{n}");
    }
}

#[test]
fn the_last_call_counts_the_paths_slots_and_values_only_it_found() {
    let code = countdown();
    let mut coverage = Coverage::default();
    assert_eq!(coverage.last_counts(), [0; 3]);
    // One iteration changing slot 0: the entry to the back edge and the head to the exit.
    let (world, trace) = traced(&code, TARGET, 1, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    assert_eq!(coverage.last_counts(), [2, 1, 0]);
    // The same call again finds what the first staged, so nothing of its own.
    assert!(!coverage.adds(&world, &trace, &[], &[]));
    assert_eq!(coverage.last_counts(), [0; 3]);
    // A value bucket alone, on paths and a slot already staged.
    let value = (TARGET, 0, u32::MAX, 2);
    assert!(coverage.adds(&world, &trace, &[value], &[]));
    assert_eq!(coverage.last_counts(), [0, 0, 1]);
    // Kept, nothing is the next call's but what it adds itself.
    coverage.keep();
    assert_eq!(coverage.last_counts(), [0; 3]);
    let (world, trace) = traced(&code, TARGET, 2, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    assert_eq!(coverage.last_counts(), [1, 0, 0]);
    // Retracted, the call's finds are gone.
    coverage.retract();
    assert_eq!(coverage.last_counts(), [0; 3]);
}

#[test]
fn a_side_or_slot_is_novel_until_a_kept_call_covers_it() {
    let code = countdown();
    // The loop's, after the selector's, decides whether the write runs: relevant.
    let jumpi = code.iter().rposition(|&op| op == JUMPI).unwrap();
    let selector = code.iter().position(|&op| op == JUMPI).unwrap();
    let stranger = address!("0x1000000000000000000000000000000000000009");
    let mut coverage = Coverage::default();
    let (world, _) = traced(&code, TARGET, 0, 0);
    let novelty = coverage.novelty(&world);
    assert!(novelty.side(TARGET, jumpi, true) && novelty.side(TARGET, jumpi, false));
    assert!(novelty.slot(TARGET, U256::ZERO));
    // The dispatcher's branch is in no function's graph, and an account without code is
    // in no program.
    assert!(!novelty.side(TARGET, selector, true));
    assert!(!novelty.side(stranger, jumpi, true));
    assert!(!novelty.slot(stranger, U256::ZERO));
    assert!(world.accounts.contains_key(&SENDER));
    assert!(!novelty.slot(SENDER, U256::ZERO));
    // A count of 0 jumps to the end and writes nothing; forgotten, it covers nothing.
    let (world, trace) = traced(&code, TARGET, 0, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    coverage.forget();
    assert!(coverage.novelty(&world).side(TARGET, jumpi, true));
    assert!(coverage.adds(&world, &trace, &[], &[]));
    coverage.keep();
    let novelty = coverage.novelty(&world);
    assert!(!novelty.side(TARGET, jumpi, true));
    assert!(novelty.side(TARGET, jumpi, false));
    assert!(novelty.slot(TARGET, U256::ZERO));
    // A count of 1 falls into the body once and changes slot 0.
    let (world, trace) = traced(&code, TARGET, 1, 0);
    assert!(coverage.adds(&world, &trace, &[], &[]));
    coverage.keep();
    let novelty = coverage.novelty(&world);
    assert!(!novelty.side(TARGET, jumpi, false));
    assert!(!novelty.slot(TARGET, U256::ZERO));
    assert!(novelty.slot(TARGET, U256::from(1)));
    // A branch whose sides both reach the same write decides nothing: no side of it is new.
    let diamond = irrelevant_diamond();
    let branch = diamond.iter().rposition(|&op| op == JUMPI).unwrap();
    let (world, _) = traced(&diamond, TARGET, 1, 0);
    let novelty = Coverage::default().novelty(&world);
    assert!(!novelty.side(TARGET, branch, true) && !novelty.side(TARGET, branch, false));
}
