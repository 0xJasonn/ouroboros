//! The function-entry finder on solc's and Solar's dispatchers: fixtures in `fixtures/dispatch/`.

#![allow(
    clippy::panic,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::path::PathBuf;

use alloy_primitives::hex;
use ouroboros_evm::{Blocks, Dispatch, Entry, EntryKind, Opcode, Program, dispatch};

const MODES: [&str; 6] = [
    "legacy",
    "opt",
    "viair",
    "solar-gas",
    "solar-size",
    "solar-runs",
];

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/dispatch")
        .join(name)
}

fn load(name: &str) -> (Program, Blocks) {
    let text = std::fs::read_to_string(fixture(&format!("{name}.hex"))).unwrap();
    let program = Program::decode(&hex::decode(text.trim()).unwrap());
    let blocks = Blocks::new(&program);
    (program, blocks)
}

fn run(name: &str) -> (Program, Blocks, Dispatch) {
    let (program, blocks) = load(name);
    let found = dispatch(&program, &blocks);
    (program, blocks, found)
}

fn selectors(contract: &str) -> Vec<u32> {
    let text = std::fs::read_to_string(fixture(&format!("{contract}.selectors"))).unwrap();
    let mut selectors: Vec<u32> = text
        .lines()
        .filter(|line| !line.is_empty())
        .map(|line| u32::from_str_radix(line.trim(), 16).unwrap())
        .collect();
    selectors.sort_unstable();
    selectors
}

fn functions(found: &Dispatch) -> Vec<u32> {
    found
        .entries
        .iter()
        .filter_map(|entry| match entry.kind {
            EntryKind::Function(selector) => Some(selector),
            EntryKind::Receive | EntryKind::Fallback => None,
        })
        .collect()
}

fn others(found: &Dispatch) -> Vec<EntryKind> {
    found
        .entries
        .iter()
        .map(|entry| entry.kind)
        .filter(|kind| matches!(kind, EntryKind::Receive | EntryKind::Fallback))
        .collect()
}

/// `PUSH4 selector` followed within a few instructions by `PUSH dest; JUMPI`: the pattern
/// solc's equality dispatch leaves, mapped to the block at `dest`.
fn push4_entries(program: &Program, blocks: &Blocks) -> Vec<Entry> {
    let instrs = program.instrs();
    let mut entries = Vec::new();
    for (i, instr) in instrs.iter().enumerate() {
        let Opcode::Push { size: 4, value } = instr.op else {
            continue;
        };
        let window = instrs
            .get(i + 1..(i + 5).min(instrs.len()))
            .unwrap_or_default();
        let Some(eq) = window.iter().position(|next| next.op == Opcode::Eq) else {
            continue;
        };
        let (Some(push), Some(jumpi)) = (window.get(eq + 1), window.get(eq + 2)) else {
            continue;
        };
        let (&Opcode::Push { value: dest, .. }, &Opcode::JumpI) = (&push.op, &jumpi.op) else {
            continue;
        };
        let block = program
            .jump_dest(dest)
            .and_then(|at| blocks.block_of(at))
            .unwrap();
        entries.push(Entry {
            kind: EntryKind::Function(value.saturating_to()),
            block,
        });
    }
    entries.sort();
    entries.dedup();
    entries
}

#[test]
fn selectors_match_the_abi_in_every_mode() {
    for contract in [
        "Small",
        "Many",
        "Fallbacks",
        "NonPayable",
        "Empty",
        "Table",
        "Byte8",
        "Byte16",
    ] {
        for mode in MODES {
            let (_, _, found) = run(&format!("{contract}.{mode}"));
            assert_eq!(
                functions(&found),
                selectors(contract),
                "{contract}.{mode}: {found:?}"
            );
            assert!(found.stuck.is_empty(), "{contract}.{mode}: {found:?}");
        }
    }
}

#[test]
fn reads_the_selector_through_div_before_solc_0_5() {
    let (_, _, found) = run("Small.v0426");
    assert_eq!(functions(&found), selectors("Small"), "{found:?}");
    assert!(found.stuck.is_empty(), "{found:?}");
}

#[test]
fn entry_blocks_are_the_targets_of_the_equality_jumps() {
    for contract in ["Small", "Many", "Fallbacks", "NonPayable"] {
        for mode in ["legacy", "opt"] {
            let (program, blocks, found) = run(&format!("{contract}.{mode}"));
            let functions: Vec<Entry> = found
                .entries
                .iter()
                .copied()
                .filter(|entry| matches!(entry.kind, EntryKind::Function(_)))
                .collect();
            assert_eq!(
                functions,
                push4_entries(&program, &blocks),
                "{contract}.{mode}"
            );
        }
    }
}

#[test]
fn finds_receive_and_fallback() {
    for mode in MODES {
        let (_, _, found) = run(&format!("Fallbacks.{mode}"));
        assert_eq!(
            others(&found),
            [EntryKind::Receive, EntryKind::Fallback],
            "Fallbacks.{mode}: {found:?}"
        );
        // Without a fallback, unmatched selectors and short calldata revert.
        let (_, _, found) = run(&format!("Small.{mode}"));
        assert!(others(&found).is_empty(), "Small.{mode}: {found:?}");
        assert!(!found.guards.is_empty(), "Small.{mode}: {found:?}");
    }
}

#[test]
fn no_functions_means_no_entries() {
    for mode in MODES {
        let (_, _, found) = run(&format!("Empty.{mode}"));
        assert!(found.entries.is_empty(), "Empty.{mode}: {found:?}");
        assert!(found.stuck.is_empty(), "Empty.{mode}: {found:?}");
    }
}

#[test]
fn a_value_check_before_dispatch_is_a_guard() {
    for mode in MODES {
        let (program, blocks, found) = run(&format!("NonPayable.{mode}"));
        assert_eq!(functions(&found), selectors("NonPayable"), "{found:?}");
        // The block that reverts on value comes before any selector comparison.
        let first_guard = found.guards.first().copied().unwrap();
        let first_entry = found.entries.iter().map(|entry| entry.block).min().unwrap();
        let first_pc = |block: u32| program.instrs()[blocks.instrs(block).start].pc.get();
        assert!(
            first_pc(first_guard) < first_pc(first_entry),
            "NonPayable.{mode}: {found:?}"
        );
    }
}

#[test]
fn code_without_a_dispatcher() {
    // `PUSH1 1 PUSH1 0 SSTORE STOP`: no branch, so every call is the fallback at block 0.
    let program = Program::decode(&hex::decode("600160005500").unwrap());
    let blocks = Blocks::new(&program);
    let found = dispatch(&program, &blocks);
    assert_eq!(
        found.entries,
        [Entry {
            kind: EntryKind::Fallback,
            block: 0
        }]
    );
    // A jump to a computed target is stuck.
    let program = Program::decode(&hex::decode("5f3556").unwrap());
    let blocks = Blocks::new(&program);
    let found = dispatch(&program, &blocks);
    assert!(found.entries.is_empty(), "{found:?}");
    assert_eq!(found.stuck.len(), 1, "{found:?}");
}

/// One item of a hand-assembled program.
#[derive(Clone, Copy)]
enum Item {
    Op(u8),
    Push4(u32),
    Push1(u8),
    /// `PUSH2` of a label's offset.
    To(&'static str),
    /// A `JUMPDEST` here.
    Label(&'static str),
    /// A `PUSH` of these labels' offsets, one byte each.
    Targets(&'static [&'static str]),
}

const STOP: u8 = 0x00;
const ADD: u8 = 0x01;
const MUL: u8 = 0x02;
const SUB: u8 = 0x03;
const MOD: u8 = 0x06;
const LT: u8 = 0x10;
const GT: u8 = 0x11;
const SLT: u8 = 0x12;
const SGT: u8 = 0x13;
const EQ: u8 = 0x14;
const ISZERO: u8 = 0x15;
const BYTE: u8 = 0x1a;
const SHR: u8 = 0x1c;
const RETURNDATASIZE: u8 = 0x3d;
const OR: u8 = 0x17;
const POP: u8 = 0x50;
const STATICCALL: u8 = 0xfa;
const CALLVALUE: u8 = 0x34;
const CALLDATALOAD: u8 = 0x35;
const CALLDATASIZE: u8 = 0x36;
const JUMP: u8 = 0x56;
const JUMPI: u8 = 0x57;
const PUSH0: u8 = 0x5f;
const DUP1: u8 = 0x80;
const DUP2: u8 = 0x81;
const SWAP1: u8 = 0x90;
const REVERT: u8 = 0xfd;

/// The selector on top of the stack.
const SELECTOR: [Item; 4] = [
    Item::Op(PUSH0),
    Item::Op(CALLDATALOAD),
    Item::Push1(0xe0),
    Item::Op(SHR),
];
const FAIL: [Item; 3] = [Item::Op(PUSH0), Item::Op(PUSH0), Item::Op(REVERT)];

/// The code and the offset of each label.
fn assemble(items: &[Item]) -> (Vec<u8>, Vec<(&'static str, usize)>) {
    let mut labels = Vec::new();
    let mut at = 0;
    for item in items {
        match item {
            Item::Op(_) => at += 1,
            Item::Push1(_) => at += 2,
            Item::To(_) => at += 3,
            Item::Push4(_) => at += 5,
            Item::Label(name) => {
                labels.push((*name, at));
                at += 1;
            }
            Item::Targets(names) => at += 1 + names.len(),
        }
    }
    let offset = |name: &str| labels.iter().find(|(label, _)| *label == name).unwrap().1;
    let mut code = Vec::new();
    for item in items {
        match *item {
            Item::Op(op) => code.push(op),
            Item::Push1(value) => code.extend([0x60, value]),
            Item::To(name) => {
                code.push(0x61);
                code.extend(u16::try_from(offset(name)).unwrap().to_be_bytes());
            }
            Item::Push4(value) => {
                code.push(0x63);
                code.extend(value.to_be_bytes());
            }
            Item::Label(_) => code.push(0x5b),
            Item::Targets(names) => {
                code.push(0x5f + u8::try_from(names.len()).unwrap());
                code.extend(names.iter().map(|name| u8::try_from(offset(name)).unwrap()));
            }
        }
    }
    (code, labels)
}

/// The dispatcher of `items`, and a lookup from label to block.
fn dispatch_of(items: &[Item]) -> (Dispatch, impl Fn(&str) -> u32) {
    let (code, labels) = assemble(items);
    let program = Program::decode(&code);
    let blocks = Blocks::new(&program);
    let found = dispatch(&program, &blocks);
    let block = move |name: &str| {
        let at = labels.iter().find(|(label, _)| *label == name).unwrap().1;
        program
            .jump_dest(alloy_primitives::U256::from(at))
            .and_then(|i| blocks.block_of(i))
            .unwrap()
    };
    (found, block)
}

fn function(selector: u32, block: u32) -> Entry {
    Entry {
        kind: EntryKind::Function(selector),
        block,
    }
}

/// A selector comparison with `c` that leaves the selector below it, as solc's
/// binary-search dispatch writes them, and what it means.
struct Form {
    name: &'static str,
    code: fn(u32) -> Vec<Item>,
    holds: fn(u32, u32) -> bool,
}

const FORMS: [Form; 8] = [
    Form {
        name: "sel < c",
        code: |c| vec![Item::Push4(c), Item::Op(DUP2), Item::Op(LT)],
        holds: |sel, c| sel < c,
    },
    Form {
        name: "c > sel",
        code: |c| vec![Item::Op(DUP1), Item::Push4(c), Item::Op(GT)],
        holds: |sel, c| sel < c,
    },
    Form {
        name: "sel > c",
        code: |c| vec![Item::Push4(c), Item::Op(DUP2), Item::Op(GT)],
        holds: |sel, c| sel > c,
    },
    Form {
        name: "c < sel",
        code: |c| vec![Item::Op(DUP1), Item::Push4(c), Item::Op(LT)],
        holds: |sel, c| sel > c,
    },
    Form {
        name: "sel <s c",
        code: |c| vec![Item::Push4(c), Item::Op(DUP2), Item::Op(SLT)],
        holds: |sel, c| sel < c,
    },
    Form {
        name: "c >s sel",
        code: |c| vec![Item::Op(DUP1), Item::Push4(c), Item::Op(SGT)],
        holds: |sel, c| sel < c,
    },
    Form {
        name: "sel >s c",
        code: |c| vec![Item::Push4(c), Item::Op(DUP2), Item::Op(SGT)],
        holds: |sel, c| sel > c,
    },
    Form {
        name: "c <s sel",
        code: |c| vec![Item::Op(DUP1), Item::Push4(c), Item::Op(SLT)],
        holds: |sel, c| sel > c,
    },
];

const NAMES: [[&str; 3]; 2] = [["f0", "f1", "f2"], ["t0", "t1", "t2"]];

#[test]
fn range_branches_prune_the_equalities_they_rule_out() {
    // Each side of `sel rel c` compares the selector with c - 1, c and c + 1: an entry must
    // exist exactly where that side allows the value.
    let c = 0x10u32;
    let values = [c - 1, c, c + 1];
    for form in FORMS {
        let mut items = SELECTOR.to_vec();
        items.extend((form.code)(c));
        items.extend([Item::To("taken"), Item::Op(JUMPI)]);
        for (side, names) in NAMES.iter().enumerate() {
            if side == 1 {
                items.push(Item::Label("taken"));
            }
            for (value, name) in values.iter().zip(names) {
                items.extend([
                    Item::Op(DUP1),
                    Item::Push4(*value),
                    Item::Op(EQ),
                    Item::To(name),
                    Item::Op(JUMPI),
                ]);
            }
            items.extend(FAIL);
        }
        for name in NAMES.iter().flatten() {
            items.extend([Item::Label(name), Item::Op(STOP)]);
        }
        let (found, block) = dispatch_of(&items);
        let mut expected = Vec::new();
        for (side, names) in NAMES.iter().enumerate() {
            for (value, name) in values.iter().zip(names) {
                if (form.holds)(*value, c) == (side == 1) {
                    expected.push(function(*value, block(name)));
                }
            }
        }
        expected.sort();
        assert_eq!(found.entries, expected, "{}", form.name);
        assert!(found.stuck.is_empty(), "{}: {found:?}", form.name);
    }
}

#[test]
fn iszero_flips_a_test() {
    // `JUMPI(ISZERO(sel == 5))`: the jump is taken when the selector isn't 5, so comparing
    // with 5 again there finds nothing; with two `ISZERO`s it is the other way round.
    for zeros in [1, 2] {
        let mut items = SELECTOR.to_vec();
        items.extend([Item::Op(DUP1), Item::Push4(5), Item::Op(EQ)]);
        items.extend(std::iter::repeat_n(Item::Op(ISZERO), zeros));
        items.extend([
            Item::To("taken"),
            Item::Op(JUMPI),
            Item::Label("fall"),
            Item::Op(STOP),
        ]);
        items.extend([
            Item::Label("taken"),
            Item::Op(DUP1),
            Item::Push4(5),
            Item::Op(EQ),
        ]);
        items.extend([Item::To("again"), Item::Op(JUMPI)]);
        items.extend(FAIL);
        items.extend([Item::Label("again"), Item::Op(STOP)]);
        let (found, block) = dispatch_of(&items);
        // The side where the selector isn't 5 reaches a `STOP` (a fallback) or reverts.
        let expected = if zeros == 1 {
            vec![function(5, block("fall"))]
        } else {
            vec![
                function(5, block("taken")),
                Entry {
                    kind: EntryKind::Fallback,
                    block: block("fall"),
                },
            ]
        };
        assert_eq!(found.entries, expected, "{zeros} ISZERO");
    }
}

#[test]
fn a_rejected_value_stays_rejected() {
    // After `sel == 5` fails, a second `sel == 5` can't hold.
    let mut items = SELECTOR.to_vec();
    for name in ["first", "second"] {
        items.extend([
            Item::Op(DUP1),
            Item::Push4(5),
            Item::Op(EQ),
            Item::To(name),
            Item::Op(JUMPI),
        ]);
    }
    items.extend(FAIL);
    items.extend([
        Item::Label("first"),
        Item::Op(STOP),
        Item::Label("second"),
        Item::Op(STOP),
    ]);
    let (found, block) = dispatch_of(&items);
    assert_eq!(found.entries, [function(5, block("first"))]);
}

#[test]
fn a_size_with_every_value_excluded_is_infeasible() {
    // Calldata shorter than 4 bytes, then each of the sizes 0 to 3 reverts: the `STOP`
    // after them is unreachable, so there is no fallback.
    let mut items = vec![
        Item::Push1(4),
        Item::Op(CALLDATASIZE),
        Item::Op(LT),
        Item::To("short"),
        Item::Op(JUMPI),
    ];
    items.extend(FAIL);
    items.push(Item::Label("short"));
    for size in 0..4 {
        items.extend([
            Item::Op(CALLDATASIZE),
            Item::Push1(size),
            Item::Op(EQ),
            Item::To("fail"),
            Item::Op(JUMPI),
        ]);
    }
    items.extend([Item::Label("rest"), Item::Op(STOP), Item::Label("fail")]);
    items.extend(FAIL);
    let (found, _) = dispatch_of(&items);
    assert!(found.entries.is_empty(), "{found:?}");
    // With size 3 left out, a call of 3 bytes reaches the `STOP`. Each size test is a
    // dispatch branch, so the entry is the block after the last one.
    let pos = items
        .iter()
        .rposition(|item| matches!(item, Item::Push1(3)))
        .unwrap();
    items[pos] = Item::Push1(9);
    let (found, block) = dispatch_of(&items);
    assert_eq!(found.entries.len(), 1, "{found:?}");
    assert_eq!(found.entries[0].kind, EntryKind::Fallback);
    assert_eq!(found.entries[0].block, block("rest"));
}

#[test]
fn a_jump_on_the_size_alone_splits_receive_from_fallback() {
    // `JUMPI(CALLDATASIZE)` jumps when there is calldata.
    let items = [
        Item::Op(CALLDATASIZE),
        Item::To("data"),
        Item::Op(JUMPI),
        Item::Label("empty"),
        Item::Op(STOP),
        Item::Label("data"),
        Item::Op(STOP),
    ];
    let (found, block) = dispatch_of(&items);
    assert_eq!(
        found.entries,
        [
            Entry {
                kind: EntryKind::Receive,
                block: block("empty")
            },
            Entry {
                kind: EntryKind::Fallback,
                block: block("data")
            },
        ]
    );
}

#[test]
fn the_fallback_starts_before_its_value_check() {
    // Short calldata and an unmatched selector both jump to `fallback`, which jumps on to
    // a shared block, then reverts on value.
    let mut items = vec![
        Item::Push1(4),
        Item::Op(CALLDATASIZE),
        Item::Op(LT),
        Item::To("fallback"),
        Item::Op(JUMPI),
    ];
    items.extend(SELECTOR);
    items.extend([
        Item::Op(DUP1),
        Item::Push4(5),
        Item::Op(EQ),
        Item::To("five"),
        Item::Op(JUMPI),
    ]);
    items.extend([Item::To("fallback"), Item::Op(JUMP)]);
    items.extend([Item::Label("five"), Item::Op(STOP)]);
    items.extend([Item::Label("fallback"), Item::To("shared"), Item::Op(JUMP)]);
    items.extend([
        Item::Label("shared"),
        Item::Op(CALLVALUE),
        Item::Op(ISZERO),
        Item::To("free"),
        Item::Op(JUMPI),
    ]);
    items.extend(FAIL);
    items.extend([Item::Label("free"), Item::Op(STOP)]);
    let (found, block) = dispatch_of(&items);
    assert_eq!(
        found.entries,
        [
            function(5, block("five")),
            Entry {
                kind: EntryKind::Fallback,
                block: block("fallback")
            },
        ]
    );
    // The revert after the value check, in the block after `shared`'s.
    assert_eq!(found.guards, [block("shared") + 1]);
}

#[test]
fn a_signed_comparison_with_a_negative_constant_is_unknown() {
    // `sel <s 2^255` never holds, unlike `sel < 2^255`; the finder doesn't model it, so the
    // branch leaves the dispatcher.
    let mut items = SELECTOR.to_vec();
    items.extend([
        Item::Op(PUSH0),
        Item::Op(0x19),
        Item::Push1(1),
        Item::Op(SHR),
    ]);
    // NOT 0 >> 1 is 2^255 - 1; `NOT` of that is 2^255.
    items.extend([
        Item::Op(0x19),
        Item::Op(DUP2),
        Item::Op(SLT),
        Item::To("taken"),
        Item::Op(JUMPI),
    ]);
    items.extend([Item::Op(STOP), Item::Label("taken"), Item::Op(STOP)]);
    let (found, _) = dispatch_of(&items);
    assert_eq!(found.entries.len(), 1, "{found:?}");
    assert_eq!(found.entries[0].kind, EntryKind::Fallback, "{found:?}");
}

/// The entries solc's dispatch pattern finds, exactly: `PUSH4 selector; EQ; PUSH dest; JUMPI`.
fn adjacent_push4_entries(
    program: &Program,
    blocks: &Blocks,
) -> std::collections::BTreeSet<(u32, u32)> {
    let mut found = std::collections::BTreeSet::new();
    for window in program.instrs().windows(4) {
        if let [first, eq, push, jumpi] = window
            && let Opcode::Push {
                size: 4,
                value: selector,
            } = first.op
            && eq.op == Opcode::Eq
            && let Opcode::Push { value: dest, .. } = push.op
            && jumpi.op == Opcode::JumpI
            && let Some(block) = program.jump_dest(dest).and_then(|i| blocks.block_of(i))
        {
            found.insert((selector.saturating_to(), block));
        }
    }
    found
}

/// Compares the finder with the PUSH4 pattern on every runtime code (`*.hex`, not
/// `-init_`) in the directories of `ENTRY_CORPUS` (separated by `:`), printing each
/// difference. `ENTRY_CORPUS=/path/to/inputs:/path/to/more-inputs
/// cargo nextest run -p ouroboros-evm --test entries --run-ignored only --no-capture`
#[test]
#[ignore = "needs code in ENTRY_CORPUS; see the doc comment"]
fn finder_against_the_push4_pattern() {
    let dirs = std::env::var("ENTRY_CORPUS").unwrap();
    let mut files: Vec<PathBuf> = dirs
        .split(':')
        .flat_map(|dir| {
            std::fs::read_dir(dir)
                .unwrap()
                .map(|entry| entry.unwrap().path())
        })
        .filter(|path| {
            path.extension().is_some_and(|ext| ext == "hex")
                && !path
                    .file_name()
                    .unwrap()
                    .to_string_lossy()
                    .contains("-init_")
        })
        .collect();
    files.sort();
    let (mut same, mut differ, mut stuck, mut functions) = (0, 0, 0, 0);
    for file in &files {
        let text = std::fs::read_to_string(file).unwrap();
        let program = Program::decode(&hex::decode(text.trim()).unwrap());
        let blocks = Blocks::new(&program);
        let found = dispatch(&program, &blocks);
        let ours: std::collections::BTreeSet<(u32, u32)> = found
            .entries
            .iter()
            .filter_map(|entry| match entry.kind {
                EntryKind::Function(selector) => Some((selector, entry.block)),
                EntryKind::Receive | EntryKind::Fallback => None,
            })
            .collect();
        let pattern = adjacent_push4_entries(&program, &blocks);
        functions += ours.len();
        if !found.stuck.is_empty() {
            stuck += 1;
        }
        let name = file.file_name().unwrap().to_string_lossy();
        if ours == pattern {
            same += 1;
        } else {
            differ += 1;
            let only_ours: Vec<_> = ours.difference(&pattern).collect();
            let only_pattern: Vec<_> = pattern.difference(&ours).collect();
            println!(
                "{name}: finder only {only_ours:x?}; pattern only {only_pattern:x?}; stuck {:?}",
                found.stuck
            );
        }
        if !found.stuck.is_empty() && ours == pattern {
            println!("{name}: same entries, stuck {:?}", found.stuck);
        }
    }
    println!(
        "{} codes: {same} same, {differ} differ, {stuck} with stuck paths, {functions} functions found",
        files.len()
    );
}

/// Solar's jump-table dispatch, as Morpho's build has it: short calldata or value in one
/// branch, the selector read at `RETURNDATASIZE` (zero before any call), and a jump to
/// `(selector % 3) * 5 + table`, whose slots jump to buckets comparing by `EQ` or `SUB`.
fn jump_table(before: &[Item]) -> Vec<Item> {
    let mut items = before.to_vec();
    items.extend([
        Item::Push1(4),
        Item::Op(CALLDATASIZE),
        Item::Op(LT),
        Item::Op(CALLVALUE),
        Item::Op(OR),
        Item::To("fail"),
        Item::Op(JUMPI),
        // Value was ruled out by the branch before: this revert can't be reached.
        Item::Op(CALLVALUE),
        Item::To("unreached"),
        Item::Op(JUMPI),
        Item::Op(RETURNDATASIZE),
        Item::Op(CALLDATALOAD),
        Item::Push1(0xe0),
        Item::Op(SHR),
        Item::Push1(3),
        Item::Op(DUP2),
        Item::Op(MOD),
        Item::Push1(5),
        Item::Op(MUL),
        Item::To("table"),
        Item::Op(ADD),
        Item::Op(JUMP),
        // Five bytes a slot: residue 0, 1 (no function) and 2.
        Item::Label("table"),
        Item::To("b0"),
        Item::Op(JUMP),
        Item::Label("s1"),
        Item::To("fail"),
        Item::Op(JUMP),
        Item::Label("s2"),
        Item::To("b2"),
        Item::Op(JUMP),
        // 0x11111112 is 0 modulo 3; 0x11111111 is 2, so it can't be in this slot.
        Item::Label("b0"),
        Item::Op(DUP1),
        Item::Push4(0x1111_1112),
        Item::Op(EQ),
        Item::To("f0"),
        Item::Op(JUMPI),
        Item::Op(DUP1),
        Item::Push4(0x1111_1111),
        Item::Op(EQ),
        Item::To("wrong"),
        Item::Op(JUMPI),
        Item::To("fail"),
        Item::Op(JUMP),
        // 0x22222220 is 2 modulo 3, compared by `SUB`: nonzero when they differ.
        Item::Label("b2"),
        Item::Op(DUP1),
        Item::Push4(0x2222_2220),
        Item::Op(SUB),
        Item::To("fail"),
        Item::Op(JUMPI),
        Item::Label("f2"),
        Item::Op(STOP),
        Item::Label("f0"),
        Item::Op(STOP),
        Item::Label("wrong"),
        Item::Op(STOP),
        Item::Label("unreached"),
    ]);
    items.extend(FAIL);
    items.push(Item::Label("fail"));
    items.extend(FAIL);
    items
}

#[test]
fn a_jump_table_dispatch_finds_each_slots_functions() {
    let items = jump_table(&[]);
    let (found, block) = dispatch_of(&items);
    assert_eq!(
        found.entries,
        [
            function(0x1111_1112, block("f0")),
            function(0x2222_2220, block("f2"))
        ],
        "{found:?}"
    );
    assert!(found.stuck.is_empty(), "{found:?}");
    assert!(found.guards.contains(&block("fail")), "{found:?}");
    assert!(!found.guards.contains(&block("unreached")), "{found:?}");
}

#[test]
fn a_jump_table_slot_with_no_jumpdest_is_a_guard() {
    // `(selector % 2) * 5 + table`: slot 1 lands on a `STOP`, which no jump may reach.
    let mut items = SELECTOR.to_vec();
    items.extend([
        Item::Push1(2),
        Item::Op(DUP2),
        Item::Op(MOD),
        Item::Push1(5),
        Item::Op(MUL),
        Item::To("table"),
        Item::Op(ADD),
        Item::Op(JUMP),
        Item::Label("table"),
        Item::To("b0"),
        Item::Op(JUMP),
        Item::Op(STOP),
        Item::Label("b0"),
        Item::Op(DUP1),
        Item::Push4(0x1111_1112),
        Item::Op(EQ),
        Item::To("f0"),
        Item::Op(JUMPI),
    ]);
    items.extend(FAIL);
    items.extend([Item::Label("f0"), Item::Op(STOP)]);
    let (found, block) = dispatch_of(&items);
    assert_eq!(
        found.entries,
        [function(0x1111_1112, block("f0"))],
        "{found:?}"
    );
    // The jump into slot 1, and the slot-0 bucket's revert.
    assert_eq!(found.guards.len(), 2, "{found:?}");
}

#[test]
fn returndatasize_is_unknown_after_a_call() {
    let mut call = vec![Item::Op(PUSH0); 6];
    call.extend([Item::Op(STATICCALL), Item::Op(POP)]);
    let (found, _) = dispatch_of(&jump_table(&call));
    assert!(functions(&found).is_empty(), "{found:?}");
    assert!(!found.stuck.is_empty(), "{found:?}");
}

/// Solar's `BYTE` table: `byte(selector % 2 + 31, targets)`, then `after`. Slot 0 is byte 31,
/// the bucket's offset; slot 1 is byte 32, past the word, so zero. The value check's revert
/// is at `byte(31, fail)`, which folds.
fn byte_table(after: &[Item]) -> Vec<Item> {
    let mut items = vec![
        Item::Op(CALLVALUE),
        Item::Targets(&["fail"]),
        Item::Push1(31),
        Item::Op(BYTE),
        Item::Op(JUMPI),
    ];
    items.extend(SELECTOR);
    items.extend([
        Item::Push1(2),
        Item::Op(DUP2),
        Item::Op(MOD),
        Item::Push1(31),
        Item::Op(ADD),
        Item::Targets(&["b0"]),
        Item::Op(SWAP1),
        Item::Op(BYTE),
    ]);
    items.extend_from_slice(after);
    items.extend([
        Item::Op(JUMP),
        Item::Label("b0"),
        Item::Op(DUP1),
        Item::Push4(0x1111_1112),
        Item::Op(EQ),
        Item::To("f0"),
        Item::Op(JUMPI),
        Item::Label("fail"),
    ]);
    items.extend(FAIL);
    items.extend([Item::Label("f0"), Item::Op(STOP)]);
    items
}

#[test]
fn a_byte_table_reads_each_slots_target_out_of_a_constant() {
    let items = byte_table(&[]);
    let (found, block) = dispatch_of(&items);
    assert_eq!(
        found.entries,
        [function(0x1111_1112, block("f0"))],
        "{found:?}"
    );
    assert!(found.stuck.is_empty(), "{found:?}");
    assert_eq!(found.tables.len(), 1, "{found:?}");
    assert_eq!(found.tables[0].slots, [block("b0")], "{found:?}");
    // The revert, which the value check and slot 0's other selectors reach, and slot 1's
    // jump to offset 0.
    assert!(found.guards.contains(&block("fail")), "{found:?}");
    assert_eq!(found.guards.len(), 2, "{found:?}");
}

#[test]
fn arithmetic_on_a_byte_tables_target_is_not_followed() {
    let constant_on_top = [Item::Push1(1), Item::Op(ADD)];
    let target_on_top = [Item::Push1(1), Item::Op(SWAP1), Item::Op(ADD)];
    for after in [&constant_on_top[..], &target_on_top[..]] {
        let (found, _) = dispatch_of(&byte_table(after));
        assert!(found.entries.is_empty(), "{found:?}");
        assert_eq!(found.stuck.len(), 1, "{found:?}");
    }
}
