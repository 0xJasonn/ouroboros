//! Measures the contextual control-flow graph (`ouroboros_evm::Graph`) on the real-contract
//! corpus: how many contexts blocks get, and how many edges collapse at the caps or stay
//! unresolved. Each deployed contract's graph is built from block 0, so it holds every function
//! through the dispatcher: the per-program count bounds the per-entry one.
//!
//! `REAL_CORPUS=/path/to/corpus cargo nextest run -p ouroboros-concrete --test cfg_contexts
//! --run-ignored only --no-capture -E 'test(contexts_per_block_on_the_corpus)'`
//!
//! The other ignored tests check or measure more of the graph and the path walks; each one's
//! `ignore` reason names what it needs.

#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::print_stdout,
    reason = "test helpers outside #[test] functions; clippy.toml relaxes these only inside them"
)]

use std::fmt::Write as _;
use std::path::PathBuf;
use std::rc::Rc;
use std::time::Instant;

use ouroboros_concrete::input::{self, Domain};
use ouroboros_concrete::track::{self, Analysis, Detail};
use ouroboros_concrete::{
    Account, Block, Code, Config, Event, Halt, Interp, Outcome, Record, To, Tx, TxLists, World,
    Write,
};
use ouroboros_evm::{Blocks, Graph, Leaf, Program, Succ};

#[expect(dead_code, reason = "the differential tests' helpers")]
mod evm2state;
#[expect(
    dead_code,
    reason = "the corpus helpers also serve tests that replay the sequences"
)]
mod realcorpus;
mod walkcheck;
use evm2state::{evm, transact};
use realcorpus::{TX_GAS, deployed, parse, scenarios};
use walkcheck::Walks;

use alloy_primitives::{Address, B256, Bytes, U256, address};
use revm::{
    Context, InspectCommitEvm, Inspector, MainBuilder, MainContext,
    bytecode::Bytecode,
    context::{BlockEnv, CfgEnv, TxEnv},
    context_interface::{
        ContextTr, JournalTr,
        journaled_state::account::JournaledAccountTr,
        result::{ExecutionResult, Output},
    },
    interpreter::{
        CallInputs, CallOutcome, CallScheme, CreateInputs, CreateOutcome, Gas, InstructionResult,
        Interpreter, InterpreterResult,
        interpreter_types::{Jumps, LegacyBytecode, LoopControl, RuntimeFlag},
    },
    primitives::TxKind,
};

/// Every transfer between blocks evm2 runs, per code address: each `JUMP`, each `JUMPI`
/// with the side it takes, and each fall into a `JUMPDEST`, as (pc, next pc). A halting
/// instruction (an invalid jump) records nothing.
#[derive(Default)]
struct Transfers {
    now: Option<(Address, usize, u8)>,
    seen: std::collections::BTreeMap<Address, std::collections::BTreeSet<(usize, usize)>>,
}

impl evm2::Inspector<evm2::BaseEvmTypes> for Transfers {
    fn step(&mut self, interp: &mut evm2::interpreter::Interpreter<'_, '_, evm2::BaseEvmTypes>) {
        let code = interp.message().code_address;
        self.now = Some((code, interp.pc(), interp.opcode()));
    }

    fn step_end(
        &mut self,
        interp: &mut evm2::interpreter::Interpreter<'_, '_, evm2::BaseEvmTypes>,
    ) {
        let Some((code, pc, op)) = self.now.take() else {
            return;
        };
        if interp.result().is_err() {
            return;
        }
        let next = interp.pc();
        if op == 0x56 || op == 0x57 || (next > pc && interp.opcode() == 0x5b) {
            self.seen.entry(code).or_default().insert((pc, next));
        }
    }
}

/// The cheatcode address the harnesses call (hevm's, which Echidna and Foundry share).
const CHEATS: Address = address!("7109709ECfa91a80626fF3989D68f67F5b1DD12D");

/// The start of forge's error for a prank over one not yet applied.
const PRANK_OVERWRITE: &[u8] = b"vm.prank: cannot overwrite a prank";

/// Transfers per executed code, keyed by code hash so a constructor's steps stay apart
/// from the runtime code, while answering the cheatcodes the Recon harnesses call:
/// `prank`, `startPrank`, `stopPrank`, `assume`, `addr`, `deal`, `load` and `label`. Any other
/// cheatcode returns nothing. A replay need not match Echidna's run: whatever revm executes is
/// a real execution.
#[derive(Default)]
struct FuzzReplay {
    now: Option<(B256, usize, u8)>,
    seen: std::collections::BTreeMap<B256, std::collections::BTreeSet<(usize, usize)>>,
    codes: std::collections::BTreeMap<B256, Vec<u8>>,
    /// Hashes of code run by `CREATE`: init code, with its constructor arguments appended.
    init: std::collections::BTreeSet<B256>,
    /// Cheatcode selectors answered with nothing, and how often.
    unhandled: std::collections::BTreeMap<Vec<u8>, usize>,
    /// The pranking contract, who it calls as, and whether it lasts until `stopPrank`.
    prank: Option<(Address, Address, bool)>,
    /// What the interpreter's `Record` holds for the transaction running, every jump
    /// included, and each frame's code hash in the order the frames started.
    trace: Vec<Event>,
    writes: Vec<Write>,
    frame_codes: Vec<B256>,
    /// Per frame in progress, innermost last: whether it has run an instruction.
    frames: Vec<bool>,
    /// Per frame in progress, innermost last: whether it runs initcode, which the
    /// interpreter reports as `EnterInit` and the walk skips.
    creating: Vec<bool>,
    /// The lengths of `trace` and `writes` before the instruction running now.
    before: (usize, usize),
}

impl<CTX> Inspector<CTX> for FuzzReplay
where
    CTX: ContextTr<
        Journal: JournalTr<
            State = revm::state::EvmState,
            Database = revm::database::CacheDB<revm::database::EmptyDB>,
        >,
    >,
{
    fn call(&mut self, context: &mut CTX, inputs: &mut CallInputs) -> Option<CallOutcome> {
        if inputs.target_address == CHEATS {
            let data = inputs.input.bytes(context);
            let word = |i: usize| data.get(4 + 32 * i..36 + 32 * i);
            let addr = word(0).map(|w| Address::from_slice(&w[12..]));
            let mut result = InstructionResult::Return;
            let mut output = Bytes::new();
            match (data.get(..4), addr) {
                (Some([0xca, 0x66, 0x9f, 0xa7]), Some(to)) => {
                    self.prank = Some((inputs.caller, to, false));
                }
                (Some([0x06, 0x44, 0x7d, 0x56]), Some(to)) => {
                    self.prank = Some((inputs.caller, to, true));
                }
                (Some([0x90, 0xc5, 0x01, 0x3b]), _) => self.prank = None,
                (Some([0x4c, 0x63, 0xe5, 0x62]), _)
                    if word(0).is_some_and(|w| w.iter().all(|&b| b == 0)) =>
                {
                    result = InstructionResult::Revert;
                }
                // `deal(address,uint256)`: set a balance.
                (Some([0xc8, 0x8a, 0x5e, 0x6d]), Some(to)) => {
                    let amount = word(1).map_or(U256::ZERO, U256::from_be_slice);
                    context
                        .journal_mut()
                        .load_account_mut(to)
                        .unwrap()
                        .data
                        .set_balance(amount);
                }
                // `load(address,bytes32)`: read a storage slot.
                (Some([0x66, 0x7f, 0x9d, 0x70]), Some(at)) => {
                    let key = word(1).map_or(U256::ZERO, U256::from_be_slice);
                    let journal = context.journal_mut();
                    journal.load_account(at).unwrap();
                    let slot = journal.sload(at, key).unwrap().data;
                    output = Bytes::copy_from_slice(&slot.to_be_bytes::<32>());
                }
                // `label(address,string)`: only names an address in traces.
                (Some([0xc6, 0x57, 0xc7, 0x18]), _) => {}
                // `addr(uint256)`: the address of a private key.
                (Some([0xff, 0xa1, 0x86, 0x49]), _) => {
                    match word(0).and_then(|key| k256::ecdsa::SigningKey::from_slice(key).ok()) {
                        Some(key) => {
                            let point = key.verifying_key().to_encoded_point(false);
                            let public = alloy_primitives::keccak256(&point.as_bytes()[1..]);
                            let mut word = [0; 32];
                            word[12..].copy_from_slice(&public[12..]);
                            output = Bytes::copy_from_slice(&word);
                        }
                        None => result = InstructionResult::Revert,
                    }
                }
                _ => {
                    *self
                        .unhandled
                        .entry(data.get(..4).unwrap_or(&data).to_vec())
                        .or_default() += 1;
                }
            }
            return Some(CallOutcome::new(
                InterpreterResult::new(result, output, Gas::new(inputs.gas_limit)),
                inputs.return_memory_offset.clone(),
            ));
        }
        if let Some((by, to, lasts)) = self.prank
            && inputs.caller == by
            && !matches!(
                inputs.scheme,
                CallScheme::DelegateCall | CallScheme::CallCode
            )
        {
            inputs.caller = to;
            if !lasts {
                self.prank = None;
            }
        }
        self.frames.push(false);
        self.creating.push(false);
        None
    }

    fn call_end(&mut self, _: &mut CTX, inputs: &CallInputs, outcome: &mut CallOutcome) {
        if inputs.target_address != CHEATS {
            self.frame_end(outcome.result.result.is_ok());
        }
    }

    fn create(&mut self, _: &mut CTX, inputs: &mut CreateInputs) -> Option<CreateOutcome> {
        self.init.insert(inputs.init_code_hash());
        // A prank makes its sender the creator too, as hevm's `OpCreate` and `OpCreate2` and
        // forge do.
        if let Some((by, to, lasts)) = self.prank
            && inputs.caller() == by
        {
            inputs.set_call(to);
            if !lasts {
                self.prank = None;
            }
        }
        self.frames.push(false);
        self.creating.push(true);
        None
    }

    fn create_end(&mut self, _: &mut CTX, _: &CreateInputs, outcome: &mut CreateOutcome) {
        self.frame_end(outcome.result.result.is_ok());
    }

    fn step(&mut self, interp: &mut Interpreter, context: &mut CTX) {
        let hash = interp.bytecode.get_or_calculate_hash();
        self.codes
            .entry(hash)
            .or_insert_with(|| interp.bytecode.bytecode_slice().to_vec());
        self.now = Some((hash, interp.bytecode.pc(), interp.bytecode.opcode()));
        if self.frames.is_empty() {
            self.frames.push(false);
            self.creating.push(false);
        }
        if let Some(ran) = self.frames.last_mut()
            && !*ran
        {
            *ran = true;
            let code = interp
                .input
                .bytecode_address
                .unwrap_or(interp.input.target_address);
            if self.creating.last() == Some(&true) {
                self.trace
                    .push(Event::EnterInit(interp.input.target_address));
            } else {
                self.trace.push(Event::Enter(code));
                self.frame_codes.push(hash);
            }
        }
        self.before = (self.trace.len(), self.writes.len());
        let pc = u32::try_from(interp.bytecode.pc()).unwrap();
        let top = |i| interp.stack.peek(i).ok();
        match interp.bytecode.opcode() {
            0x56 => {
                if let Some(to) = top(0) {
                    self.trace.push(Event::Jump {
                        pc,
                        to: to.saturating_to(),
                    });
                }
            }
            0x57 => {
                if let (Some(to), Some(cond)) = (top(0), top(1)) {
                    let taken = !cond.is_zero();
                    self.trace.push(Event::Branch { pc, taken });
                    if taken {
                        self.trace.push(Event::Jump {
                            pc,
                            to: to.saturating_to(),
                        });
                    }
                }
            }
            0x55 => {
                if !interp.runtime_flag.is_static()
                    && let (Some(key), Some(new)) = (top(0), top(1))
                {
                    self.trace.push(Event::Store { pc });
                    // The value before, read from the journal (or the database for a slot
                    // not loaded yet) rather than by an `sload`, which would warm the slot
                    // and change the gas the run pays.
                    let address = interp.input.target_address;
                    let (db, state) = context.journal().db_and_state();
                    let old = state
                        .get(&address)
                        .and_then(|account| account.storage.get(&key))
                        .map(|slot| slot.present_value)
                        .or_else(|| {
                            db.cache
                                .accounts
                                .get(&address)
                                .and_then(|account| account.storage.get(&key))
                                .copied()
                        })
                        .unwrap_or_default();
                    self.writes.push(Write {
                        address,
                        key,
                        old,
                        new,
                    });
                }
            }
            _ => {}
        }
    }

    fn step_end(&mut self, interp: &mut Interpreter, _: &mut CTX) {
        if interp.bytecode.instruction_result().is_some_and(out_of_gas) {
            let (trace, writes) = self.before;
            self.trace.truncate(trace);
            self.writes.truncate(writes);
        }
        let Some((code, pc, op)) = self.now.take() else {
            return;
        };
        if interp.bytecode.instruction_result().is_some() {
            return;
        }
        let next = interp.bytecode.pc();
        if op == 0x56 || op == 0x57 || (next > pc && interp.bytecode.opcode() == 0x5b) {
            self.seen.entry(code).or_default().insert((pc, next));
        }
    }
}

impl FuzzReplay {
    fn frame_end(&mut self, success: bool) {
        self.creating.pop();
        if self.frames.pop().is_some_and(|ran| ran) {
            self.trace.push(Event::Exit { success });
        }
    }
}

/// As the differential tests' oracle: the instruction ran out of gas, so recorded nothing.
fn out_of_gas(result: InstructionResult) -> bool {
    matches!(
        result,
        InstructionResult::OutOfGas
            | InstructionResult::MemoryOOG
            | InstructionResult::MemoryLimitOOG
            | InstructionResult::PrecompileOOG
            | InstructionResult::InvalidOperandOOG
            | InstructionResult::ReentrancySentryOOG
    )
}

/// The graphs from block 0 and from each entry the dispatcher hands calls to.
fn fuzz_graphs(program: &Program, blocks: &Blocks) -> Vec<Graph> {
    let entries = ouroboros_evm::dispatch(program, blocks).entries;
    let mut roots: Vec<u32> = std::iter::once(0)
        .chain(entries.iter().map(|entry| entry.block))
        .collect();
    roots.sort_unstable();
    roots.dedup();
    roots
        .into_iter()
        .map(|root| Graph::new(program, blocks, root, &[]))
        .collect()
}

/// Every edge (pc of the source block's last instruction, start pc of the target) of the
/// graphs, and the source blocks' pcs whose edges end at a collapse.
fn graph_edges(
    program: &Program,
    blocks: &Blocks,
    graphs: &[Graph],
) -> (
    std::collections::BTreeSet<(usize, usize)>,
    std::collections::BTreeSet<usize>,
) {
    let instrs = program.instrs();
    let start = |b: u32| instrs[blocks.instrs(b).start].pc.get();
    let last = |b: u32| instrs[blocks.instrs(b).end - 1].pc.get();
    let mut edges = std::collections::BTreeSet::new();
    let mut cut = std::collections::BTreeSet::new();
    for graph in graphs {
        for n in 0..u32::try_from(graph.len()).unwrap() {
            let from = graph.block(n).unwrap();
            for succ in graph.successors(n) {
                match *succ {
                    Succ::Node(m) => {
                        edges.insert((last(from), start(graph.block(m).unwrap())));
                    }
                    Succ::Leaf(Leaf::Collapsed) => {
                        cut.insert(last(from));
                    }
                    Succ::Leaf(Leaf::Exit | Leaf::Guard | Leaf::Unresolved | Leaf::Infeasible) => {}
                }
            }
        }
    }
    (edges, cut)
}

/// The revm the fuzz-corpus replays run on: hevm's block and limits as Echidna sets them.
macro_rules! replay_evm {
    () => {
        Context::mainnet()
            .with_db(revm::database::CacheDB::new(
                revm::database::EmptyDB::default(),
            ))
            .modify_block_chained(|b: &mut BlockEnv| {
                b.gas_limit = u64::MAX;
                b.basefee = 0;
                b.timestamp = U256::from(1_524_785_992u64);
                b.number = U256::from(4_370_000u64);
            })
            .modify_cfg_chained(|c: &mut CfgEnv| {
                c.disable_nonce_check = true;
                c.disable_eip3607 = true;
                c.tx_gas_limit_cap = Some(u64::MAX);
                c.limit_contract_code_size = Some(usize::MAX);
                c.limit_contract_initcode_size = Some(usize::MAX);
            })
            .build_mainnet_with_inspector(FuzzReplay::default())
    };
}

/// Runs the deployment lines of a replay file (`fund`, `install`) from `lines`, stopping at
/// the first `seq`, and returns the deployed state and the gas each `install` used.
fn deploy(
    project: &str,
    lines: &mut std::iter::Peekable<std::str::Lines<'_>>,
) -> (revm::database::CacheDB<revm::database::EmptyDB>, Vec<u64>) {
    let hex = |s: &str| {
        if s == "-" {
            Vec::new()
        } else {
            alloy_primitives::hex::decode(s).unwrap()
        }
    };
    let mut evm = replay_evm!();
    let mut gas = Vec::new();

    // Solidity checks a callee has code before calling it, and the inspector answers the
    // cheatcodes before this code runs.
    let stop = Bytecode::new_raw(Bytes::from_static(&[0x00]));
    evm.ctx.journaled_state.database.insert_account_info(
        CHEATS,
        revm::state::AccountInfo {
            code_hash: stop.hash_slow(),
            code: Some(stop),
            ..Default::default()
        },
    );
    // Deployment: funds, then init code run at fixed addresses, as hevm does for Echidna.
    while let Some(line) = lines.next_if(|line| !line.starts_with("seq")) {
        let f: Vec<&str> = line.split(' ').collect();
        let db = &mut evm.ctx.journaled_state.database;
        match f[0] {
            "fund" => {
                let address: Address = f[1].parse().unwrap();
                let mut info = db
                    .cache
                    .accounts
                    .get(&address)
                    .map_or_default(|a| a.info.clone());
                info.balance = U256::from_str_radix(f[2], 16).unwrap();
                db.insert_account_info(address, info);
            }
            "install" => {
                let (from, address): (Address, Address) =
                    (f[1].parse().unwrap(), f[2].parse().unwrap());
                let init = Bytecode::new_raw(hex(f[3]).into());
                let mut info = db
                    .cache
                    .accounts
                    .get(&address)
                    .map_or_default(|a| a.info.clone());
                info.nonce = 1;
                info.code_hash = init.hash_slow();
                info.code = Some(init);
                db.insert_account_info(address, info);
                let result = evm
                    .inspect_tx_commit(TxEnv {
                        caller: from,
                        kind: TxKind::Call(address),
                        gas_limit: 1 << 40,
                        gas_price: 0,
                        chain_id: Some(1),
                        ..TxEnv::default()
                    })
                    .unwrap();
                gas.push(result.tx_gas_used());
                let unhandled = &evm.inspector.unhandled;
                let ExecutionResult::Success {
                    output: Output::Call(runtime),
                    ..
                } = result
                else {
                    panic!(
                        "{project}: init code at {address} failed: {result:?}; unhandled cheatcodes {unhandled:x?}"
                    );
                };
                let db = &mut evm.ctx.journaled_state.database;
                let mut info = db.cache.accounts[&address].info.clone();
                let runtime = Bytecode::new_raw(runtime);
                info.code_hash = runtime.hash_slow();
                info.code = Some(runtime);
                db.insert_account_info(address, info);
            }
            other => panic!("{project}: unknown line {other}"),
        }
    }
    (evm.ctx.journaled_state.database.clone(), gas)
}

/// The replay files in `FUZZ_REPLAYS`, sorted.
fn replay_files() -> Vec<PathBuf> {
    let dir = PathBuf::from(std::env::var("FUZZ_REPLAYS").expect("FUZZ_REPLAYS"));
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "replay"))
        .collect();
    files.sort();
    files
}

/// The deployment lines of each replay file in `FUZZ_REPLAYS` (see
/// `every_transfer_in_fuzz_corpora`), run through the concrete interpreter as `deploy` runs
/// them through revm: each `install` must use the gas it does in revm, and every account that
/// isn't empty must end with the same code, nonce, balance and storage.
#[test]
#[ignore = "needs replay files in FUZZ_REPLAYS; see every_transfer_in_fuzz_corpora"]
fn the_interpreter_deploys_the_replay_harnesses_as_revm_does() {
    let (mut differ, mut compared) = (Vec::new(), 0usize);
    'files: for file in replay_files() {
        let project = file.file_stem().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(&file).unwrap();
        let (deployed, revm_gas) = deploy(&project, &mut text.lines().peekable());
        let mut interp = replay_interp(World::default());
        interp.config.tx_gas_cap = false;
        interp.config.code_size_limit = usize::MAX;
        let fork = interp.config.hardfork;
        let code = |bytes: &[u8]| std::rc::Rc::new(Code::new(bytes, fork));
        fn account<'w>(
            world: &'w mut World,
            address: Address,
            empty: &Rc<Code>,
        ) -> &'w mut Account {
            world
                .accounts
                .entry(address)
                .or_insert_with(|| Account::with_code(Rc::clone(empty)))
        }
        let empty = code(&[]);
        account(&mut interp.world, CHEATS, &empty).code = code(&[0x00]);
        let mut gas = Vec::new();
        for line in text.lines().take_while(|line| !line.starts_with("seq")) {
            let f: Vec<&str> = line.split(' ').collect();
            match f[0] {
                "fund" => {
                    account(&mut interp.world, f[1].parse().unwrap(), &empty).balance =
                        U256::from_str_radix(f[2], 16).unwrap();
                }
                "install" => {
                    let (from, address): (Address, Address) =
                        (f[1].parse().unwrap(), f[2].parse().unwrap());
                    let init = alloy_primitives::hex::decode(f[3]).unwrap();
                    let target = account(&mut interp.world, address, &empty);
                    target.code = code(&init);
                    target.nonce = 1;
                    let outcome = interp.transact(&Tx {
                        caller: from,
                        origin: from,
                        to: To::Call(address),
                        value: U256::ZERO,
                        input: Vec::new(),
                        gas_price: U256::ZERO,
                        gas_limit: 1 << 40,
                        lists: TxLists::default(),
                    });
                    let runtime = match outcome {
                        Outcome::Halted(Halt::Return(runtime)) => runtime,
                        Outcome::Unsupported { what, .. } => {
                            println!("{project}: not compared, {address} needs {what:?}");
                            continue 'files;
                        }
                        other @ (Outcome::Halted(_)
                        | Outcome::JumpLimit
                        | Outcome::Rejected(_)
                        | Outcome::AssertionFailed
                        | Outcome::AssumedAway
                        | Outcome::Diverged(_)
                        | Outcome::Fork(_)) => {
                            panic!("{project}: init code at {address}: {other:?}")
                        }
                    };
                    gas.push(interp.gas_used);
                    account(&mut interp.world, address, &empty).code = code(&runtime);
                }
                other => panic!("{project}: unknown line {other}"),
            }
        }
        if gas != revm_gas {
            differ.push(format!(
                "{project}: install gas {gas:?}, revm's {revm_gas:?}"
            ));
        }
        let summary = |world: &World| {
            world
                .accounts
                .iter()
                .filter(|(_, account)| {
                    !account.code.bytes().is_empty()
                        || account.nonce != 0
                        || !account.balance.is_zero()
                        || account.storage.iter().any(|(_, value)| !value.is_zero())
                })
                .map(|(&address, account)| {
                    let mut storage: Vec<(U256, U256)> = account
                        .storage
                        .iter()
                        .filter(|(_, value)| !value.is_zero())
                        .map(|(&key, &value)| (key, value))
                        .collect();
                    storage.sort();
                    let state = (
                        account.code.bytes().to_vec(),
                        account.nonce,
                        account.balance,
                        storage,
                    );
                    (address, state)
                })
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        let (ours, theirs) = (summary(&interp.world), summary(&world_of(&deployed)));
        let only_theirs = theirs.keys().filter(|address| !ours.contains_key(*address));
        for address in ours.keys().chain(only_theirs) {
            if ours.get(address) != theirs.get(address) {
                differ.push(format!("{project}: account {address} differs"));
            }
        }
        compared += 1;
        println!(
            "{project}: {} installs, {} accounts compared",
            gas.len(),
            theirs.len()
        );
    }
    assert!(differ.is_empty(), "{differ:#?}");
    assert!(compared > 0, "no replay file was compared");
}

/// Replays a replay file's sequences (`lines` after the deployment) from `deployed` in
/// revm, walking every transaction: the transfers, the walks, and the sequences,
/// transactions and successes counted. `each` sees every line's fields after revm ran it,
/// with the walks for a transaction revm ran and revm's state after it.
fn run_sequences<'a>(
    project: &str,
    lines: impl Iterator<Item = &'a str>,
    deployed: &revm::database::CacheDB<revm::database::EmptyDB>,
    mut each: impl FnMut(
        &[&str],
        Option<RevmWalks<'_>>,
        &revm::database::CacheDB<revm::database::EmptyDB>,
    ),
) -> (FuzzReplay, Walks, (usize, usize, usize)) {
    let hex = |s: &str| {
        if s == "-" {
            Vec::new()
        } else {
            alloy_primitives::hex::decode(s).unwrap()
        }
    };
    let mut evm = replay_evm!();
    let (mut sequences, mut txs, mut succeeded) = (0, 0, 0);
    let mut replay = FuzzReplay::default();
    let mut walks = Walks::default();
    let mut analyses: std::collections::BTreeMap<B256, Analysis> =
        std::collections::BTreeMap::new();
    for line in lines {
        let f: Vec<&str> = line.split(' ').collect();
        if f[0] == "seq" {
            sequences += 1;
            replay.prank = None;
            evm.ctx.journaled_state.database = deployed.clone();
            evm.ctx.block.timestamp = U256::from(1_524_785_992u64);
            evm.ctx.block.number = U256::from(4_370_000u64);
            each(&f, None, &evm.ctx.journaled_state.database);
            continue;
        }
        evm.ctx.block.timestamp += U256::from_str_radix(f[4], 16).unwrap();
        evm.ctx.block.number += U256::from_str_radix(f[5], 16).unwrap();
        if f[6] == "0" {
            each(&f, None, &evm.ctx.journaled_state.database);
            continue;
        }
        txs += 1;
        let (from, value): (Address, U256) = (
            f[1].parse().unwrap(),
            U256::from_str_radix(f[3], 16).unwrap(),
        );
        // Echidna credits the value to the receiver without debiting the sender
        // (`setupTx`), so the sender gets the value first.
        let db = &mut evm.ctx.journaled_state.database;
        let mut info = db
            .cache
            .accounts
            .get(&from)
            .map_or_default(|a| a.info.clone());
        info.balance = info.balance.saturating_add(value);
        db.insert_account_info(from, info);
        std::mem::swap(&mut evm.inspector, &mut replay);
        let result = evm.inspect_tx_commit(TxEnv {
            caller: from,
            kind: TxKind::Call(f[2].parse().unwrap()),
            value,
            data: hex(f[7]).into(),
            gas_limit: f[6].parse().unwrap(),
            gas_price: 0,
            chain_id: Some(1),
            ..TxEnv::default()
        });
        succeeded += usize::from(result.unwrap().is_success());
        std::mem::swap(&mut evm.inspector, &mut replay);
        let frame_codes = std::mem::take(&mut replay.frame_codes);
        let walked = walks.check(
            &std::mem::take(&mut replay.trace),
            &std::mem::take(&mut replay.writes),
            &frame_codes,
            &replay.codes,
            &mut analyses,
            project,
        );
        let revm = RevmWalks {
            walks: &walked,
            frame_codes: &frame_codes,
            codes: &replay.codes,
        };
        each(&f, Some(revm), &evm.ctx.journaled_state.database);
        replay.frames.clear();
    }
    (replay, walks, (sequences, txs, succeeded))
}

/// The deployed state copied into a `World` for the concrete interpreter.
fn world_of(
    deployed: &revm::database::CacheDB<revm::database::EmptyDB>,
) -> ouroboros_concrete::World {
    let mut world = World::default();
    for (&address, account) in &deployed.cache.accounts {
        let code = account
            .info
            .code
            .as_ref()
            .map_or_default(|code| code.original_bytes().to_vec());
        let mut ours = Account::with_code(std::rc::Rc::new(Code::new(
            &code,
            ouroboros_concrete::Config::default().hardfork,
        )));
        ours.balance = account.info.balance;
        ours.nonce = account.info.nonce;
        ours.storage = account
            .storage
            .iter()
            .filter(|(_, v)| !v.is_zero())
            .map(|(k, v)| (*k, *v))
            .collect();
        world.accounts.insert(address, ours);
    }
    world
}

/// The concrete interpreter on `world`, with cheatcodes and the replay's block.
fn replay_interp(
    world: ouroboros_concrete::World,
) -> ouroboros_concrete::Interp<'static, ouroboros_concrete::Record> {
    let block = Block {
        timestamp: U256::from(1_524_785_992u64),
        number: U256::from(4_370_000u64),
        gas_limit: U256::from(u64::MAX),
        chain_id: U256::from(1u8),
        ..Block::default()
    };
    let config = Config {
        cheatcodes: true,
        ..Config::default()
    };
    Interp::new(world, block, config, Record::default())
}

/// One transaction's walks from revm's trace, each frame's code hash in the order the frames
/// started, and the code of each hash.
#[derive(Clone, Copy)]
struct RevmWalks<'a> {
    walks: &'a [track::FrameWalk],
    frame_codes: &'a [B256],
    codes: &'a std::collections::BTreeMap<B256, Vec<u8>>,
}

/// Walks the interpreter's last transaction: each frame's code, in the order the frames
/// started, and its walk. A frame whose account the transaction's revert removed (a
/// contract it created) takes its code from `revm`'s same frame, if given.
fn walk_interp(
    interp: &ouroboros_concrete::Interp<'_, ouroboros_concrete::Record>,
    analyses: &mut std::collections::BTreeMap<B256, Analysis>,
    revm: Option<RevmWalks<'_>>,
) -> (Vec<B256>, Vec<track::FrameWalk>) {
    let mut codes = Vec::new();
    for event in &interp.rec.trace {
        if let Event::Enter(address) = event {
            let hash = if let Some(account) = interp.world.accounts.get(address) {
                let hash = account.code.hash();
                analyses
                    .entry(hash)
                    .or_insert_with(|| Analysis::new(account.code.bytes()));
                hash
            } else if let Some(revm) = revm
                && let Some(&hash) = revm.frame_codes.get(codes.len())
                && let Some(bytes) = revm.codes.get(&hash)
            {
                analyses.entry(hash).or_insert_with(|| Analysis::new(bytes));
                hash
            } else {
                B256::ZERO
            };
            codes.push(hash);
        }
    }
    let next = std::cell::Cell::new(0);
    let frames = track::walk(
        &interp.rec.trace,
        &interp.rec.writes,
        |_| {
            let k = next.replace(next.get() + 1);
            codes.get(k).and_then(|hash| analyses.get(hash))
        },
        Detail::Full,
    );
    // The walk for pruned ids alone, as the campaign's, must find the same pieces and ends.
    next.set(0);
    let pruned = track::walk(
        &interp.rec.trace,
        &interp.rec.writes,
        |_| {
            let k = next.replace(next.get() + 1);
            codes.get(k).and_then(|hash| analyses.get(hash))
        },
        Detail::Pruned,
    );
    let ids = |walk: &track::FrameWalk| {
        let pieces: Vec<_> = walk.pruned.iter().map(|p| (p.start, p.id, p.end)).collect();
        (walk.function, walk.end, pieces)
    };
    assert_eq!(
        pruned.iter().map(ids).collect::<Vec<_>>(),
        frames.iter().map(ids).collect::<Vec<_>>(),
        "pruned walks of the interpreter's trace"
    );
    (codes, frames)
}

/// Where two walks of one transaction first differ: frame, then field, then piece.
fn first_difference(
    project: &str,
    f: &[&str],
    ours: &[track::FrameWalk],
    theirs: &[track::FrameWalk],
) -> String {
    let tx = format!("{project} tx from {} data {:.10}…", f[1], f[7]);
    let Some((k, (a, b))) = ours
        .iter()
        .zip(theirs)
        .enumerate()
        .find(|(_, (a, b))| a != b)
    else {
        return format!("{tx}: {} frames ours, {} revm's", ours.len(), theirs.len());
    };
    let frame = format!("{tx}: frame {k}, function {:?}", a.function);
    if a.end != b.end {
        return format!("{frame}: ends {:?}, revm's {:?}", a.end, b.end);
    }
    for (name, x, y) in [("full", &a.full, &b.full), ("pruned", &a.pruned, &b.pruned)] {
        if x != y {
            let at = x.iter().zip(y).position(|(p, q)| p != q);
            return format!(
                "{frame}: {name} pieces differ ({} ours, {} revm's) at {at:?}: ours {:?}, revm's {:?}",
                x.len(),
                y.len(),
                at.and_then(|i| x.get(i)),
                at.and_then(|i| y.get(i)),
            );
        }
    }
    format!(
        "{frame}: changing writes {:?}, revm's {:?}; code {}, revm's {}",
        a.changing_writes, b.changing_writes, a.code, b.code
    )
}

/// Replays the fuzzer corpora (`FUZZ_REPLAYS`, as `every_transfer_in_fuzz_corpora`) through
/// revm and the concrete interpreter side by side, and requires each transaction's walks
/// from the interpreter's trace to equal those from revm's. revm reports every jump; the
/// interpreter leaves out the ones it resolves at load, on some visits only, so this is the
/// tracker's check on the traces it gets in a fuzzer. After a transaction the interpreter
/// doesn't support (counted), it takes revm's state and goes on.
#[test]
#[ignore = "needs replay files in FUZZ_REPLAYS; see the doc comment"]
fn interpreter_traces_walk_as_revm_traces_do() {
    let dir = PathBuf::from(std::env::var("FUZZ_REPLAYS").expect("FUZZ_REPLAYS"));
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "replay"))
        .collect();
    files.sort();
    let mut differ = Vec::new();
    for file in files {
        let project = file.file_stem().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(&file).unwrap();
        let mut lines = text.lines().peekable();
        let (deployed, _) = deploy(&project, &mut lines);
        let world = world_of(&deployed);
        let mut interp = replay_interp(world.clone());
        let mut analyses = std::collections::BTreeMap::new();
        let (mut compared, mut frames, mut unsupported) = (0usize, 0usize, 0usize);
        let mut overwrites = 0usize;
        let mut differing = 0usize;
        run_sequences(&project, lines, &deployed, |f, walked, after| {
            if f[0] == "seq" {
                interp.world = world.clone();
                interp.block.timestamp = U256::from(1_524_785_992u64);
                interp.block.number = U256::from(4_370_000u64);
                return;
            }
            interp.block.timestamp += U256::from_str_radix(f[4], 16).unwrap();
            interp.block.number += U256::from_str_radix(f[5], 16).unwrap();
            let Some(revm) = walked else { return };
            let theirs = revm.walks;
            let (from, value): (Address, U256) = (
                f[1].parse().unwrap(),
                U256::from_str_radix(f[3], 16).unwrap(),
            );
            let sender = interp.world.accounts.entry(from).or_insert_with(|| {
                ouroboros_concrete::Account::with_code(std::rc::Rc::new(
                    ouroboros_concrete::Code::new(
                        &[],
                        ouroboros_concrete::Config::default().hardfork,
                    ),
                ))
            });
            sender.balance = sender.balance.saturating_add(value);
            interp.rec.clear();
            let outcome = interp.transact(&Tx {
                caller: from,
                origin: from,
                to: ouroboros_concrete::To::Call(f[2].parse().unwrap()),
                value,
                input: if f[7] == "-" {
                    Vec::new()
                } else {
                    alloy_primitives::hex::decode(f[7]).unwrap()
                },
                gas_price: U256::ZERO,
                gas_limit: f[6].parse().unwrap(),
                lists: TxLists::default(),
            });
            if matches!(outcome, Outcome::Unsupported { .. }) {
                unsupported += 1;
                interp.world = world_of(after);
                return;
            }
            // forge refuses a prank over one not yet applied; hevm, whose corpora these are,
            // replaces it. The runs part there, so the transaction isn't compared.
            if let Outcome::Halted(Halt::Revert(data)) = &outcome
                && data
                    .windows(PRANK_OVERWRITE.len())
                    .any(|w| w == PRANK_OVERWRITE)
            {
                overwrites += 1;
                interp.world = world_of(after);
                return;
            }
            let (_, ours) = walk_interp(&interp, &mut analyses, Some(revm));
            compared += 1;
            frames += ours.len();
            if ours != theirs {
                differing += 1;
                if differ.len() < 12 {
                    differ.push(first_difference(&project, f, &ours, theirs));
                }
            }
        });
        println!(
            "{project}: {compared} transactions compared ({frames} frames), {differing} with \
             walks that differ, {unsupported} unsupported and {overwrites} prank overwrites \
             forge refuses (revm's state taken after each)"
        );
    }
    assert!(differ.is_empty(), "walks that differ: {differ:#?}");
}

/// Replays fuzzer corpora (`FUZZ_REPLAYS`: a directory of `*.replay` files that
/// a converter writes from Echidna corpora) in revm: each
/// transfer an executed code runs must be an edge of its graph, except where the graph cuts
/// on purpose (a collapse), which is counted. With `DUMP`, writes each executed
/// code, our graph and the transfers as `<file>-{exec,init}_<hash>.{hex,ours.json,observed.json}`
/// (`init` for code run by `CREATE`) for comparing other CFG tools.
#[test]
#[ignore = "needs replay files in FUZZ_REPLAYS; see the doc comment"]
fn every_transfer_in_fuzz_corpora() {
    let dir = PathBuf::from(std::env::var("FUZZ_REPLAYS").expect("FUZZ_REPLAYS"));
    let dump_to = std::env::var("DUMP").ok();
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "replay"))
        .collect();
    files.sort();
    let mut bugs = Vec::new();
    let mut walk_bugs = Vec::new();
    let mut past_cuts = Vec::new();
    for file in files {
        let project = file.file_stem().unwrap().to_string_lossy().into_owned();
        let text = std::fs::read_to_string(&file).unwrap();
        let mut lines = text.lines().peekable();
        let (deployed, _) = deploy(&project, &mut lines);
        let (replay, mut walks, (sequences, txs, succeeded)) =
            run_sequences(&project, lines, &deployed, |_, _, _| {});
        let (mut checked, mut cut_edges) = (0, 0);
        // Transfers past a collapsed node. None on these corpora since the dispatcher's entries
        // get their own graphs; without them Centrifuge had 5,350.
        let mut past_cut = Vec::new();
        for (hash, observed) in &replay.seen {
            let code = &replay.codes[hash];
            let program = Program::decode(code);
            let blocks = Blocks::new(&program);
            let graphs = fuzz_graphs(&program, &blocks);
            let (edges, cut) = graph_edges(&program, &blocks, &graphs);
            for edge in observed {
                checked += 1;
                if edges.contains(edge) {
                } else if cut.contains(&edge.0) {
                    cut_edges += 1;
                } else if !cut.is_empty() {
                    past_cut.push((code.len(), *edge));
                } else {
                    bugs.push((project.clone(), code.len(), *edge));
                }
            }
            if let Some(dump_dir) = &dump_to {
                let kind = if replay.init.contains(hash) {
                    "init"
                } else {
                    "exec"
                };
                let label = format!("{project}-{kind}_{}", &hash.to_string()[2..10]);
                let graphs: Vec<&Graph> = graphs.iter().collect();
                dump(dump_dir, &label, code, &program, &blocks, &graphs);
                let edges: Vec<String> =
                    observed.iter().map(|(a, b)| format!("[{a},{b}]")).collect();
                std::fs::write(
                    std::path::Path::new(dump_dir).join(format!("{label}.observed.json")),
                    format!("{{\"name\":\"{label}\",\"edges\":[{}]}}\n", edges.join(",")),
                )
                .unwrap();
            }
        }
        if !replay.unhandled.is_empty() {
            println!(
                "{project}: cheatcodes answered with nothing (selector, calls): {:x?}",
                replay.unhandled
            );
        }
        let init = replay
            .seen
            .keys()
            .filter(|hash| replay.init.contains(*hash))
            .count();
        println!(
            "{project}: {sequences} sequences, {txs} transactions ({succeeded} succeeded), {} runtime codes and {init} init codes \
             run, {checked} distinct transfers, {cut_edges} at a deliberate cut, {} past one",
            replay.seen.len() - init,
            past_cut.len()
        );
        past_cut.sort_unstable();
        past_cut.dedup();
        for &(size, edge) in &past_cut {
            past_cuts.push((project.clone(), size, edge));
        }
        walks.report(&project);
        walk_bugs.append(&mut walks.bugs);
    }
    assert!(
        bugs.is_empty(),
        "transfers revm ran that the graph lacks (project, code size, (pc, next)): {bugs:?}"
    );
    assert!(
        past_cuts.is_empty(),
        "transfers past a collapsed node (project, code size, (pc, next)): {past_cuts:?}"
    );
    assert!(
        walk_bugs.is_empty(),
        "walks that lost their frame or don't decode: {walk_bugs:#?}"
    );
}

/// Replays every sequence of the corpus in evm2: each transfer a deployed code runs must be
/// an edge of its graph from block 0, or the graph dropped a real path. With `DUMP` set to
/// the directory `contexts_per_block_on_the_corpus` wrote, also writes the transfers as
/// `<label>.observed.json` next to the `<label>.hex` with the same code, the ground truth
/// for comparing other CFG tools.
#[test]
#[ignore = "needs a real-contract corpus in REAL_CORPUS; see the module docs"]
fn every_transfer_evm2_runs_is_an_edge() {
    // One corpus directory or several, joined like PATH: their transfers are pooled.
    let corpora: Vec<PathBuf> =
        std::env::split_paths(&std::env::var_os("REAL_CORPUS").expect("REAL_CORPUS")).collect();
    let dir = std::env::var("DUMP").ok().map(PathBuf::from);
    let mut labels = std::collections::BTreeMap::new();
    for entry in dir.iter().flat_map(|dir| std::fs::read_dir(dir).unwrap()) {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|ext| ext == "hex") {
            let hex = std::fs::read_to_string(&path).unwrap().trim().to_owned();
            labels.insert(
                hex,
                path.file_stem().unwrap().to_string_lossy().into_owned(),
            );
        }
    }
    let mut by_code =
        std::collections::BTreeMap::<String, std::collections::BTreeSet<(usize, usize)>>::new();
    let (mut txs, mut sequences) = (0, 0);
    for scenario_dir in corpora.iter().flat_map(|corpus| scenarios(corpus)) {
        let name = scenario_dir
            .file_name()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let scenario = parse(&scenario_dir.join("txs.txt"));
        let (start, _) = deployed(&scenario, &name);
        for sequence in &scenario.sequences {
            sequences += 1;
            let mut state = start.clone();
            let mut evm = evm(&state);
            let mut transfers = Transfers::default();
            for call in sequence {
                txs += 1;
                let _ = transact(
                    &mut evm,
                    &mut state,
                    call.from,
                    TxKind::Call(call.to),
                    call.value,
                    &call.data,
                    TX_GAS,
                    &mut transfers,
                );
            }
            for (address, edges) in transfers.seen {
                let Some((_, _, code, _)) =
                    state.get(&address).filter(|account| !account.2.is_empty())
                else {
                    continue;
                };
                by_code
                    .entry(alloy_primitives::hex::encode(code))
                    .or_default()
                    .extend(edges);
            }
        }
    }
    let mut missed = Vec::new();
    let mut checked = 0;
    for (code, observed) in &by_code {
        let bytes = alloy_primitives::hex::decode(code).unwrap();
        let program = Program::decode(&bytes);
        let blocks = Blocks::new(&program);
        let graph = Graph::new(&program, &blocks, 0, &[]);
        let instrs = program.instrs();
        let start = |b: u32| instrs[blocks.instrs(b).start].pc.get();
        let last = |b: u32| instrs[blocks.instrs(b).end - 1].pc.get();
        let edges: std::collections::BTreeSet<(usize, usize)> = (0..u32::try_from(graph.len())
            .unwrap())
            .flat_map(|n| {
                let from = last(graph.block(n).unwrap());
                graph
                    .successors(n)
                    .iter()
                    .filter_map(move |succ| match *succ {
                        Succ::Node(m) => Some((from, m)),
                        Succ::Leaf(_) => None,
                    })
            })
            .map(|(from, m)| (from, start(graph.block(m).unwrap())))
            .collect();
        checked += observed.len();
        missed.extend(observed.difference(&edges).map(|&edge| (bytes.len(), edge)));
    }
    assert!(
        missed.is_empty(),
        "transfers evm2 ran that the graph lacks (code size, (pc, next)): {missed:?}"
    );
    println!(
        "{checked} distinct transfers over {} codes, all in the graph",
        by_code.len()
    );
    let Some(dir) = dir else {
        return;
    };
    let mut written = 0;
    for (code, edges) in &by_code {
        let Some(label) = labels.get(code) else {
            println!(
                "observed code with no dumped graph ({} bytes)",
                code.len() / 2
            );
            continue;
        };
        let edges: Vec<String> = edges.iter().map(|(a, b)| format!("[{a},{b}]")).collect();
        std::fs::write(
            dir.join(format!("{label}.observed.json")),
            format!("{{\"name\":\"{label}\",\"edges\":[{}]}}\n", edges.join(",")),
        )
        .unwrap();
        written += 1;
    }
    println!(
        "{sequences} sequences, {txs} transactions; observed transfers written for {written} codes"
    );
}

#[test]
#[ignore = "needs a real-contract corpus in REAL_CORPUS; see the module docs"]
fn contexts_per_block_on_the_corpus() {
    let corpus = PathBuf::from(std::env::var("REAL_CORPUS").expect("REAL_CORPUS"));
    let mut seen = std::collections::BTreeSet::new();
    let mut worst = 0;
    println!(
        "{:<40} {:>6} {:>7} {:>8} {:>7} {:>6} {:>5} {:>5} {:>6} {:>6} {:>8}",
        "contract",
        "bytes",
        "blocks",
        "reached",
        "nodes",
        "maxctx",
        "unres",
        "recur",
        "c.dep",
        "c.wid",
        "build_us"
    );
    for dir in scenarios(&corpus) {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        let scenario = parse(&dir.join("txs.txt"));
        let (state, contracts) = deployed(&scenario, &name);
        for address in contracts {
            let code = state[&address].2.clone();
            // The same code deployed twice (two tokens) is measured once.
            if !seen.insert(code.clone()) {
                continue;
            }
            let program = Program::decode(&code);
            let blocks = Blocks::new(&program);
            let start = Instant::now();
            let graph = Graph::new(&program, &blocks, 0, &[]);
            let micros = start.elapsed().as_micros();
            let stats = graph.stats();
            worst = worst.max(stats.max_contexts);
            let label = format!("{name}/{}", &address.to_string()[..8]);
            if let Ok(dir) = std::env::var("DUMP") {
                dump(
                    &dir,
                    &label.replace('/', "_"),
                    &code,
                    &program,
                    &blocks,
                    &[&graph],
                );
            }
            if std::env::var("SHOW_UNRESOLVED").is_ok() {
                show_leaf(&label, &program, &blocks, &graph, Leaf::Unresolved);
            }
            println!(
                "{label:<40} {:>6} {:>7} {:>8} {:>7} {:>6} {:>5} {:>5} {:>6} {:>6} {micros:>8}",
                code.len(),
                blocks.len(),
                stats.blocks_reached,
                stats.nodes,
                stats.max_contexts,
                stats.unresolved,
                stats.recursion,
                stats.collapsed_depth,
                stats.collapsed_width,
            );
        }
    }
    println!("most contexts on any block: {worst}");
}

/// The first node of each block with an edge to `leaf`, for up to six blocks: its context and
/// its block's instructions.
fn show_leaf(label: &str, program: &Program, blocks: &Blocks, graph: &Graph, leaf: Leaf) {
    let mut shown = std::collections::BTreeSet::new();
    for n in 0..u32::try_from(graph.len()).unwrap() {
        if shown.len() >= 6 {
            break;
        }
        if !graph.successors(n).contains(&Succ::Leaf(leaf)) {
            continue;
        }
        let block = graph.block(n).unwrap();
        if !shown.insert(block) {
            continue;
        }
        let instrs = &program.instrs()[blocks.instrs(block)];
        let ops: Vec<String> = instrs
            .iter()
            .map(|instr| format!("{}:{:?}", instr.pc.get(), instr.op))
            .collect();
        let context: Vec<usize> = graph
            .context(n)
            .map(|b| program.instrs()[blocks.instrs(b).start].pc.get())
            .collect();
        println!(
            "  {label} block {block} context {context:?}: {}",
            ops.join(" ")
        );
        if std::env::var("SHOW_CHAIN").is_ok() {
            show_chain(program, blocks, graph, n);
        }
    }
}

/// Each node at the blocks holding the comma-separated pcs in `pcs`: its context and where
/// each of its edges goes, as start pcs.
fn show_pcs(label: &str, program: &Program, blocks: &Blocks, graph: &Graph, pcs: &str) {
    let pc = |b: u32| program.instrs()[blocks.instrs(b).start].pc.get();
    let last = |b: u32| program.instrs()[blocks.instrs(b).end - 1].pc.get();
    let wanted: Vec<usize> = pcs
        .split(',')
        .filter_map(|p| p.trim().parse().ok())
        .collect();
    for n in 0..u32::try_from(graph.len()).unwrap() {
        let b = graph.block(n).unwrap();
        if !wanted.iter().any(|&w| pc(b) <= w && w <= last(b)) {
            continue;
        }
        let context: Vec<usize> = graph.context(n).map(pc).collect();
        let succs: Vec<String> = graph
            .successors(n)
            .iter()
            .map(|s| match *s {
                Succ::Node(m) => format!(
                    "{}{:?}",
                    pc(graph.block(m).unwrap()),
                    graph.context(m).map(pc).collect::<Vec<_>>()
                ),
                Succ::Leaf(leaf) => format!("{leaf:?}"),
            })
            .collect();
        println!(
            "  {label} node {n} block@{} ctx {context:?} -> {}",
            pc(b),
            succs.join(" | ")
        );
    }
}

/// The block with the most contexts: how many distinct innermost return addresses (call
/// sites) and outer contexts (the callers' contexts) its contexts have.
fn show_widest(label: &str, program: &Program, blocks: &Blocks, graph: &Graph) {
    let pc = |b: u32| program.instrs()[blocks.instrs(b).start].pc.get();
    let widest = (0..u32::try_from(blocks.len()).unwrap())
        .max_by_key(|&b| graph.contexts_of(b))
        .unwrap();
    let mut inner = std::collections::BTreeMap::<usize, usize>::new();
    let mut outer = std::collections::BTreeSet::new();
    let mut depths = std::collections::BTreeMap::<usize, usize>::new();
    for n in 0..u32::try_from(graph.len()).unwrap() {
        if graph.block(n) != Some(widest) {
            continue;
        }
        let context: Vec<usize> = graph.context(n).map(pc).collect();
        *depths.entry(context.len()).or_default() += 1;
        if let Some((&last, rest)) = context.split_last() {
            *inner.entry(last).or_default() += 1;
            outer.insert(rest.to_vec());
        }
    }
    println!(
        "  {label} widest block {widest} (pc {}): {} contexts, {} call sites, {} outer contexts, by depth {depths:?}",
        pc(widest),
        graph.contexts_of(widest),
        inner.len(),
        outer.len()
    );
    let mut sites: Vec<_> = inner.into_iter().collect();
    sites.sort_by_key(|&(_, count)| std::cmp::Reverse(count));
    println!(
        "    busiest call sites (return pc, contexts): {:?}",
        &sites[..sites.len().min(8)]
    );
}

/// The breadth-first chain of nodes from the entry to `target`, its last few blocks.
fn show_chain(program: &Program, blocks: &Blocks, graph: &Graph, target: u32) {
    let mut parent = vec![u32::MAX; graph.len()];
    let mut queue = std::collections::VecDeque::from([0u32]);
    parent[0] = 0;
    while let Some(n) = queue.pop_front() {
        for succ in graph.successors(n) {
            if let Succ::Node(m) = *succ
                && parent[m as usize] == u32::MAX
            {
                parent[m as usize] = n;
                queue.push_back(m);
            }
        }
    }
    let mut chain = vec![target];
    while let Some(&n) = chain.last()
        && n != 0
        && chain.len() < 8
    {
        chain.push(parent[n as usize]);
    }
    for &n in chain.iter().rev() {
        let block = graph.block(n).unwrap();
        let ops: Vec<String> = program.instrs()[blocks.instrs(block)]
            .iter()
            .map(|instr| format!("{}:{:?}", instr.pc.get(), instr.op))
            .collect();
        let context: Vec<usize> = graph
            .context(n)
            .map(|b| program.instrs()[blocks.instrs(b).start].pc.get())
            .collect();
        println!(
            "      node {n} block {block} {context:?}: {}",
            ops.join(" ")
        );
    }
}

/// Every contract with deployed code in a forge `out/` directory (`ARTIFACTS`) whose
/// source is under `src/`. Library placeholders become zero addresses, which
/// changes no jump.
#[test]
#[ignore = "needs a forge out/ directory in ARTIFACTS"]
fn contexts_per_block_on_forge_artifacts() {
    let out = PathBuf::from(std::env::var("ARTIFACTS").expect("ARTIFACTS"));
    let mut files = Vec::new();
    let mut dirs = vec![out];
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            if path.is_dir() {
                if !(name == "build-info" || name.ends_with(".t.sol") || name.ends_with(".s.sol")) {
                    dirs.push(path);
                }
            } else if path.extension().is_some_and(|ext| ext == "json") {
                files.push(path);
            }
        }
    }
    files.sort();
    let mut seen = std::collections::BTreeSet::new();
    let mut rows = Vec::new();
    let mut abi_mismatches = 0;
    for file in files {
        let json: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&file).unwrap()).unwrap();
        // Only the project's own contracts: tests, harnesses and mocks live elsewhere.
        let in_src = json["metadata"]["settings"]["compilationTarget"]
            .as_object()
            .is_some_and(|targets| targets.keys().all(|path| path.starts_with("src/")));
        let Some(hex) = json["deployedBytecode"]["object"].as_str() else {
            continue;
        };
        if !in_src {
            continue;
        }
        let mut hex = hex.trim_start_matches("0x").to_owned();
        while let Some(at) = hex.find("__$") {
            hex.replace_range(at..at + 40, &"0".repeat(40));
        }
        let code = alloy_primitives::hex::decode(&hex).unwrap();
        let name = file.file_stem().unwrap().to_string_lossy().into_owned();
        if std::env::var("ONLY").is_ok_and(|only| only != name) {
            continue;
        }
        if code.is_empty() || !seen.insert(code.clone()) {
            continue;
        }
        let program = Program::decode(&code);
        let blocks = Blocks::new(&program);
        let selectors: Vec<u64> = json["methodIdentifiers"].as_object().map_or_default(|ids| {
            ids.values()
                .filter_map(|id| u64::from_str_radix(id.as_str()?, 16).ok())
                .collect()
        });
        let (entries, not_in_abi, not_found) = entries(&program, &blocks, &selectors);
        if !not_in_abi.is_empty() || !not_found.is_empty() {
            abi_mismatches += 1;
            println!(
                "{name}: selectors not in the ABI {not_in_abi:x?}, ABI selectors not found {not_found:x?}"
            );
        }
        let start = Instant::now();
        let stats = if std::env::var("PER_ENTRY").is_ok() {
            // Over the entries: the most contexts, nodes and blocks reached of any one, and the
            // sums of the rest.
            let mut worst = ouroboros_evm::GraphStats::default();
            let mut graphs = vec![Graph::new(&program, &blocks, 0, &[])];
            for &entry in &entries {
                let graph = Graph::new(&program, &blocks, entry, &[]);
                let stats = graph.stats();
                if let Ok(pcs) = std::env::var("SHOW_PC") {
                    show_pcs(&format!("{name}@{entry}"), &program, &blocks, &graph, &pcs);
                }
                if std::env::var("SHOW_WIDEST").is_ok() && stats.max_contexts >= 200 {
                    show_widest(&format!("{name}@{entry}"), &program, &blocks, &graph);
                }
                if std::env::var("SHOW_UNRESOLVED").is_ok() && stats.unresolved > 0 {
                    show_leaf(
                        &format!("{name}@{entry}"),
                        &program,
                        &blocks,
                        &graph,
                        Leaf::Unresolved,
                    );
                }
                if std::env::var("SHOW_COLLAPSED").is_ok()
                    && stats.collapsed_depth + stats.collapsed_width > 0
                {
                    show_leaf(
                        &format!("{name}@{entry}"),
                        &program,
                        &blocks,
                        &graph,
                        Leaf::Collapsed,
                    );
                }
                worst.max_contexts = worst.max_contexts.max(stats.max_contexts);
                worst.nodes = worst.nodes.max(stats.nodes);
                worst.blocks_reached = worst.blocks_reached.max(stats.blocks_reached);
                worst.unresolved += stats.unresolved;
                worst.recursion += stats.recursion;
                worst.collapsed_depth += stats.collapsed_depth;
                worst.collapsed_width += stats.collapsed_width;
                graphs.push(graph);
            }
            if let Ok(dir) = std::env::var("DUMP") {
                let project = std::env::var("PROJECT").unwrap_or_default();
                let graphs: Vec<&Graph> = graphs.iter().collect();
                dump(
                    &dir,
                    &format!("{project}__{name}"),
                    &code,
                    &program,
                    &blocks,
                    &graphs,
                );
            }
            worst.edges = entries.len();
            worst
        } else {
            let graph = Graph::new(&program, &blocks, 0, &[]);
            if std::env::var("SHOW_COLLAPSED").is_ok() {
                show_leaf(&name, &program, &blocks, &graph, Leaf::Collapsed);
            }
            graph.stats()
        };
        let micros = start.elapsed().as_micros();
        rows.push((stats, code.len(), blocks.len(), micros, name));
    }
    rows.sort_by_key(|row| std::cmp::Reverse(row.0.max_contexts));
    println!(
        "{:<40} {:>6} {:>7} {:>8} {:>7} {:>6} {:>5} {:>5} {:>6} {:>6} {:>8}",
        "contract",
        "bytes",
        "blocks",
        "reached",
        "nodes",
        "maxctx",
        "unres",
        "recur",
        "c.dep",
        "c.wid",
        "build_us"
    );
    let shown = if std::env::var("ALL").is_ok() {
        rows.len()
    } else {
        15
    };
    for (stats, bytes, blocks, micros, name) in rows.iter().take(shown) {
        println!(
            "{name:<40} {bytes:>6} {blocks:>7} {:>8} {:>7} {:>6} {:>5} {:>5} {:>6} {:>6} {micros:>8}",
            stats.blocks_reached,
            stats.nodes,
            stats.max_contexts,
            stats.unresolved,
            stats.recursion,
            stats.collapsed_depth,
            stats.collapsed_width,
        );
    }
    let collapsed = rows
        .iter()
        .filter(|row| row.0.collapsed_depth + row.0.collapsed_width > 0)
        .count();
    let unresolved = rows.iter().filter(|row| row.0.unresolved > 0).count();
    let over_128 = rows.iter().filter(|row| row.0.max_contexts > 128).count();
    println!(
        "{} contracts; {over_128} with a block over 128 contexts; {collapsed} with a collapse; \
         {unresolved} with an unresolved jump; {abi_mismatches} whose dispatcher's selectors differ \
         from the ABI's",
        rows.len()
    );
}

/// Writes `<label>.hex` and `<label>.ours.json` to `dir` for the comparison with other CFG
/// tools: every block the graphs reach as (start pc, last pc),
/// and every edge between reached blocks as (source start pc, target start pc), over the
/// union of `graphs`.
fn dump(
    dir: &str,
    label: &str,
    code: &[u8],
    program: &Program,
    blocks: &Blocks,
    graphs: &[&Graph],
) {
    let instrs = program.instrs();
    let start = |b: u32| instrs[blocks.instrs(b).start].pc.get();
    let last = |b: u32| instrs[blocks.instrs(b).end - 1].pc.get();
    let mut reached = std::collections::BTreeSet::new();
    let mut edges = std::collections::BTreeSet::new();
    let mut leaves = std::collections::BTreeMap::<String, usize>::new();
    let mut block_leaves = std::collections::BTreeSet::new();
    for graph in graphs {
        for n in 0..u32::try_from(graph.len()).unwrap() {
            let from = graph.block(n).unwrap();
            reached.insert(from);
            for succ in graph.successors(n) {
                match *succ {
                    Succ::Node(m) => {
                        edges.insert((start(from), start(graph.block(m).unwrap())));
                    }
                    Succ::Leaf(leaf) => {
                        *leaves.entry(format!("{leaf:?}")).or_default() += 1;
                        block_leaves.insert((start(from), format!("{leaf:?}")));
                    }
                }
            }
        }
    }
    let blocks_json: Vec<String> = reached
        .iter()
        .map(|&b| format!("[{},{}]", start(b), last(b)))
        .collect();
    let edges_json: Vec<String> = edges.iter().map(|(a, b)| format!("[{a},{b}]")).collect();
    let leaves_json: Vec<String> = leaves.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    let block_leaves_json: Vec<String> = block_leaves
        .iter()
        .map(|(pc, leaf)| format!("[{pc},\"{leaf}\"]"))
        .collect();
    let dir = std::path::Path::new(dir);
    std::fs::create_dir_all(dir).unwrap();
    std::fs::write(
        dir.join(format!("{label}.hex")),
        alloy_primitives::hex::encode(code),
    )
    .unwrap();
    std::fs::write(
        dir.join(format!("{label}.ours.json")),
        format!(
            "{{\"name\":\"{label}\",\"blocks\":[{}],\"edges\":[{}],\"leaves\":{{{}}},\"block_leaves\":[{}]}}\n",
            blocks_json.join(","),
            edges_json.join(","),
            leaves_json.join(","),
            block_leaves_json.join(",")
        ),
    )
    .unwrap();
}

/// The entry blocks of the functions the dispatcher finds, in selector order, and its
/// selectors that `abi` lacks and the other way round.
fn entries(program: &Program, blocks: &Blocks, abi: &[u64]) -> (Vec<u32>, Vec<u64>, Vec<u64>) {
    let mut functions: Vec<(u64, u32)> = ouroboros_evm::dispatch(program, blocks)
        .entries
        .iter()
        .filter_map(|entry| match entry.kind {
            ouroboros_evm::EntryKind::Function(selector) => {
                Some((u64::from(selector), entry.block))
            }
            ouroboros_evm::EntryKind::Receive | ouroboros_evm::EntryKind::Fallback => None,
        })
        .collect();
    functions.sort_unstable();
    let found: Vec<u64> = functions.iter().map(|&(selector, _)| selector).collect();
    let not_in_abi = found
        .iter()
        .copied()
        .filter(|selector| !abi.contains(selector))
        .collect();
    let not_found = abi
        .iter()
        .copied()
        .filter(|selector| !found.contains(selector))
        .collect();
    (
        functions.into_iter().map(|(_, block)| block).collect(),
        not_in_abi,
        not_found,
    )
}

/// Ball–Larus path counts per function entry, on every runtime code (`*.hex`, not
/// `-init_`) in the directories of `PATH_CORPUS` (separated by `:`). Writes one row per
/// entry to `PATH_OUT`: file, selector, entry block, nodes, paths, starts, back edges,
/// cuts, the microseconds to build the graph and number it, then branches, relevant
/// branches, target nodes, and the paths and cuts after pruning irrelevant branches with
/// the microseconds that took.
#[test]
#[ignore = "needs code in PATH_CORPUS and PATH_OUT; see the doc comment"]
fn path_counts_per_entry() {
    let dirs = std::env::var("PATH_CORPUS").expect("PATH_CORPUS");
    let out = std::env::var("PATH_OUT").expect("PATH_OUT");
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
    let mut rows = String::from(
        "file\tselector\tblock\tnodes\tpaths\tstarts\tback_edges\tcuts\tmicros\t\
         branches\trelevant\ttargets\tpruned_paths\tpruned_cuts\tprune_micros\n",
    );
    let mut entries_seen = 0;
    for file in &files {
        let text = std::fs::read_to_string(file).unwrap();
        let program = Program::decode(&alloy_primitives::hex::decode(text.trim()).unwrap());
        let blocks = Blocks::new(&program);
        let name = file.file_stem().unwrap().to_string_lossy();
        for entry in ouroboros_evm::dispatch(&program, &blocks).entries {
            let selector = match entry.kind {
                ouroboros_evm::EntryKind::Function(selector) => format!("{selector:08x}"),
                ouroboros_evm::EntryKind::Receive => "receive".to_owned(),
                ouroboros_evm::EntryKind::Fallback => "fallback".to_owned(),
            };
            let start = Instant::now();
            let graph = Graph::new(&program, &blocks, entry.block, &[]);
            let numbering = ouroboros_evm::Numbering::new(&graph);
            let micros = start.elapsed().as_micros();
            let start = Instant::now();
            let dependence = ouroboros_evm::Dependence::new(numbering.edges());
            let relevance =
                ouroboros_evm::Relevance::new(&program, &blocks, &graph, &numbering, &dependence);
            let pruned = relevance.prune(&numbering);
            let prune_micros = start.elapsed().as_micros();
            let nodes = 0..u32::try_from(graph.len()).unwrap();
            let count = |f: &dyn Fn(u32) -> bool| nodes.clone().filter(|&n| f(n)).count();
            writeln!(
                rows,
                "{name}\t{selector}\t{}\t{}\t{}\t{}\t{}\t{}\t{micros}\t{}\t{}\t{}\t{}\t{}\t{prune_micros}",
                entry.block,
                graph.len(),
                numbering.total(),
                numbering.starts().count(),
                numbering.back_edges(),
                numbering.cuts(),
                count(&|n| relevance.is_branch(n)),
                count(&|n| relevance.is_relevant(n)),
                count(&|n| relevance.is_target(n)),
                pruned.total(),
                pruned.cuts(),
            )
            .unwrap();
            entries_seen += 1;
        }
    }
    std::fs::write(&out, rows).unwrap();
    println!(
        "{} codes, {entries_seen} entries, rows in {out}",
        files.len()
    );
}

/// xorshift64*: the prototype's randomness but for typed arguments, seeded, so a run repeats.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n.max(1)).unwrap()).unwrap()
    }

    /// A calldata word: a small number, one of `addresses`, or any word, a third each.
    fn word(&mut self, addresses: &[Address]) -> U256 {
        match self.next() % 3 {
            0 => U256::from(self.next() % 1000),
            1 => U256::from_be_slice(addresses[self.below(addresses.len())].as_slice()),
            _ => U256::from_limbs([self.next(), self.next(), self.next(), self.next()]),
        }
    }
}

/// A state the loop may start a call from, and how it was reached.
struct Snapshot {
    world: ouroboros_concrete::World,
    /// Seconds past the deployment's block time.
    time: u64,
    /// The snapshot this one was made from and the call that made it: (sender, calldata,
    /// seconds advanced).
    parent: Option<(usize, Address, Vec<u8>, u64)>,
}

/// What a path-coverage key is: (code hash, function, pruned path id).
type PathKey = (B256, u32, u64);

/// The prototype snapshot fuzzing loop (`overnight-2026-11-08.md`, task 10), on the
/// concrete interpreter only, against Echidna on the same harnesses. For each replay file
/// in `FUZZ_REPLAYS`: deploy as the replay does (in revm), copy the state into a `World`,
/// then for `LOOP_SECONDS` (default 60): pick a pool state, run one call to a harness
/// function (a selector Echidna called), walk it, and keep the new state if the call
/// succeeded and reached a new pruned path id or a new changing-write site. Prints
/// executions per second and path coverage over time; Echidna's coverage is its corpus
/// walked by the replay.
///
/// Arguments are typed (`INPUTS=typed`, the default): drawn from the harness's ABI,
/// `<project>.abi.json` next to the replay, by `ouroboros_concrete::input`. With
/// `INPUTS=raw` each is a raw word instead (a small number, an address or any word, as
/// many as Echidna sent), which solc's decoder rejects when it doesn't fit the type. Calls
/// that revert with no data and no inner call, as the decoder does, are counted apart.
#[test]
#[ignore = "needs replay files in FUZZ_REPLAYS; see the doc comment"]
fn snapshot_loop_against_echidna() {
    let dir = PathBuf::from(std::env::var("FUZZ_REPLAYS").expect("FUZZ_REPLAYS"));
    let seconds: u64 = std::env::var("LOOP_SECONDS").map_or(60, |s| s.parse().unwrap());
    let typed = match std::env::var("INPUTS").as_deref() {
        Ok("raw") => false,
        Ok("typed") | Err(_) => true,
        Ok(other) => panic!("INPUTS is typed or raw, not {other}"),
    };
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "replay"))
        .collect();
    files.sort();
    for file in files {
        let project = file.file_stem().unwrap().to_string_lossy().into_owned();
        if std::env::var("ONLY").is_ok_and(|only| only != project) {
            continue;
        }
        let text = std::fs::read_to_string(&file).unwrap();
        let mut lines = text.lines().peekable();
        let (deployed, _) = deploy(&project, &mut lines);
        let sequences: Vec<&str> = lines.collect();
        // What Echidna called: senders, targets, and each selector's calldata length.
        let mut senders = std::collections::BTreeSet::new();
        let mut targets = std::collections::BTreeSet::new();
        let mut lengths: std::collections::BTreeMap<
            [u8; 4],
            std::collections::BTreeMap<usize, usize>,
        > = std::collections::BTreeMap::new();
        let mut gas = 0u64;
        for line in &sequences {
            let f: Vec<&str> = line.split(' ').collect();
            if f[0] != "tx" || f[6] == "0" || f[7] == "-" {
                continue;
            }
            senders.insert(f[1].parse::<Address>().unwrap());
            targets.insert(f[2].parse::<Address>().unwrap());
            let data = alloy_primitives::hex::decode(f[7]).unwrap();
            if let Ok(selector) = <[u8; 4]>::try_from(&data[..4]) {
                *lengths
                    .entry(selector)
                    .or_default()
                    .entry(data.len())
                    .or_default() += 1;
            }
            gas = gas.max(f[6].parse().unwrap());
        }
        let senders: Vec<Address> = senders.into_iter().collect();
        let [target] = targets.iter().copied().collect::<Vec<_>>()[..] else {
            panic!("{project}: more than one target: {targets:?}");
        };
        let functions: Vec<([u8; 4], usize)> = lengths
            .iter()
            .map(|(selector, counts)| {
                let (&len, _) = counts.iter().max_by_key(|&(_, n)| *n).unwrap();
                (*selector, len)
            })
            .collect();
        // Each called function's argument types, from the harness's ABI.
        let types: std::collections::BTreeMap<[u8; 4], Vec<ouroboros_evm::abi::Type>> = if typed {
            let path = dir.join(format!("{project}.abi.json"));
            let abi: alloy_json_abi::JsonAbi =
                serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
            let all: std::collections::BTreeMap<[u8; 4], Vec<ouroboros_evm::abi::Type>> = abi
                .functions()
                .map(|function| {
                    let inputs = function
                        .inputs
                        .iter()
                        .map(|param| ouroboros_evm::abi::Type::of(param).unwrap())
                        .collect();
                    (function.selector().0, inputs)
                })
                .collect();
            let missing: Vec<_> = functions
                .iter()
                .filter(|(selector, _)| !all.contains_key(selector))
                .collect();
            assert!(
                missing.is_empty(),
                "{project}: called but not in the ABI: {missing:x?}"
            );
            all
        } else {
            std::collections::BTreeMap::new()
        };
        // Echidna's coverage: its corpus walked.
        let start = Instant::now();
        let (_, walks, (_, echidna_txs, _)) =
            run_sequences(&project, sequences.iter().copied(), &deployed, |_, _, _| {});
        let echidna: std::collections::BTreeSet<PathKey> = walks
            .covered
            .iter()
            .flat_map(|(&(hash, f), ids)| ids.iter().map(move |&id| (hash, f, id)))
            .collect();
        println!(
            "{project}: Echidna's corpus, {echidna_txs} transactions, walked in {:.1} s: {} path ids",
            start.elapsed().as_secs_f64(),
            echidna.len()
        );
        let world = world_of(&deployed);
        let slots: usize = world.accounts.values().map(|a| a.storage.len()).sum();
        // Addresses as the engine's pool has them: the senders, address 0, every account
        // with code but the cheats, and one fresh address.
        let fresh = Address::repeat_byte(0xfe);
        assert!(!world.accounts.contains_key(&fresh));
        let mut members: std::collections::BTreeSet<Address> = senders.iter().copied().collect();
        members.insert(Address::ZERO);
        members.extend(
            world
                .accounts
                .iter()
                .filter(|(address, account)| {
                    **address != CHEATS && !account.code.bytes().is_empty()
                })
                .map(|(address, _)| *address),
        );
        members.insert(fresh);
        let domain = Domain::new(members.into_iter().collect());
        let mut typed_rng = input::Rng::new(0x9e37_79b9_7f4a_7c15);
        let mut empty_reverts = 0u64;
        let base_time = 1_524_785_992u64;
        let mut interp = replay_interp(world.clone());
        let mut pool = vec![Snapshot {
            world,
            time: 0,
            parent: None,
        }];
        let mut analyses: std::collections::BTreeMap<B256, Analysis> =
            std::collections::BTreeMap::new();
        let mut covered: rustc_hash::FxHashSet<PathKey> = rustc_hash::FxHashSet::default();
        let mut sites: rustc_hash::FxHashSet<(B256, u32, u32, u32)> =
            rustc_hash::FxHashSet::default();
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let mut stopped: std::collections::BTreeMap<(String, Address, u32), u64> =
            std::collections::BTreeMap::new();
        let mut lost_kinds: std::collections::BTreeMap<(String, B256), u64> =
            std::collections::BTreeMap::new();
        let (mut execs, mut succeeded, mut unsupported, mut lost) = (0u64, 0u64, 0u64, 0u64);
        let (mut walk_time, mut clone_time) =
            (std::time::Duration::ZERO, std::time::Duration::ZERO);
        let mut checkpoints = [1u64, 5, 10, 30, 60, 120, 300, 600, 1200]
            .into_iter()
            .filter(|&c| c < seconds)
            .chain([seconds])
            .peekable();
        let start = Instant::now();
        println!(
            "{project}: {} accounts, {slots} slots, {} functions, {} senders",
            interp.world.accounts.len(),
            functions.len(),
            senders.len()
        );
        while let Some(&checkpoint) = checkpoints.peek() {
            if start.elapsed().as_secs() >= checkpoint {
                checkpoints.next();
                let rate = f64::from(u32::try_from(execs).unwrap_or(u32::MAX))
                    / start.elapsed().as_secs_f64();
                let both = echidna.iter().filter(|key| covered.contains(*key)).count();
                println!(
                    "{project} t={checkpoint}s: {execs} execs ({rate:.0}/s), {succeeded} succeeded, \
                     {unsupported} unsupported, {empty_reverts} reverted empty with no inner call, \
                     {lost} frames lost; pool {}, path ids {} \
                     ({both} also Echidna's, Echidna {}), changing-write sites {}; walk {:.0}%, \
                     state copy {:.0}% of the time",
                    pool.len(),
                    covered.len(),
                    echidna.len(),
                    sites.len(),
                    100.0 * walk_time.as_secs_f64() / start.elapsed().as_secs_f64(),
                    100.0 * clone_time.as_secs_f64() / start.elapsed().as_secs_f64(),
                );
                continue;
            }
            let from = rng.below(pool.len());
            let advance = if rng.next().is_multiple_of(2) {
                rng.next() % 604_800
            } else {
                0
            };
            let (selector, len) = functions[rng.below(functions.len())];
            let input = if typed {
                input::calldata(
                    selector,
                    &input::draw_call(&types[&selector], &[], &domain, &mut typed_rng),
                )
            } else {
                let mut input = selector.to_vec();
                while input.len() + 32 <= len {
                    input.extend(rng.word(&senders).to_be_bytes::<32>());
                }
                input
            };
            let sender = senders[rng.below(senders.len())];
            let cloned = Instant::now();
            interp.world = pool[from].world.clone();
            clone_time += cloned.elapsed();
            let time = pool[from].time + advance;
            interp.block.timestamp = U256::from(base_time + time);
            interp.rec.clear();
            let outcome = interp.transact(&Tx {
                caller: sender,
                origin: sender,
                to: ouroboros_concrete::To::Call(target),
                value: U256::ZERO,
                input: input.clone(),
                gas_price: U256::ZERO,
                gas_limit: gas,
                lists: TxLists::default(),
            });
            execs += 1;
            let decoder_like =
                matches!(&outcome, Outcome::Halted(Halt::Revert(data)) if data.is_empty());
            let success = match outcome {
                Outcome::Halted(Halt::Stop | Halt::Return(_)) => true,
                Outcome::Unsupported { what, address, pc } => {
                    unsupported += 1;
                    *stopped
                        .entry((format!("{what:?}"), address, pc))
                        .or_insert(0u64) += 1;
                    false
                }
                Outcome::Halted(_)
                | Outcome::JumpLimit
                | Outcome::Rejected(_)
                | Outcome::AssertionFailed
                | Outcome::AssumedAway
                | Outcome::Diverged(_)
                | Outcome::Fork(_) => false,
            };
            let walked = Instant::now();
            let (codes, frames) = walk_interp(&interp, &mut analyses, None);
            if decoder_like && frames.len() == 1 {
                empty_reverts += 1;
            }
            let mut new = false;
            for (frame, hash) in frames.iter().zip(&codes) {
                if let track::WalkEnd::Lost(why) = frame.end {
                    lost += 1;
                    let kind = format!("{why:?}");
                    *lost_kinds.entry((kind, *hash)).or_insert(0u64) += 1;
                }
                let Some(f) = frame.function else { continue };
                for piece in &frame.pruned {
                    new |= covered.insert((*hash, f, piece.id));
                }
                for &(node, pc) in &frame.changing_writes {
                    new |= sites.insert((*hash, f, node, pc));
                }
            }
            walk_time += walked.elapsed();
            if success {
                succeeded += 1;
                if new {
                    pool.push(Snapshot {
                        world: interp.world.clone(),
                        time,
                        parent: Some((from, sender, input, advance)),
                    });
                }
            }
        }
        let mut stopped: Vec<_> = stopped.into_iter().collect();
        stopped.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
        println!(
            "{project}: unsupported (what, code, pc): {:?}",
            &stopped[..stopped.len().min(5)]
        );
        let mut lost_kinds: Vec<_> = lost_kinds.into_iter().collect();
        lost_kinds.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
        println!(
            "{project}: lost walks (why, code): {:?}",
            &lost_kinds[..lost_kinds.len().min(8)]
        );
        // The deepest kept state's lineage.
        let depth = |mut at: usize| {
            let mut n = 0;
            while let Some((parent, ..)) = pool[at].parent {
                n += 1;
                at = parent;
            }
            n
        };
        let deepest = (0..pool.len()).max_by_key(|&at| depth(at)).unwrap_or(0);
        println!(
            "{project}: deepest kept state is {} calls from the deployment",
            depth(deepest)
        );
        let reached: std::collections::BTreeMap<(B256, u32), usize> =
            covered
                .iter()
                .fold(std::collections::BTreeMap::new(), |mut m, &(h, f, _)| {
                    *m.entry((h, f)).or_default() += 1;
                    m
                });
        let mut per_function: Vec<(usize, u64, B256, u32)> = reached
            .iter()
            .map(|(&(h, f), &n)| {
                let total = analyses
                    .get(&h)
                    .map_or(0, |a| a.functions()[f as usize].pruned.total());
                (n, total, h, f)
            })
            .collect();
        per_function.sort_unstable_by(|a, b| b.cmp(a));
        for (n, total, h, f) in per_function.iter().take(10) {
            let theirs = walks
                .covered
                .get(&(*h, *f))
                .map_or(0, std::collections::BTreeSet::len);
            println!(
                "{project}:   {} function {f}: {n} of {total} pruned paths reached (Echidna's corpus {theirs})",
                &h.to_string()[2..10]
            );
        }
    }
}
