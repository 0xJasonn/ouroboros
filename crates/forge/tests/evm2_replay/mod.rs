//! The counterexample replay on evm2, the interpreter forge runs: the cheats of
//! [`crate::replay_cheats`] over evm2's state, driven by an evm2 inspector. The runner
//! replays on the concrete interpreter; the fixture tests replay every counterexample here
//! too and fail where the two disagree.
//!
//! Where evm2 can't host what the cheats need, the replay says so: it ends with
//! [`Disagreement::Unsupported`] and a reason starting with [`UNSUPPORTED`], which the
//! fixture tests list as not compared rather than take as agreeing.
//!
//! Two things follow from evm2's API, with no effect on the outcome:
//! - A storage hook's callback runs inside the instruction's `step_end`, through
//!   [`Host::execute_message`], rather than as a frame the interpreter starts after it: the
//!   accessing frame's stack, gas and return data are left as they were.
//! - evm2 keeps the chain ID in its version, which each transaction copies into its
//!   environment; the replay keeps the chain `vm.chainId` set and copies it in at each
//!   transaction's first frame.

use std::cell::RefCell;
use std::rc::Rc;

use alloy_consensus::TxLegacy;
use alloy_consensus::transaction::Recovered;
use alloy_primitives::{Address, B256, Bytes, Log, TxKind, U256};
use evm2::bytecode::Bytecode;
use evm2::env::{BlockEnv, BlockEnvExt};
use evm2::ethereum::TxEnvelope;
use evm2::evm::{AccountInfo, DbResult, EmptyDB, State};
use evm2::interpreter::{
    GasTracker, Host, InstrStop, Interpreter, Message, MessageExt, MessageKind, MessageResult,
    MessageResultExt, derive_create_destination,
};
use evm2::{
    BaseEvmTypes, EvmFeatures, ExecutedTx, ExecutionConfig, Inspector, Precompiles, SpecId,
    TxResult, Version,
};

use ouroboros_evm::Hardfork;
use ouroboros_evm::forge_env::{
    CHEATCODES, CHEATCODES_CODE_HASH, CONSOLE, CREATE2_DEPLOYER, GAS_LIMIT, INITIAL_BALANCE,
    LIBRARY_DEPLOYER, MEMORY_LIMIT, SENDER, SVM, TEST_CONTRACT, library_deployment,
    system_accounts,
};
use ouroboros_forge::replay::{Call, Disagreement, Failure, Inputs, failed_slot};
use ouroboros_forge::runner::PANIC;

use crate::replay_cheats::{
    self, Answer, Backend, Block, Cheats, DEPLOYER, DEPLOYER_CODE, EXPECTED_REVERT_ADDRESS, Ended,
    Ending, Reply, SLOAD, SSTORE, World,
};

/// The backend's name, for the fixture tests' messages.
pub(crate) const NAME: &str = "evm2";

/// How the reason of a [`Disagreement::Unsupported`] this replay makes itself starts.
pub(crate) const UNSUPPORTED: &str = "evm2 can't host this: ";

type Evm<'a> = evm2::Evm<'a, BaseEvmTypes>;

/// The replay's database is in memory and can't fail.
fn db<T>(result: DbResult<T>) -> T {
    result.unwrap_or_else(|error| unreachable!("the replay's state is in memory: {error}"))
}

/// The cheats' types for evm2.
pub(crate) struct Evm2;

impl Backend for Evm2 {
    /// The state over no database, since the replay keeps every account in it, the block,
    /// and the chain ID.
    type Snapshot = (State<'static>, BlockEnv, U256);
    /// The caller's transient storage by account, and the slots warm at the call, which
    /// stay warm after it.
    type Isolated = (Vec<(Address, Vec<(U256, U256)>)>, Vec<(Address, U256)>);
}

/// The world a hook sees: evm2 with somewhere to note what it can't do.
struct Live<'h, 'e> {
    evm: &'h mut Evm<'e>,
    unsupported: &'h mut Option<Disagreement>,
}

/// The accounts and the slots of each that the transaction loaded.
fn loaded(state: &State<'_>) -> Vec<(Address, Vec<U256>)> {
    state
        .loaded_accounts()
        .map(|(address, slots)| (*address, slots.copied().collect()))
        .collect()
}

fn code_of(evm: &mut Evm<'_>, address: Address) -> Bytecode {
    db(db(evm.state_mut().account(&address)).load_code())
}

impl World for Live<'_, '_> {
    type Backend = Evm2;

    fn code(&mut self, address: Address) -> Bytes {
        code_of(self.evm, address).original_bytes()
    }

    fn code_hash(&mut self, address: Address) -> B256 {
        db(self.evm.state_mut().account(&address)).code_hash()
    }

    fn set_code(&mut self, address: Address, code: Bytes) -> Result<(), String> {
        let code = Bytecode::new_raw_checked(code).map_err(|error| error.to_string())?;
        db(self.evm.state_mut().account(&address)).set_code_slow(code);
        Ok(())
    }

    fn set_balance(&mut self, address: Address, balance: U256) {
        db(self.evm.state_mut().account(&address)).set_balance(balance);
    }

    fn nonce(&mut self, address: Address) -> u64 {
        db(self.evm.state_mut().account(&address)).nonce()
    }

    fn set_nonce(&mut self, address: Address, nonce: u64) {
        db(self.evm.state_mut().account(&address)).set_nonce(nonce);
    }

    fn sload(&mut self, address: Address, slot: U256) -> (U256, bool) {
        let state = self.evm.state_mut();
        let storage = db(state.storage(&address));
        let (handle, cold) = storage
            .into_slot_with_skip_and_warm(slot, false)
            .unwrap_or_else(|error| unreachable!("the replay's state is in memory: {error:?}"));
        (handle.current(), cold)
    }

    fn sstore(&mut self, address: Address, slot: U256, value: U256) {
        let state = self.evm.state_mut();
        let storage = db(state.storage(&address));
        let (mut handle, _) = storage
            .into_slot_with_skip_and_warm(slot, false)
            .unwrap_or_else(|error| unreachable!("the replay's state is in memory: {error:?}"));
        handle.set(value);
    }

    fn peek(&mut self, address: Address, slot: U256) -> U256 {
        db(self.evm.state_mut().storage_slot_untracked(&address, &slot))
    }

    fn sload_cold(&mut self, address: Address, slot: U256) -> (U256, bool) {
        let handle = db(self.evm.state_mut().storage_slot(&address, slot));
        (handle.current(), !handle.is_warm())
    }

    fn sstore_cold(&mut self, address: Address, slot: U256, value: U256) {
        db(self.evm.state_mut().storage_slot(&address, slot)).set(value);
    }

    fn set_original(&mut self, address: Address, slot: U256, value: U256) {
        // Into the accepted overlay, which a slot the transaction hasn't loaded reads from.
        // evm2 has no way to change a loaded slot outside the journal, nor one of an account
        // the transaction created, which reads zero.
        let state = self.evm.state_mut();
        let loaded = db(state.storage(&address)).is_loaded(&slot);
        if !loaded {
            state
                .overlay_db_mut()
                .insert_account_storage(&address, &slot, &value);
        }
        if loaded || db(state.storage_slot_untracked(&address, &slot)) != value {
            self.unsupported.get_or_insert_with(|| {
                Disagreement::Unsupported(format!(
                    "{UNSUPPORTED}symbolic storage for slot {slot} of {address}, which the \
                     transaction loaded or created"
                ))
            });
        }
    }

    fn loaded_slots(&mut self, address: Address) -> Vec<U256> {
        let state = self.evm.state_mut();
        db(state.account(&address));
        loaded(state)
            .into_iter()
            .find_map(|(account, slots)| (account == address).then_some(slots))
            .unwrap_or_default()
    }

    fn clone_account(&mut self, source: Address, target: Address) {
        let code = code_of(self.evm, source);
        let state = self.evm.state_mut();
        let (balance, nonce) = {
            let account = db(state.account(&source));
            (account.balance(), account.nonce())
        };
        let slots: Vec<(U256, U256)> = self
            .loaded_slots(source)
            .into_iter()
            .map(|slot| (slot, self.peek(source, slot)))
            .collect();
        let state = self.evm.state_mut();
        {
            let mut cloned = db(state.account(&target));
            if !code.is_empty() {
                cloned.set_code_slow(code);
            }
            cloned.set_balance(balance);
            cloned.set_nonce(nonce);
        }
        for (slot, value) in slots {
            db(state.storage_slot(&target, slot)).set(value);
        }
    }

    fn copy_storage(&mut self, from: Address, to: Address) {
        let copied: Vec<(U256, U256)> = self
            .loaded_slots(from)
            .into_iter()
            .map(|slot| (slot, self.peek(from, slot)))
            .collect();
        // forge replaces the loaded storage of `to`, so its slots `from` hasn't loaded read
        // from the database again.
        let dropped: Vec<U256> = self
            .loaded_slots(to)
            .into_iter()
            .filter(|slot| !copied.iter().any(|(copied, _)| copied == slot))
            .collect();
        let state = self.evm.state_mut();
        for slot in dropped {
            let committed = db(state.read_committed_storage(&to, &slot));
            db(state.storage_slot(&to, slot)).set(committed);
        }
        for (slot, value) in copied {
            db(state.storage_slot(&to, slot)).set(value);
        }
    }

    fn is_precompile(&mut self, address: Address) -> bool {
        self.evm.precompiles().contains(&address)
    }

    fn block(&mut self) -> Block {
        let chain_id = self.evm.tx_env().chain_id;
        let block = self.evm.block();
        Block {
            number: block.number,
            timestamp: block.timestamp,
            coinbase: block.beneficiary,
            basefee: u64::try_from(block.basefee).unwrap_or(u64::MAX),
            prevrandao: B256::from(block.prevrandao.to_be_bytes::<32>()),
            chain_id: u64::try_from(chain_id).unwrap_or(u64::MAX),
        }
    }

    fn set_block(&mut self, block: Block) {
        let current = *self.evm.block();
        self.evm.set_block(BlockEnvExt {
            number: block.number,
            timestamp: block.timestamp,
            beneficiary: block.coinbase,
            basefee: U256::from(block.basefee),
            prevrandao: U256::from_be_bytes(block.prevrandao.0),
            ..current
        });
        self.evm.tx_env_mut().chain_id = U256::from(block.chain_id);
    }

    fn block_hash(&mut self, number: u64) -> B256 {
        db(Host::block_hash(self.evm, &U256::from(number)))
    }

    fn insert_block_hash(&mut self, number: U256, hash: B256) {
        self.evm
            .state_mut()
            .overlay_db_mut()
            .insert_block_hash(&number, &hash);
    }

    fn snapshot(&mut self) -> <Evm2 as Backend>::Snapshot {
        (
            self.evm.state().clone_with(EmptyDB::default()),
            *self.evm.block(),
            self.evm.tx_env().chain_id,
        )
    }

    fn restore(&mut self, (state, block, chain_id): <Evm2 as Backend>::Snapshot) {
        let logs = std::mem::take(self.evm.state_mut().logs_mut());
        *self.evm.state_mut() = state.clone_with(EmptyDB::default());
        *self.evm.state_mut().logs_mut() = logs;
        self.evm.set_block(block);
        self.evm.tx_env_mut().chain_id = chain_id;
    }

    fn isolate(&mut self) -> <Evm2 as Backend>::Isolated {
        let state = self.evm.state_mut();
        let mut transient = Vec::new();
        let mut warm = Vec::new();
        for (address, slots) in loaded(state) {
            let taken = state.take_transient_storage(&address);
            if !taken.is_empty() {
                transient.push((address, taken));
            }
            for slot in slots {
                if db(state.storage(&address)).is_warm(&slot) {
                    state.set_storage_warm(&address, slot, false);
                    warm.push((address, slot));
                }
            }
        }
        (transient, warm)
    }

    fn rejoin(&mut self, (transient, warm): <Evm2 as Backend>::Isolated) {
        let state = self.evm.state_mut();
        for (address, _) in loaded(state) {
            state.take_transient_storage(&address);
        }
        for (address, slots) in transient {
            for (slot, value) in slots {
                state.tstore(&address, &slot, &value);
            }
        }
        for (address, slot) in warm {
            state.set_storage_warm(&address, slot, true);
        }
    }
}

impl Ending for MessageResult {
    fn succeeded(&self) -> bool {
        self.stop.is_success()
    }

    fn reverted(&self) -> bool {
        self.stop.is_revert()
    }

    fn output(&self) -> &[u8] {
        &self.output
    }

    fn end(&mut self, success: bool, output: Option<Bytes>) {
        self.stop = if success {
            InstrStop::Return
        } else {
            InstrStop::Revert
        };
        if let Some(output) = output {
            self.output = output;
        }
    }
}

/// What the inspector shares with the replay's driver.
struct Shared<'a> {
    cheats: Cheats<'a, Evm2>,
    /// What this replay couldn't do, beside the cheats' own.
    unsupported: Option<Disagreement>,
    /// The chain each transaction runs on: the last `vm.chainId`'s.
    chain_id: U256,
}

/// The inspector evm2 holds, which shares the cheats with the driver. Each hook lets go of
/// them before a message it starts runs, since that message's hooks take them too.
struct Replay<'a>(Rc<RefCell<Shared<'a>>>);

/// The result of a message the cheats answer.
fn answered(message: &Message, stop: InstrStop, output: Vec<u8>) -> MessageResult {
    MessageResultExt {
        stop,
        gas: GasTracker::new(message.gas_limit),
        output: Bytes::from(output),
        ..MessageResultExt::default()
    }
}

/// Rewrites a `deployCode` call into a `DELEGATECALL` of [`DEPLOYER`] with `calldata`.
fn deploy(message: &mut Message, calldata: Vec<u8>) {
    message.input = Bytes::from(calldata).into();
    message.code = Bytecode::new_raw(Bytes::from_static(DEPLOYER_CODE));
    message.code_address = DEPLOYER;
    message.call_target = DEPLOYER;
    message.destination = message.caller;
    message.kind = MessageKind::DelegateCall;
    message.value = U256::ZERO;
}

/// Rewrites an `executeFromHere` call into the call with `calldata` from the contract that
/// ran it to itself.
fn execute(evm: &mut Evm<'_>, message: &mut Message, calldata: Vec<u8>) {
    let handler = message.caller;
    message.code = code_of(evm, handler);
    message.input = Bytes::from(calldata).into();
    message.code_address = handler;
    message.call_target = handler;
    message.destination = handler;
    message.kind = MessageKind::Call;
    message.value = U256::ZERO;
}

/// Whether a failed create got as far as its address, so forge would see one: evm2 stops
/// these before it.
const fn reached_address(stop: InstrStop) -> bool {
    !matches!(
        stop,
        InstrStop::CallTooDeep | InstrStop::OutOfFunds | InstrStop::NonceOverflow
    )
}

impl Inspector<BaseEvmTypes> for Replay<'_> {
    fn call(
        &mut self,
        interp: &mut Interpreter<'_, '_, BaseEvmTypes>,
        message: &mut Message,
    ) -> Option<MessageResult> {
        let shared = &mut *self.0.borrow_mut();
        let Shared {
            cheats,
            unsupported,
            chain_id,
        } = shared;
        let input = message.input.to_bytes(interp.memory());
        let evm = interp.host();
        // evm2 ends every frame it starts, one an inspector answers too.
        cheats.records.enter();
        let depth = usize::from(message.depth);
        if depth == 0 {
            cheats.hooks.forget_hashes();
            evm.tx_env_mut().chain_id = *chain_id;
        }
        if message.code_address == CHEATCODES || message.code_address == SVM {
            let to_svm = message.code_address == SVM;
            let mut world = Live { evm, unsupported };
            let reply = match cheats.cheat(&mut world, message.caller, to_svm, &input, depth) {
                Ok(reply) => reply,
                Err(reason) => {
                    cheats.unsupported.get_or_insert(reason);
                    Reply::Revert(Vec::new())
                }
            };
            let (stop, output) = match reply {
                Reply::Deploy(calldata) => {
                    deploy(message, calldata);
                    return None;
                }
                Reply::Execute(calldata) => {
                    execute(world.evm, message, calldata);
                    return None;
                }
                Reply::Return(output) => (InstrStop::Return, output),
                Reply::Revert(output) => (InstrStop::Revert, output),
            };
            return Some(answered(message, stop, output));
        }
        if cheats
            .hooks
            .is_callback(depth, message.caller, message.destination, &input)
        {
            return None;
        }
        // forge 1.9 redirects in the transaction `isolate` runs a call as too.
        if let Some(target) = cheats.mocks.redirect(message.code_address, &input) {
            message.code = code_of(evm, target);
            message.code_address = target;
        }
        let delegated = message.kind == MessageKind::DelegateCall;
        // As forge's cheatcode inspector: the call counts toward the expected calls, the
        // prank applies, and then a mock may answer it.
        cheats.expectations.observe_call(
            message.code_address,
            &input,
            (!delegated).then_some(message.value),
            delegated,
        );
        // A `DELEGATECALL` comes from the running frame's caller, so the prank's setter is
        // its target. forge ends a `vm.prank` at it too, but pranks it only when asked to,
        // which forge 1.9 counts as used.
        let setter = if delegated {
            message.destination
        } else {
            message.caller
        };
        if let Some(prank) = cheats.prank_at(depth)
            && prank.depth == depth
            && prank.setter == setter
        {
            if !delegated || prank.delegate {
                message.caller = prank.sender;
                if delegated {
                    message.destination = prank.sender;
                }
                if let Some(origin) = prank.origin {
                    cheats.origins.push((depth, evm.tx_env().origin));
                    evm.tx_env_mut().origin = origin;
                }
            }
            if delegated && !prank.delegate {
                cheats.drop_prank(prank);
            } else {
                cheats.spend_prank(prank);
            }
        }
        // Before forge would run the call as a transaction of its own.
        let (from, to) = (message.caller, message.destination);
        let features = evm.version().features;
        let answer = cheats.mocks.answer(
            message.code_address,
            &input,
            (!delegated).then_some(message.value),
            |value, returns| {
                let state = evm.state_mut();
                let checkpoint = state.checkpoint();
                if !db(state.transfer(&from, &to, &value)) {
                    state.rollback(checkpoint, features);
                    return Some(InstrStop::OutOfFunds);
                }
                if !returns {
                    state.rollback(checkpoint, features);
                }
                None
            },
        );
        match answer {
            Some(Answer::Failed(stop)) => return Some(answered(message, stop, Vec::new())),
            Some(Answer::Ended { returns, data }) => {
                let stop = if returns {
                    InstrStop::Return
                } else {
                    InstrStop::Revert
                };
                return Some(answered(message, stop, data));
            }
            None => {}
        }
        // The calls and creates of the transaction's own frame run at depth 1.
        if cheats.isolate && depth == 1 {
            let mut world = Live { evm, unsupported };
            if message.code_address == DEPLOYER {
                // forge runs `deployCode`'s create in a transaction of its own.
                cheats.start_isolated(&mut world, depth);
            } else if message.kind == MessageKind::Call {
                // forge's transaction doesn't check the balance first, so it moves the nonce
                // of a sender that can't pay too, and the transfer fails.
                db(world.evm.state_mut().account(&message.caller)).bump_nonce();
                cheats.start_isolated(&mut world, depth);
            }
        }
        None
    }

    fn step(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        let shared = &mut *self.0.borrow_mut();
        let opcode = interp.opcode();
        // The storage of the account the frame runs for, which a `DELEGATECALL`'s callee
        // shares with its caller.
        let address = interp.message().destination;
        let stack = [interp.stack().peek(0), interp.stack().peek(1)];
        let mut world = Live {
            evm: interp.host(),
            unsupported: &mut shared.unsupported,
        };
        let cheats = &mut shared.cheats;
        if (opcode == SLOAD || opcode == SSTORE)
            && let Some(slot) = stack[0]
        {
            cheats.records.access(address, slot, opcode == SSTORE);
            cheats.initialize(&mut world, address, slot);
            if opcode == SLOAD {
                cheats.load_arbitrary(&mut world, address, slot, true);
            }
        }
        cheats.capture_hook(&mut world, opcode, address, stack);
    }

    fn step_end(&mut self, interp: &mut Interpreter<'_, '_, BaseEvmTypes>) {
        let halted = interp.result().is_err();
        let top = interp.stack().peek(0);
        let account = interp.message().destination;
        let depth = usize::from(interp.message().depth) + 1;
        let (callback, input) = {
            let shared = &mut *self.0.borrow_mut();
            let memory = interp.memory();
            shared.cheats.hooks.hashed(halted, top, |offset| {
                let end = offset.saturating_add(64).min(memory.len());
                let mut data = memory
                    .slice(offset.min(end), end - offset.min(end))
                    .to_vec();
                data.resize(64, 0);
                data
            });
            let mut world = Live {
                evm: interp.host(),
                unsupported: &mut shared.unsupported,
            };
            let Some((callback, input, _)) = shared
                .cheats
                .start_hook(&mut world, halted, account, top, depth)
            else {
                return;
            };
            (callback, input)
        };
        let code = code_of(interp.host(), callback.account);
        let mut message = MessageExt {
            kind: MessageKind::Call,
            depth: interp.message().depth + 1,
            gas_limit: interp.gas().remaining(),
            destination: callback.account,
            call_target: callback.account,
            caller: CHEATCODES,
            input: input.into(),
            code,
            code_address: callback.account,
            ..MessageExt::default()
        };
        // The callback's hooks take the cheats themselves.
        let executed = interp.host().execute_message(&mut message);
        let shared = &mut *self.0.borrow_mut();
        if let Err(error) = executed {
            shared.unsupported.get_or_insert_with(|| {
                Disagreement::Unsupported(format!(
                    "{UNSUPPORTED}a storage hook's callback fails to run: {error}"
                ))
            });
            interp.set_stop(InstrStop::Revert);
            return;
        }
        let Some(finished) = shared.cheats.finish_hook() else {
            return;
        };
        if finished.succeeded {
            return;
        }
        // The frame reverts with the callback's output, from memory past what it uses.
        let offset = interp.memory().len();
        let Ok(range) = u32::try_from(offset).and_then(|start| {
            u32::try_from(finished.output.len()).map(|len| start..start.saturating_add(len))
        }) else {
            interp.set_stop(InstrStop::Revert);
            return;
        };
        if interp
            .memory_mut()
            .resize(offset, finished.output.len())
            .is_ok()
        {
            interp.memory_mut().set(offset, &finished.output);
            interp.set_output(range);
        }
        interp.set_stop(InstrStop::Revert);
    }

    fn call_end(
        &mut self,
        interp: &mut Interpreter<'_, '_, BaseEvmTypes>,
        message: &Message,
        result: &mut MessageResult,
    ) {
        let shared = &mut *self.0.borrow_mut();
        let Shared {
            cheats,
            unsupported,
            ..
        } = shared;
        let input = message.input.to_bytes(interp.memory());
        let evm = interp.host();
        cheats.records.leave(result.is_success());
        let depth = usize::from(message.depth);
        cheats.rejoin(&mut Live { evm, unsupported }, depth);
        cheats.nested_panic(depth, result.stop.is_revert(), &result.output);
        if let Some(&(at, origin)) = cheats.origins.last()
            && at == depth
        {
            evm.tx_env_mut().origin = origin;
            cheats.origins.pop();
        }
        if cheats.hooks.callback_ended(
            depth,
            (message.caller, message.destination, &input),
            result.is_success(),
            &result.output,
        ) {
            return;
        }
        // The frame that called is the transaction's own at depth 0, whose failure ends it.
        cheats.enabled_frame_ended(depth, result.is_success());
        // evm2 has already undone a call that failed.
        if cheats.executing.last() == Some(&depth) {
            cheats.executing.pop();
            result.stop = InstrStop::Return;
            result.output = Bytes::new();
        }
        let callee = message.code_address;
        // forge's cheats take a call to `console.log` as one of theirs, which no expectation
        // judges.
        if callee == CONSOLE {
            return;
        }
        if callee != CHEATCODES
            && callee != SVM
            && callee != DEPLOYER
            && cheats
                .expectations
                .assumption_ended(depth, message.destination, result)
        {
            return;
        }
        if callee != CHEATCODES && callee != SVM {
            let ended = if callee == DEPLOYER {
                Ended::DeployCode
            } else {
                Ended::Call {
                    is_static: message.kind == MessageKind::StaticCall || message.caller_is_static,
                }
            };
            let failed_by = (!result.is_success()).then_some(message.destination);
            cheats.expectations.ended(depth, ended, failed_by, result);
        }
    }

    fn log(&mut self, log: &Log, _host: &mut Evm<'_>) {
        let cheats = &mut self.0.borrow_mut().cheats;
        cheats.expectations.log(log.address, &log.data);
        cheats.records.log(log);
    }

    fn create_end(
        &mut self,
        interp: &mut Interpreter<'_, '_, BaseEvmTypes>,
        message: &Message,
        result: &mut MessageResult,
    ) {
        let shared = &mut *self.0.borrow_mut();
        let Shared {
            cheats,
            unsupported,
            ..
        } = shared;
        let mut world = Live {
            evm: interp.host(),
            unsupported,
        };
        cheats.records.leave(result.is_success());
        let depth = usize::from(message.depth);
        if !result.is_success() && !result.stop.is_revert() {
            // A halt has no output in forge 1.10.1.
            result.output = Bytes::new();
        }
        cheats.rejoin(&mut world, depth);
        cheats.nested_panic(depth, result.stop.is_revert(), &result.output);
        if let Some(&(at, origin)) = cheats.origins.last()
            && at == depth
        {
            world.evm.tx_env_mut().origin = origin;
            cheats.origins.pop();
        }
        // forge's create outcome has the address once the create reaches it.
        let address = reached_address(result.stop).then_some(message.destination);
        // As forge, before the expectations judge the create: the code it deployed, as 1.10.1
        // counts only creates that deploy (#18155).
        if result.is_success()
            && let Some(address) = address
        {
            let code = world.code(address);
            let create2 = message.kind == MessageKind::Create2;
            cheats.expectations.created(message.caller, create2, &code);
        }
        let failed_by = result.stop.is_revert().then_some(address).flatten();
        if cheats
            .expectations
            .ended(depth, Ended::Create, failed_by, result)
        {
            result.created_address = Some(EXPECTED_REVERT_ADDRESS);
        }
    }

    fn create(
        &mut self,
        interp: &mut Interpreter<'_, '_, BaseEvmTypes>,
        message: &mut Message,
    ) -> Option<MessageResult> {
        let shared = &mut *self.0.borrow_mut();
        let Shared {
            cheats,
            unsupported,
            chain_id,
        } = shared;
        let init_code = message.input.to_bytes(interp.memory());
        let evm = interp.host();
        cheats.records.enter();
        let depth = usize::from(message.depth);
        if depth == 0 {
            cheats.hooks.forget_hashes();
            evm.tx_env_mut().chain_id = *chain_id;
        }
        let mut pranked = None;
        if let Some((at, setter, sender)) = cheats.deploy_prank
            && at == depth
            && setter == message.caller
        {
            pranked = Some(sender);
            cheats.deploy_prank = None;
        } else if let Some(prank) = cheats.prank_at(depth)
            && prank.depth == depth
            && prank.setter == message.caller
        {
            pranked = Some(prank.sender);
            // The constructor sees the prank's origin, as a call's callee does.
            if let Some(origin) = prank.origin {
                cheats.origins.push((depth, evm.tx_env().origin));
                evm.tx_env_mut().origin = origin;
            }
            cheats.spend_prank(prank);
        }
        if let Some(sender) = pranked {
            // evm2 derives a create's address as it builds the message, from the creator
            // the prank replaces.
            let nonce = db(evm.state_mut().account(&sender)).nonce();
            message.destination =
                derive_create_destination(message.kind, &sender, &message.salt, &init_code, nonce);
            message.call_target = message.destination;
            message.caller = sender;
        }
        if cheats.isolate && depth == 1 && message.kind == MessageKind::Create {
            cheats.start_isolated(&mut Live { evm, unsupported }, depth);
        }
        None
    }
}

/// A transaction from `caller`: forge gives each one the chain id in force, which the
/// first frame's hook sets, since evm2 takes it from its version.
fn tx(caller: Address, to: TxKind, value: U256, data: Vec<u8>) -> Recovered<TxEnvelope> {
    Recovered::new_unchecked(
        TxEnvelope::Legacy(TxLegacy {
            chain_id: None,
            nonce: 0,
            gas_price: 0,
            gas_limit: GAS_LIMIT,
            to,
            value,
            input: Bytes::from(data),
        }),
        caller,
    )
}

/// The replay: evm2, and what its inspector shares.
struct Run<'e, 'a> {
    evm: Evm<'e>,
    shared: Rc<RefCell<Shared<'a>>>,
}

impl Run<'_, '_> {
    /// The account as the last transaction left it.
    fn account(&mut self, address: Address) -> AccountInfo {
        db(self.evm.state_mut().account_info_untracked(&address)).unwrap_or_default()
    }

    /// Puts `info` in the state, outside any transaction.
    fn set_account(&mut self, address: Address, info: AccountInfo) {
        self.evm
            .state_mut()
            .overlay_db_mut()
            .insert_account_info(&address, info);
    }

    /// Runs `initcode` at `address` as the runner's `install` does, as hevm runs a create
    /// transaction Echidna makes there: the account gets it as its code, with nonce 1, a
    /// call from `deployer` with no calldata runs it, and what it returned is then its code.
    fn install(
        &mut self,
        deployer: Address,
        address: Address,
        initcode: &[u8],
    ) -> Result<(), Disagreement> {
        let what = format!("the `deployContracts` deployment at {address}");
        let code = Bytecode::new_raw(Bytes::from(initcode.to_vec()));
        self.set_account(
            address,
            AccountInfo::new(U256::ZERO, 1, code.hash_slow(), Some(code)),
        );
        let call = Call {
            sender: deployer,
            to: Some(address),
            ..Call::test(Vec::new())
        };
        let result = self.run_call(address, &call, &what)?;
        if !result.is_success() {
            return Err(Disagreement::Setup(format!(
                "{what} fails: {}",
                describe(&result)
            )));
        }
        let code = Bytecode::new_raw(result.output);
        let info = self.account(address);
        self.set_account(
            address,
            AccountInfo::new(info.balance, info.nonce, code.hash_slow(), Some(code)),
        );
        Ok(())
    }

    /// Runs `call`, whose `to` of `None` is the test contract at `test`, then puts its
    /// sender's nonce back.
    fn run_call(
        &mut self,
        test: Address,
        call: &Call,
        what: &str,
    ) -> Result<TxResult, Disagreement> {
        let nonce = self.account(call.sender).nonce;
        let (time, blocks) = call.delay;
        if !time.is_zero() || !blocks.is_zero() {
            // As forge's fuzzer waits (`apply_block_delay`): only the block moves, unlike
            // `vm.roll`, which fills the EIP-2935 history.
            let block = *self.evm.block();
            self.evm.set_block(BlockEnvExt {
                timestamp: block.timestamp + time,
                number: block.number + blocks,
                ..block
            });
        }
        let request = tx(
            call.sender,
            TxKind::Call(call.to.unwrap_or(test)),
            call.value,
            call.calldata.clone(),
        );
        let result = self.run(&request, what)?;
        let info = self.account(call.sender);
        self.set_account(call.sender, AccountInfo { nonce, ..info });
        Ok(result)
    }

    /// Runs `request`, which forge's cheats must all have run and no assumption rejected.
    fn run(
        &mut self,
        request: &Recovered<TxEnvelope>,
        what: &str,
    ) -> Result<TxResult, Disagreement> {
        let result = self
            .evm
            .transact(request)
            .map(ExecutedTx::commit)
            .map_err(|error| Disagreement::Setup(format!("{what} is invalid: {error:?}")))?;
        let shared = &mut *self.shared.borrow_mut();
        // `vm.chainId` lasts until the next one.
        shared.chain_id = self.evm.tx_env().chain_id;
        if let Some(reason) = shared.cheats.unsupported.take() {
            return Err(reason);
        }
        if let Some(reason) = shared.unsupported.take() {
            return Err(reason);
        }
        if result.is_revert() && replay_cheats::assumed_away(&result.output) {
            return Err(Disagreement::Assumption);
        }
        Ok(result)
    }
}

fn describe(result: &TxResult) -> String {
    if result.is_success() {
        String::from("it succeeds")
    } else if result.is_revert() {
        format!(
            "it reverts with 0x{}",
            alloy_primitives::hex::encode(&result.output)
        )
    } else {
        format!("it halts: {:?}", result.stop)
    }
}

/// Runs the deployment, `setUp()` and the test through evm2, and checks the test fails as
/// `failure` says.
pub(crate) fn replay(inputs: Inputs<'_>, failure: Failure) -> Result<(), Disagreement> {
    let spec = spec(inputs.hardfork);
    let mut version = Version::new(spec);
    version.chain_id = 31337;
    version.tx_gas_limit_cap = u64::MAX;
    version.max_code_size = inputs.code_size_limit;
    // As forge sets it (`EvmOpts::version`): evm2 keeps the two limits apart, and forge makes the
    // initcode limit twice the code size limit.
    version.max_initcode_size = inputs.code_size_limit.saturating_mul(2);
    version.memory_limit = if inputs.memory_limit < MEMORY_LIMIT {
        inputs.memory_limit as u64
    } else {
        u64::MAX
    };
    version.features.remove(EvmFeatures::NONCE_CHECK);
    // As in forge, so a sequence can come from an account with code, such as the test
    // contract.
    version.features.remove(EvmFeatures::EIP3607);
    let block = BlockEnvExt {
        number: inputs.start.number,
        timestamp: inputs.start.timestamp,
        beneficiary: Address::ZERO,
        gas_limit: U256::from(GAS_LIMIT),
        basefee: U256::ZERO,
        prevrandao: U256::ZERO,
        blob_basefee: U256::from(1u8),
        ..BlockEnvExt::default()
    };
    let mut evm = Evm::new_with_execution_config(
        ExecutionConfig::for_spec_and_version(spec, version),
        spec,
        block,
        evm2::ethereum::ethereum_tx_registry(spec),
        EmptyDB::default(),
        Precompiles::base(spec),
    );
    let shared = Rc::new(RefCell::new(Shared {
        cheats: Cheats::new(
            inputs.index,
            inputs.env,
            inputs.created.unwrap_or_default(),
            inputs.isolate,
        ),
        unsupported: None,
        chain_id: U256::from(31337u64),
    }));
    evm.set_inspector(Replay(Rc::clone(&shared)));
    let mut run = Run { evm, shared };
    run.set_account(
        SENDER,
        AccountInfo::new(U256::MAX, 1, alloy_primitives::KECCAK256_EMPTY, None),
    );
    run.set_account(
        TEST_CONTRACT,
        AccountInfo::new(INITIAL_BALANCE, 0, alloy_primitives::KECCAK256_EMPTY, None),
    );
    // Code 0x00 with the hashes the engine gives: forge's for the cheatcode account, and
    // none for svm's.
    for (cheats, code_hash) in [(CHEATCODES, CHEATCODES_CODE_HASH), (SVM, B256::ZERO)] {
        let code = Bytecode::new_raw(Bytes::from_static(&[0x00]));
        run.set_account(
            cheats,
            AccountInfo::new(U256::ZERO, 0, code_hash, Some(code)),
        );
    }
    for system in system_accounts(inputs.chimera) {
        let code = Bytecode::new_raw(Bytes::from_static(system.code));
        run.set_account(
            system.address,
            AccountInfo::new(U256::ZERO, system.nonce, code.hash_slow(), Some(code)),
        );
        for (slot, value) in system.storage {
            run.evm.state_mut().overlay_db_mut().insert_account_storage(
                &system.address,
                &slot,
                &value,
            );
        }
    }
    if inputs.chimera {
        for (address, initcode) in &inputs.installs {
            run.install(inputs.deployer, *address, initcode)?;
        }
    } else {
        for library in inputs.index.libraries() {
            let call = Call {
                sender: LIBRARY_DEPLOYER,
                to: Some(CREATE2_DEPLOYER),
                calldata: library_deployment(library),
                ..Call::test(Vec::new())
            };
            let result = run.run_call(TEST_CONTRACT, &call, "a library's deployment")?;
            if !result.is_success() {
                return Err(Disagreement::Setup(format!(
                    "a library's deployment fails: {}",
                    describe(&result)
                )));
            }
        }
    }
    let deployment = tx(SENDER, TxKind::Create, U256::ZERO, inputs.initcode);
    let deployed = run.run(&deployment, "the deployment")?;
    let Some(address) = deployed.created_address.filter(|_| deployed.is_success()) else {
        return Err(Disagreement::Setup(format!(
            "the deployment fails: {}",
            describe(&deployed)
        )));
    };
    let sender = run.account(SENDER);
    run.set_account(
        SENDER,
        AccountInfo {
            balance: INITIAL_BALANCE,
            ..sender
        },
    );
    for (account, balance) in inputs.balances {
        let info = run.account(account);
        run.set_account(account, AccountInfo { balance, ..info });
    }
    if let Some(set_up) = inputs.set_up {
        let call = tx(SENDER, TxKind::Call(address), U256::ZERO, set_up.to_vec());
        let result = run.run(&call, "setUp()")?;
        if !result.is_success() {
            return Err(Disagreement::Setup(format!(
                "setUp() fails: {}",
                describe(&result)
            )));
        }
    }
    // The engine starts tests only from states no assertion failed on.
    if run.shared.borrow().cheats.assertion_failed {
        return Err(Disagreement::Setup(String::from(
            "an assertion fails before the test",
        )));
    }
    let Some((last, before)) = inputs.calls.split_last() else {
        return Err(Disagreement::Setup(String::from("no call to replay")));
    };
    for (index, call) in before.iter().enumerate() {
        let result = run.run_call(address, call, "a call of the sequence")?;
        if result.is_success() == call.reverts || run.shared.borrow().cheats.assertion_failed {
            return Err(Disagreement::Sequence {
                index,
                reason: describe(&result),
            });
        }
    }
    let result = run.run_call(address, last, "the test")?;
    let reverted_with =
        |expected: &dyn Fn(&[u8]) -> bool| result.is_revert() && expected(&result.output);
    let failed = match failure {
        Failure::Assertion => run.shared.borrow().cheats.assertion_failed,
        Failure::Panic(code) => {
            let mut panic = PANIC.to_vec();
            panic.extend(code.to_be_bytes::<32>());
            reverted_with(&|output| output == panic.as_slice())
        }
        Failure::NestedPanic(code) => run.shared.borrow().cheats.nested_panics.contains(&code),
        Failure::Unmet => reverted_with(&ouroboros_evm::expect::unmet),
        Failure::DsTest => {
            run.shared.borrow().cheats.snapshot_failure
                || !db(run
                    .evm
                    .state_mut()
                    .storage_slot_untracked(&CHEATCODES, &failed_slot()))
                .is_zero()
        }
        Failure::Untrue => {
            run.shared.borrow().cheats.assertion_failed
                || !(result.is_success()
                    && result.output[..] == U256::from(1u8).to_be_bytes::<32>())
        }
        Failure::Unreverted => run.shared.borrow().cheats.assertion_failed || !result.is_revert(),
    };
    if failed {
        Ok(())
    } else {
        Err(Disagreement::NoFailure(describe(&result)))
    }
}

/// evm2's name for `hardfork`.
const fn spec(hardfork: Hardfork) -> SpecId {
    match hardfork {
        Hardfork::Frontier => SpecId::FRONTIER,
        Hardfork::Homestead => SpecId::HOMESTEAD,
        Hardfork::TangerineWhistle => SpecId::TANGERINE,
        Hardfork::SpuriousDragon => SpecId::SPURIOUS_DRAGON,
        Hardfork::Byzantium => SpecId::BYZANTIUM,
        Hardfork::Petersburg => SpecId::PETERSBURG,
        Hardfork::Istanbul => SpecId::ISTANBUL,
        Hardfork::Berlin => SpecId::BERLIN,
        Hardfork::London => SpecId::LONDON,
        Hardfork::Paris => SpecId::MERGE,
        Hardfork::Shanghai => SpecId::SHANGHAI,
        Hardfork::Cancun => SpecId::CANCUN,
        Hardfork::Prague => SpecId::PRAGUE,
        Hardfork::Osaka => SpecId::OSAKA,
    }
}
