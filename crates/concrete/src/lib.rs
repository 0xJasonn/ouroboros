//! A concrete EVM interpreter for fuzzing: plain words, gas counted exactly as evm2 counts
//! it, memory capped, state in flat maps with an undo journal, and what a fuzzer records
//! compiled in through a [`Recorder`].
//!
//! Transactions follow evm2: [`Tx::caller`] pays the value and `gas_limit × gas_price` up
//! front, gets back the gas it didn't use, and its nonce goes up; the coinbase gets the tip
//! and the base fee is burned. A transaction evm2 would reject is [`Outcome::Rejected`].

mod calls;
mod code;
mod conditions;
mod cover;
mod emit;
mod expect;
mod fast;
mod gas;
mod hook;
pub mod input;
mod interp;
mod mock;
mod origin;
mod pairs;
mod record;
pub mod setup;
mod storage;
pub mod track;
mod tree;
mod word;
mod world;

use alloy_primitives::{Address, B256, U256};
use ouroboros_evm::Hardfork;

pub use code::{Code, JumpRecord};
pub use conditions::{Conditions, Site, distance};
pub use cover::{Coverage, Frontier, Gap, MAX_FIELD, Novelty, PathId, Ran, Run, Template};
pub use interp::{ArtifactCode, Carried, HostCheat, Interp};
pub use origin::{Cmp, Cond, Node, Operation, Origins, Seen, Tag};
pub use pairs::{Pair, Pairs};
pub use storage::Generated;
pub use tree::{State, Tree};
pub use world::{Account, Delta, Shape, Storage, World};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub coinbase: Address,
    pub timestamp: U256,
    pub number: U256,
    pub prevrandao: U256,
    pub gas_limit: U256,
    pub chain_id: U256,
    pub basefee: U256,
    pub blob_basefee: U256,
}

/// No block gas limit to speak of and no base fee, as revm's `BlockEnv` default had; evm2's
/// `BlockEnvExt` default starts the timestamp and the blob base fee at 1 instead of 0.
impl Default for Block {
    fn default() -> Self {
        Self {
            coinbase: Address::ZERO,
            timestamp: U256::ZERO,
            number: U256::ZERO,
            prevrandao: U256::ZERO,
            gas_limit: U256::from(u64::MAX),
            chain_id: U256::ZERO,
            basefee: U256::ZERO,
            blob_basefee: U256::ZERO,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Tx {
    pub caller: Address,
    pub origin: Address,
    pub to: To,
    pub value: U256,
    pub input: Vec<u8>,
    pub gas_price: U256,
    pub gas_limit: u64,
    pub lists: TxLists,
}

/// The lists a typed transaction carries past a legacy one. All empty, the default, is a
/// legacy transaction.
#[derive(Clone, Debug, Default)]
pub struct TxLists {
    /// Accounts and their slots, warm from the start, for 2400 gas an account and 1900 a slot
    /// (EIP-2930).
    pub access_list: Vec<(Address, Vec<U256>)>,
    /// The versioned hashes `BLOBHASH` reads, each blob 2^17 blob gas, paid at the block's blob
    /// base fee and burned (EIP-4844).
    pub blob_hashes: Vec<B256>,
    /// The most the sender pays for a unit of blob gas.
    pub max_fee_per_blob_gas: U256,
    /// Delegations set before the transaction's call runs, 25000 gas each, half of it refunded
    /// for an authority that exists (EIP-7702).
    pub authorizations: Vec<Authorization>,
}

/// An EIP-7702 authorization, its signer recovered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Authorization {
    pub chain_id: U256,
    pub address: Address,
    pub nonce: u64,
    /// Who signed it, or `None` if the signature recovers no one.
    pub authority: Option<Address>,
}

/// Where a transaction goes: a call to an account, or a create whose input is the initcode.
/// The new account's address comes from the caller's nonce before the transaction bumps it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum To {
    Call(Address),
    Create,
}

#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// Growing a frame's memory past this many bytes halts it with [`Halt::MemoryLimit`].
    pub memory_limit: usize,
    /// Jumps one transaction may take before it ends with [`Outcome::JumpLimit`]: a bound
    /// on work apart from gas, for transactions with large gas limits.
    pub jump_limit: u64,
    pub hardfork: Hardfork,
    /// The most code a create may deploy (EIP-170); initcode may be twice as long (EIP-3860).
    pub code_size_limit: usize,
    /// Answers calls to forge's cheatcode address and halmos's svm address (see
    /// `Interp::cheat`); without it, or for a cheat the interpreter doesn't run, a call there
    /// is [`Unsupported::Cheatcode`] or [`Unsupported::Svm`].
    pub cheatcodes: bool,
    /// Whether Osaka's cap of 2^24 gas per transaction (EIP-7825) applies. forge's tests
    /// run without it.
    pub tx_gas_cap: bool,
    /// forge's `isolate`, as forge 1.9.0's `InspectorStack` runs it: a `CALL` or `CREATE`
    /// (not `CREATE2`) from the transaction's own frame, other than to the cheatcode address,
    /// runs as a transaction of its own. Its sender's nonce goes up, even if it fails; it pays
    /// a transaction's intrinsic gas and calldata floor from the gas it was given, and starts
    /// with every account and slot cold and no transient storage, with a base fee and gas
    /// price of zero. Its refund is capped as a transaction's and goes to the caller. A
    /// `STATICCALL` from that frame first makes every account and slot cold.
    pub isolate: bool,
    /// Whether the transactions stand for calls one forge test makes: what `SELFDESTRUCT`
    /// destroys then stays until the test ends, so none of them deletes it.
    pub one_test: bool,
    pub semantics: Semantics,
    /// How long code runs untranslated: until the careful loop has run this many jumps in it
    /// for each of its instructions; 0 translates it the first time it runs, as
    /// `Config::default()` does, so that tests run the translated code. Initcode is never
    /// translated. Runs that keep code alive across calls use [`TRANSLATE_AFTER`].
    pub translate_after: u32,
}

/// [`Config::translate_after`] for runs that call the same code many times. Translating costs
/// far more than one short call gains: a cold Seaport call ran 15 times faster without it.
/// Measured in evm2's harness against translating at once (cycles, cold): 75-97% less on
/// calls too short to earn it (Seaport, Balancer, Uniswap v3, Curve), 6-15% less on burntpix,
/// whose created contracts no longer get translated each run, and within 2% on long runs but
/// erc20_transfer, 10% more. 2 and above cost long runs more (17% on erc20_transfer at 2).
pub const TRANSLATE_AFTER: u32 = 1;

/// Whose cheat semantics the interpreter follows where forge and the symbolic engine differ.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Semantics {
    /// forge 1.10.1's, but for two changes 1.10.1 made by accident, where it keeps 1.9.0's:
    /// a `mockFunction` redirect warms the code it runs, and `copyStorage` in a call
    /// `isolate` runs copies the slots the whole test loaded.
    #[default]
    Forge,
    /// The symbolic engine's, which follows halmos, for replaying the engine's
    /// counterexamples: a failed `vm.assert*` ends the transaction with
    /// [`Outcome::AssertionFailed`] and a false `vm.assume` with [`Outcome::AssumedAway`],
    /// even in a call whose caller would catch the revert; a transaction that doesn't
    /// succeed puts the pranks back as they were at its start.
    Engine,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            memory_limit: 1 << 24,
            jump_limit: 100_000_000,
            hardfork: Hardfork::default(),
            code_size_limit: 0x6000,
            cheatcodes: false,
            tx_gas_cap: true,
            isolate: false,
            one_test: false,
            semantics: Semantics::Forge,
            translate_after: 0,
        }
    }
}

/// How a frame ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    Stop,
    Return(Vec<u8>),
    Revert(Vec<u8>),
    OutOfGas,
    InvalidOpcode(u8),
    InvalidJump,
    StackUnderflow,
    StackOverflow,
    MemoryLimit,
    StateChangeInStaticCall,
    ReturnDataOutOfBounds,
    /// A transaction sent to a precompile that rejected its input (evm2's
    /// `PrecompileError`); one that runs out of gas is [`Halt::OutOfGas`].
    PrecompileFailed,
    /// `CREATE` or `CREATE2` with initcode longer than twice the code size limit (EIP-3860).
    InitCodeSizeLimit,
    /// A create transaction whose address holds code or a nonce. A `CREATE` there pushes
    /// zero instead.
    CreateCollision,
    /// A create transaction's initcode returned code over the limit (EIP-170), or starting
    /// with `0xEF` (EIP-3541). A `CREATE` that does this pushes zero instead.
    InvalidDeployedCode,
}

/// What the interpreter doesn't run yet; the transaction ends there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unsupported {
    /// A call to the cheatcode address with this selector, zero-padded if the input is
    /// shorter.
    Cheatcode([u8; 4]),
    /// A call to halmos's svm address, whose cheats make symbolic values, with this
    /// selector, zero-padded likewise.
    Svm([u8; 4]),
}

impl Unsupported {
    /// The cheat `input` calls, as [`Unsupported::Cheatcode`].
    pub(crate) fn cheatcode(input: &[u8]) -> Self {
        Self::Cheatcode(selector(input))
    }

    /// The svm cheat `input` calls, as [`Unsupported::Svm`].
    pub(crate) fn svm(input: &[u8]) -> Self {
        Self::Svm(selector(input))
    }
}

/// The first four bytes of `input`, zero-padded.
pub(crate) fn selector(input: &[u8]) -> [u8; 4] {
    let mut selector = [0; 4];
    for (to, &from) in selector.iter_mut().zip(input) {
        *to = from;
    }
    selector
}

/// How a transaction ended. Only [`Outcome::Halted`] changes the world; a halt that isn't a
/// success keeps the gas payment and the sender's nonce, and undoes what the code did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Halted(Halt),
    Unsupported {
        what: Unsupported,
        address: Address,
        pc: u32,
    },
    JumpLimit,
    /// Invalid as a transaction: nothing runs and nothing is paid.
    Rejected(Rejected),
    /// Under [`Semantics::Engine`], a `vm.assert*` that failed.
    AssertionFailed,
    /// Under [`Semantics::Engine`], a `vm.assume` whose condition is false.
    AssumedAway,
    /// The run left the path whose values [`Interp::path_values`] holds.
    Diverged(Divergence),
    /// A fork fetch failed; the transaction changed nothing.
    Fork(ouroboros_fork::FetchError),
}

/// A value a cheat returned on the path a counterexample came from, which the symbolic
/// engine chose and the replay can't compute: the replay hands them back in the order the
/// path asked for them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PathValue {
    /// An svm `create*` or Kontrol `fresh*` variable's value before the cheat extends it, a
    /// `vm.random*` word, a `snapshotStorage` hash, or a `snapshotState` ID under
    /// [`Semantics::Engine`].
    Word(U256),
    /// What `createBytes`, `createString`, `freshBytes` or `randomBytes` returned: the
    /// bytes of the array from index 0, as many as the cheat asks for.
    Bytes(ouroboros_expr::ArrayValue),
    /// The calldata `createCalldata` picked.
    Calldata(Vec<u8>),
    /// The calldata of the call `executeFromHere` made, or `None` if it returned at once.
    Reentry(Option<Vec<u8>>),
    /// The storage `enableSymbolicStorage` or Kontrol's `symbolicStorage` gave an account,
    /// but for the slots in `kept`, which the path had written and which keep their values.
    Storage {
        array: ouroboros_expr::ArrayValue,
        kept: std::collections::BTreeSet<U256>,
    },
}

/// How a run left the path it replays.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Divergence {
    /// A cheat asked for a value after the path's last.
    Exhausted,
    /// A cheat asked for another kind of value than the path's next.
    Kind,
    /// A `vm.random*` cheat named `cheat` got a value forge can't return for its arguments.
    Random { cheat: &'static str, value: U256 },
    /// `setArbitraryStorage`'s `epoch`th mark generates a value for `address`'s `slot` where
    /// the path generated none.
    ArbitraryNotGenerated {
        address: Address,
        slot: U256,
        epoch: u32,
    },
    /// A call that enabled symbolic storage fails, which no engine path does.
    EnableReverted,
}

/// Why evm2 rejects a transaction before running it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    /// Above 2^24 gas, from Osaka (EIP-7825).
    GasLimitAboveCap,
    GasLimitAboveBlock,
    GasPriceBelowBaseFee,
    IntrinsicGasAboveLimit,
    /// The calldata floor (EIP-7623) above the gas limit.
    FloorGasAboveLimit,
    /// A create transaction's initcode longer than twice the code size limit, from Shanghai
    /// (EIP-3860).
    InitCodeSizeLimit,
    NonceOverflow,
    /// The caller can't pay `gas_limit × gas_price` plus the value and the most its blobs
    /// can cost.
    InsufficientFunds,
    /// A create with blobs or authorizations, which no transaction type carries.
    CreateWithBlobsOrAuthorizations,
    /// Blobs before Cancun.
    BlobsBeforeCancun,
    /// Authorizations before Prague.
    AuthorizationsBeforePrague,
    /// A blob fee cap below the block's blob base fee.
    BlobFeeBelowBlobBaseFee,
    /// A blob hash whose version byte isn't 0x01.
    BlobVersion,
    /// More blobs than a transaction may carry: 6, or 9 in Prague.
    TooManyBlobs,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Log {
    pub address: Address,
    pub topics: Vec<B256>,
    pub data: Vec<u8>,
}

/// What a fuzzer records, called inline from the loop. With `ON` false the calls and the
/// work to make their arguments compile away.
pub trait Recorder {
    const ON: bool;
    /// Whether [`Recorder::compare`] is called: a cost on every comparison, kept apart from
    /// `ON`.
    const COMPARE: bool;
    /// A `JUMPI` at `pc` of `address`'s code, and whether it jumped.
    fn branch(&mut self, address: Address, pc: u32, taken: bool);
    /// A storage key read (`write` false) or written.
    fn storage(&mut self, address: Address, key: U256, write: bool);
    /// A `KECCAK256` input and its hash, run with `address`'s storage, as an `SSTORE` there
    /// would write it (the caller's under `DELEGATECALL`).
    fn hash(&mut self, address: Address, data: &[u8], hash: U256);
    /// A frame starts running `code_address`'s code: the transaction's own, or a call's
    /// that has code. Calls that run no code (to an account without any, or failing
    /// before they start) start no frame.
    fn enter(&mut self, code_address: Address);
    /// A frame starts running a create's initcode, for the account at `address`. Kept apart
    /// from [`Recorder::enter`], since the code that runs isn't the account's.
    fn enter_init(&mut self, address: Address);
    /// The innermost frame halts; `success` unless it reverted or failed.
    fn exit(&mut self, success: bool);
    /// A `JUMP`, or a `JUMPI` that jumped, to a target taken from the stack rather than
    /// pushed right before it: the jump's pc and the pc it went to. Walking a run over the
    /// contextual graph needs these where the graph couldn't resolve the target.
    fn jump(&mut self, address: Address, pc: u32, to: u32);
    /// An `SSTORE` at `pc` of `new` to `key`, which held `old` just before.
    fn sstore(&mut self, address: Address, pc: u32, key: U256, old: U256, new: U256);
    /// The operands of an `EQ`, `LT`, `GT`, `SLT`, `SGT` or `SUB`, in stack order, or the
    /// pushed one first where the operator is fused with its `PUSH`: solc compiles `a == b`
    /// in a branch as `SUB` and a `JUMPI` on the difference. `at` is the code and pc of the
    /// comparison, or of the call for a forge-std assertion's, `None` in initcode.
    fn compare(&mut self, at: Option<(Address, u32)>, kind: Cmp, a: U256, b: U256);
    /// The operands of a `MOD`, the dividend first, where [`Recorder::COMPARE`] is set.
    fn remainder(&mut self, _: U256, _: U256) {}
    /// The operands of a `DIV`, the dividend first, where [`Recorder::COMPARE`] is set.
    fn quotient(&mut self, _: U256, _: U256) {}
    /// Whether [`Recorder::step`] is called. It runs every frame in the careful loop, so it
    /// is for reruns, never a campaign.
    const STEP: bool = false;
    /// Whether a recorder with [`Recorder::STEP`] sees this run's steps: one that doesn't has
    /// its frames run in the fast loop, at a campaign's speed.
    fn steps(&self) -> bool {
        Self::STEP
    }
    /// An instruction about to run, after its gas and stack checks: a fused `PUSH` and jump
    /// come as two, the jump with the stack from before the push.
    fn step(&mut self, _: &Executing<'_>) {}
}

/// What [`Recorder::step`] sees of the frame running an instruction.
pub struct Executing<'a> {
    /// The account whose storage the frame uses.
    pub address: Address,
    pub code: &'a [u8],
    /// The code's hash.
    pub hash: B256,
    pub pc: u32,
    /// The jump of a fused `PUSH` and jump: its target, just pushed, isn't on `stack`.
    pub fused: bool,
    /// The stack, its top last.
    pub stack: &'a [U256],
    pub memory: &'a [u8],
    pub input: &'a [u8],
}

/// Records nothing.
impl Recorder for () {
    const ON: bool = false;
    const COMPARE: bool = false;
    fn branch(&mut self, _: Address, _: u32, _: bool) {}
    fn storage(&mut self, _: Address, _: U256, _: bool) {}
    fn hash(&mut self, _: Address, _: &[u8], _: U256) {}
    fn enter(&mut self, _: Address) {}
    fn enter_init(&mut self, _: Address) {}
    fn exit(&mut self, _: bool) {}
    fn jump(&mut self, _: Address, _: u32, _: u32) {}
    fn sstore(&mut self, _: Address, _: u32, _: U256, _: U256, _: U256) {}
    fn compare(&mut self, _: Option<(Address, u32)>, _: Cmp, _: U256, _: U256) {}
}

/// What a run did that decides its path through each frame's code, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Enter(Address),
    /// A create's initcode, run for the account at this address.
    EnterInit(Address),
    Exit {
        success: bool,
    },
    Branch {
        pc: u32,
        taken: bool,
    },
    Jump {
        pc: u32,
        to: u32,
    },
    /// An `SSTORE` at `pc`: the next of [`Record::writes`].
    Store {
        pc: u32,
    },
}

/// An `SSTORE`: where, the slot, the value before and the value written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Write {
    pub address: Address,
    pub key: U256,
    pub old: U256,
    pub new: U256,
}

/// Records everything but comparisons and the operands of `MOD`s and `DIV`s, in order.
#[derive(Clone, Debug, Default)]
pub struct Record {
    pub storage: Vec<(Address, U256, bool)>,
    pub hashes: Vec<Vec<u8>>,
    /// Frames, branches, jumps from the stack and writes, in the order they ran.
    pub trace: Vec<Event>,
    pub writes: Vec<Write>,
}

impl Record {
    pub fn clear(&mut self) {
        self.storage.clear();
        self.hashes.clear();
        self.trace.clear();
        self.writes.clear();
    }
}

impl Recorder for Record {
    const ON: bool = true;
    const COMPARE: bool = false;
    fn branch(&mut self, _: Address, pc: u32, taken: bool) {
        self.trace.push(Event::Branch { pc, taken });
    }
    fn storage(&mut self, address: Address, key: U256, write: bool) {
        self.storage.push((address, key, write));
    }
    fn hash(&mut self, _: Address, data: &[u8], _: U256) {
        self.hashes.push(data.to_vec());
    }
    fn enter(&mut self, code_address: Address) {
        self.trace.push(Event::Enter(code_address));
    }
    fn enter_init(&mut self, address: Address) {
        self.trace.push(Event::EnterInit(address));
    }
    fn exit(&mut self, success: bool) {
        self.trace.push(Event::Exit { success });
    }
    fn jump(&mut self, _: Address, pc: u32, to: u32) {
        self.trace.push(Event::Jump { pc, to });
    }
    fn sstore(&mut self, address: Address, pc: u32, key: U256, old: U256, new: U256) {
        self.trace.push(Event::Store { pc });
        self.writes.push(Write {
            address,
            key,
            old,
            new,
        });
    }
    fn compare(&mut self, _: Option<(Address, u32)>, _: Cmp, _: U256, _: U256) {}
}

/// Records what [`track::walk`] reads, the hashes of two words that place mapping entries,
/// and the first few other hash inputs: a [`Record`] without its storage reads and the rest
/// of its hash inputs, which cost a push per `SLOAD` and a copy per `KECCAK256`.
#[derive(Clone, Debug, Default)]
pub struct Trace {
    pub trace: Vec<Event>,
    /// The code address of each [`Event::Enter`] in `trace`, in order: the frames a walk
    /// looks up, without a pass over every event.
    pub entered: Vec<Address>,
    pub writes: Vec<Write>,
    /// Each 64-byte `KECCAK256`, in order.
    pub pairs: Pairs,
    /// The inputs of the first [`MAX_INPUTS`] other `KECCAK256`s of at most
    /// [`MAX_INPUT_BYTES`] bytes, in order: commitments and typed-data hashes, which the
    /// symbolic worker can then tell a symbolic hash equal to.
    pub inputs: Vec<Vec<u8>>,
    /// The operands of the first [`MAX_COMPARES`] comparisons and subtractions, in order.
    pub compares: Vec<(U256, U256)>,
    /// The operands of the first [`MAX_REMAINDERS`] `MOD`s, in order: how a harness's
    /// `x % n` clamps what it is passed.
    pub remainders: Vec<(U256, U256)>,
    /// The operands of the first [`MAX_QUOTIENTS`] `DIV`s, in order: where a call rounds.
    pub quotients: Vec<(U256, U256)>,
    /// The first [`MAX_CONDITIONS`] comparisons outside initcode, with where they ran: what
    /// [`Coverage::comparisons`] scores by its distance to the outcome no call has had. A
    /// `SUB` is one only as the condition of the next `JUMPI` (solc's `a == b` in a branch),
    /// then as an `EQ`.
    pub conditions: Vec<Condition>,
    /// The last `SUB` since the frame's last `JUMPI`, comparison, call or return: the
    /// condition of the next `JUMPI`, if that comes first.
    pub sub: Option<Condition>,
    /// Whether `SLOAD`s go to `reads`: a push per `SLOAD`, so only for the runs that want
    /// them.
    pub reading: bool,
    /// Each slot an `SLOAD` read while `reading`, as its account and key, in order.
    pub reads: Vec<(Address, U256)>,
}

/// The most hash inputs other than pairs a [`Trace`] keeps.
pub const MAX_INPUTS: usize = 16;

/// The longest hash input other than a pair a [`Trace`] keeps.
pub const MAX_INPUT_BYTES: usize = 1024;

/// The most comparisons a [`Trace`] keeps: a loop's bound check would fill any more.
pub const MAX_COMPARES: usize = 64;

/// The most `MOD`s a [`Trace`] keeps: a harness clamps its arguments first.
pub const MAX_REMAINDERS: usize = 16;

/// The most `DIV`s a [`Trace`] keeps: checked multiplications make some of their own.
pub const MAX_QUOTIENTS: usize = 32;

/// The most [`Condition`]s a [`Trace`] keeps: past the decoding's bound checks, enough for a
/// call's own comparisons and those of the calls it makes.
pub const MAX_CONDITIONS: usize = 1024;

/// A comparison a run made: the code it is in, its pc (the call's for a forge-std
/// assertion's), what it compares and its operands, in the order [`Recorder::compare`] gives
/// them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Condition {
    pub address: Address,
    pub pc: u32,
    pub kind: Cmp,
    pub a: U256,
    pub b: U256,
}

impl Trace {
    pub fn clear(&mut self) {
        self.trace.clear();
        self.entered.clear();
        self.writes.clear();
        self.pairs.clear();
        self.inputs.clear();
        self.compares.clear();
        self.remainders.clear();
        self.quotients.clear();
        self.conditions.clear();
        self.sub = None;
        self.reads.clear();
    }

    fn condition(&mut self, condition: Condition) {
        if self.conditions.len() < MAX_CONDITIONS {
            self.conditions.push(condition);
        }
    }
}

impl Recorder for Trace {
    const ON: bool = true;
    const COMPARE: bool = true;
    fn branch(&mut self, _: Address, pc: u32, taken: bool) {
        self.trace.push(Event::Branch { pc, taken });
        if let Some(sub) = self.sub.take() {
            self.condition(sub);
        }
    }
    fn storage(&mut self, address: Address, key: U256, write: bool) {
        if self.reading && !write {
            self.reads.push((address, key));
        }
    }
    fn hash(&mut self, address: Address, data: &[u8], hash: U256) {
        if let Some((first, second)) = data.split_at_checked(32)
            && second.len() == 32
        {
            self.pairs.push(Pair {
                address,
                hash,
                key: U256::from_be_slice(first),
                base: U256::from_be_slice(second),
            });
        } else if self.inputs.len() < MAX_INPUTS && data.len() <= MAX_INPUT_BYTES {
            self.inputs.push(data.to_vec());
        }
    }
    fn enter(&mut self, code_address: Address) {
        self.trace.push(Event::Enter(code_address));
        self.entered.push(code_address);
        self.sub = None;
    }
    fn enter_init(&mut self, address: Address) {
        self.trace.push(Event::EnterInit(address));
        self.sub = None;
    }
    fn exit(&mut self, success: bool) {
        self.trace.push(Event::Exit { success });
        self.sub = None;
    }
    fn jump(&mut self, _: Address, pc: u32, to: u32) {
        self.trace.push(Event::Jump { pc, to });
    }
    fn sstore(&mut self, address: Address, pc: u32, key: U256, old: U256, new: U256) {
        self.trace.push(Event::Store { pc });
        self.writes.push(Write {
            address,
            key,
            old,
            new,
        });
    }
    fn remainder(&mut self, a: U256, b: U256) {
        if self.remainders.len() < MAX_REMAINDERS {
            self.remainders.push((a, b));
        }
    }
    fn quotient(&mut self, a: U256, b: U256) {
        if self.quotients.len() < MAX_QUOTIENTS {
            self.quotients.push((a, b));
        }
    }
    fn compare(&mut self, at: Option<(Address, u32)>, kind: Cmp, a: U256, b: U256) {
        if self.compares.len() < MAX_COMPARES {
            self.compares.push((a, b));
        }
        let Some((address, pc)) = at else {
            self.sub = None;
            return;
        };
        let condition = Condition {
            address,
            pc,
            kind,
            a,
            b,
        };
        if kind == Cmp::Sub {
            self.sub = Some(Condition {
                kind: Cmp::Eq,
                ..condition
            });
        } else {
            self.sub = None;
            self.condition(condition);
        }
    }
}
