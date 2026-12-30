//! A handler's input domains from the setUp state (`runner::domain`), and what a call of it
//! does there: whether it succeeds and the id of the paths it ran, on the concrete
//! interpreter, each call undone. The paths report ([`super::paths`]) and the tests
//! that check the domains against every input read them. A campaign's side of `--domains` is here too: the engine's
//! thread (`Helper`), the domains found (`Book`) and the draws from them.
//!
//! A domain holds in every state that agrees with the one it came from on its path's
//! [`Footprint`]: the state its conditions on inputs read. Taken from one run, the footprint
//! widens where another input could read elsewhere: a slot whose key came from an input
//! stands for its account's whole storage. The code of each account it ran is in it. A footprint that misses a
//! read only makes the fuzzer draw inputs that take another path, or none: every call still
//! runs concretely.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread;
use std::time::{Duration, Instant};

use alloy_json_abi::{Function, StateMutability};
use alloy_primitives::{Address, B256, U256};
use ouroboros_branch::Abs;
use ouroboros_concrete::input::{self, Rng};
use ouroboros_concrete::{
    Block, Coverage, Event, Interp, Node, Novelty, Origins, Tag, Trace, Tree, World,
};
use ouroboros_evm::Env;
use ouroboros_evm::abi::ArgValue;

use super::descent;
use super::worker::{Preimages, env_of, storage_key};
use super::{calldata, harness_at};
use crate::abi::real_selector;
use crate::artifacts::{Artifact, Index};
use crate::diagnose;
use crate::harness::{self, Target};
use crate::progress::{self, Note};
use crate::replay::{self, Call};
use crate::runner::domain::{self, Answer, Budget, Found, Label, Witness};

pub use crate::runner::domain::Goal;
use crate::runner::{self, Options};

/// The setUp state of a test contract, for [`with_probe`]'s callback.
pub struct Probe<'p, 'a> {
    /// Always there but while [`Probe::footprint`] runs it with another recorder.
    interp: Option<Interp<'a, Trace>>,
    tree: Tree,
    targets: Vec<Target<'p>>,
    senders: Vec<Address>,
    preimages: Vec<Vec<u8>>,
    coverage: Coverage,
    index: &'p Index,
    artifact: &'p Artifact,
    options: &'p Options,
}

/// Runs `then` on `artifact`'s setUp state.
///
/// # Errors
///
/// When the test's settings don't parse, or the deployment, `setUp()` or the getters fail.
pub fn with_probe<T>(
    artifact: &Artifact,
    index: &Index,
    options: &Options,
    then: impl FnOnce(&mut Probe<'_, '_>) -> T,
) -> Result<T, String> {
    let options = runner::test_options(artifact, options, "setUp()")?;
    let mut inputs = runner::bare_inputs(artifact, index, &options.env);
    runner::configure_replay(&mut inputs, artifact, index, &options)?;
    let mut interp = replay::start(&inputs, Trace::default());
    replay::deploy(&mut interp, &inputs).map_err(|error| error.to_string())?;
    let mut preimages = Preimages::default();
    preimages.learn(&interp.rec);
    let tree = Tree::new(&interp);
    let mut recovered = None;
    let (filters, targets) = harness_at(
        &mut interp,
        &tree,
        artifact,
        index,
        &mut recovered,
        &options,
        &inputs,
    )?;
    let mut probe = Probe {
        interp: Some(interp),
        tree,
        targets,
        senders: harness::sender_pool(&filters),
        preimages: preimages.all(),
        coverage: Coverage::new(Vec::new()),
        index,
        artifact,
        options: &options,
    };
    Ok(then(&mut probe))
}

impl Probe<'_, '_> {
    /// The handlers the fuzzer calls: each one's contract, address and function.
    pub fn handlers(&self) -> impl Iterator<Item = (&str, Address, &Function)> {
        self.targets
            .iter()
            .map(|target| (target.contract, target.address, target.function))
    }

    /// The senders the fuzzer calls from.
    pub fn senders(&self) -> &[Address] {
        &self.senders
    }

    /// The domains of `function` at `target`, from any of the fuzzer's senders.
    ///
    /// # Errors
    ///
    /// When `target` has no code, or the solver fails.
    pub fn domains(
        &self,
        target: Address,
        function: &Function,
        budget: Budget,
    ) -> Result<Answer, String> {
        let interp = self
            .interp
            .as_ref()
            .ok_or("the probe lost its interpreter")?;
        let job = Job::new(
            (&interp.world, &interp.block),
            (target, function, U256::ZERO),
            self.preimages.clone(),
            budget,
        )?;
        job.run(self.index, self.artifact, self.options, &self.senders)
    }

    /// The domains of `function` at `target`, as the campaign asks at a call of it with `args`
    /// from `sender` sending `value`, the arguments at `keyed` known to key storage: the most
    /// value is the sender's balance.
    ///
    /// # Errors
    ///
    /// When `target` has no code, or the solver fails.
    pub fn domains_at(
        &self,
        target: Address,
        function: &Function,
        (args, sender, value): (&[ArgValue<U256>], Address, U256),
        keyed: &[domain::Keyed],
        budget: Budget,
    ) -> Result<Answer, String> {
        let interp = self
            .interp
            .as_ref()
            .ok_or("the probe lost its interpreter")?;
        let most = interp
            .world
            .accounts
            .get(&sender)
            .map_or(U256::ZERO, |account| account.balance);
        let job = Job::new(
            (&interp.world, &interp.block),
            (target, function, most),
            self.preimages.clone(),
            budget,
        )?
        .at(args)
        .from(sender, value)
        .keyed(keyed);
        job.run(self.index, self.artifact, self.options, &self.senders)
    }

    /// The inputs of the first path of `function` at `target`, from a call of it with `args`,
    /// that reaches `goal` ([`domain::Request::goal`]).
    ///
    /// # Errors
    ///
    /// When `target` has no code, or the solver fails.
    pub fn gap_at(
        &self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        goal: Goal,
    ) -> Result<Answer, String> {
        let interp = self
            .interp
            .as_ref()
            .ok_or("the probe lost its interpreter")?;
        let job = Job::new(
            (&interp.world, &interp.block),
            (target, function, U256::ZERO),
            self.preimages.clone(),
            super::SYMBOLIC_BUDGET,
        )?
        .at(args)
        .aimed(goal);
        job.run(self.index, self.artifact, self.options, &self.senders)
    }

    /// The id of the paths a call of `function` at `target` with `args` from `sender` ran,
    /// if it succeeded: a hash of its [`Coverage::path_features`].
    pub fn run(
        &mut self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        sender: Address,
    ) -> Option<u64> {
        let call = self.call(target, function, args, sender)?;
        let interp = self.interp.as_mut()?;
        interp.rec.clear();
        let outcome = replay::run_call(interp, &call);
        let id = outcome
            .as_ref()
            .is_ok_and(replay::succeeded)
            .then(|| feature(&self.coverage.path_features(&interp.world, &interp.rec)));
        self.tree.discard(interp);
        id
    }

    /// The `JUMPI`s a call of `function` at `target` with `args` from `sender` ran in its own
    /// frame, each with whether it jumped, in order; the call undone.
    pub fn sides(
        &mut self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        sender: Address,
    ) -> Vec<(usize, bool)> {
        let Some(call) = self.call(target, function, args, sender) else {
            return Vec::new();
        };
        let Some(interp) = self.interp.as_mut() else {
            return Vec::new();
        };
        interp.rec.clear();
        let _ = replay::run_call(interp, &call);
        let mut depth = 0usize;
        let mut sides = Vec::new();
        for event in &interp.rec.trace {
            match *event {
                Event::Enter(_) | Event::EnterInit(_) => depth += 1,
                Event::Exit { success: _ } => depth = depth.saturating_sub(1),
                Event::Branch { pc, taken } if depth == 1 => sides.push((pc as usize, taken)),
                Event::Branch { .. } | Event::Jump { .. } | Event::Store { .. } => {}
            }
        }
        self.tree.discard(interp);
        sides
    }

    /// Runs a call of `function` at `target` with `args` from `sender` and, if it succeeds,
    /// keeps its state as the one later calls and requests start from: a prefix, as Echidna's
    /// cache keys have. Whether it succeeded.
    pub fn keep(
        &mut self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        sender: Address,
    ) -> bool {
        let Some(call) = self.call(target, function, args, sender) else {
            return false;
        };
        let Some(interp) = self.interp.as_mut() else {
            return false;
        };
        let succeeded = replay::run_call(interp, &call)
            .as_ref()
            .is_ok_and(replay::succeeded);
        if succeeded {
            self.tree.keep(interp);
        } else {
            self.tree.discard(interp);
        }
        succeeded
    }

    /// Runs a call of `function` at `target` with `args` from `sender`, the call undone, and
    /// keeps what it covered, as a campaign keeps a call. Whether it covered anything new.
    pub fn cover(
        &mut self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        sender: Address,
    ) -> bool {
        let Some(call) = self.call(target, function, args, sender) else {
            return false;
        };
        let Some(interp) = self.interp.as_mut() else {
            return false;
        };
        interp.rec.clear();
        let _ = replay::run_call(interp, &call);
        let adds = self.coverage.adds(&interp.world, &interp.rec, &[]);
        self.coverage.keep();
        self.tree.discard(interp);
        adds
    }

    /// What a call from the setUp state would add to what [`Probe::cover`] kept.
    pub fn novelty(&mut self) -> Option<Novelty> {
        let interp = self.interp.as_ref()?;
        Some(self.coverage.novelty(&interp.world))
    }

    /// The footprint of a call of `function` at `target` with `args` from `sender`.
    pub fn footprint(
        &mut self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        sender: Address,
    ) -> Option<Footprint> {
        let call = self.call(target, function, args, sender)?;
        let (mut rerun, trace) = self.interp.take()?.with_recorder(Origins::new());
        // Whether it succeeds or not, the run read what it read.
        let _ = replay::run_call(&mut rerun, &call);
        self.tree.discard(&mut rerun);
        let (interp, origins) = rerun.with_recorder(trace);
        self.interp = Some(interp);
        Some(Footprint::of(&origins))
    }

    /// What a footprint hashes in the setUp state.
    pub fn values(&self, footprint: &Footprint) -> Option<u64> {
        let interp = self.interp.as_ref()?;
        Some(footprint.values(&interp.world, &interp.block))
    }

    /// A call of `function` at `target` with `args` from `sender`, `None` if the fuzzer
    /// doesn't call it.
    fn call(
        &self,
        target: Address,
        function: &Function,
        args: &[ArgValue<U256>],
        sender: Address,
    ) -> Option<Call> {
        let found = self
            .targets
            .iter()
            .find(|candidate| candidate.address == target && candidate.function == function)?;
        Some(Call {
            sender,
            value: U256::ZERO,
            delay: (U256::ZERO, U256::ZERO),
            to: Some(target),
            calldata: calldata(found, args),
            reverts: false,
        })
    }
}

/// The state a path read, as one run of it shows: what [`Footprint::values`] hashes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Footprint {
    /// Slots read at keys no input chose.
    pub slots: BTreeSet<(Address, U256)>,
    /// Accounts read at a key an input may have chosen, or one the run lost track of.
    pub accounts: BTreeSet<Address>,
    /// Whether the run read a balance.
    pub balances: bool,
    /// Whether it read the timestamp or the block number.
    pub clock: bool,
    /// The accounts whose code it ran: code deployed elsewhere doesn't move it.
    pub codes: BTreeSet<Address>,
}

impl Footprint {
    /// What the conditions of the run `origins` recorded that involve an input read. A
    /// condition that involves none takes the same side for every input from the state, so
    /// it decides whether the path runs at all, not what its inputs may be.
    pub fn of(origins: &Origins) -> Self {
        let mut footprint = Self {
            codes: origins.entered.clone(),
            ..Self::default()
        };
        let mut seen = BTreeSet::new();
        for cond in &origins.conds {
            if !chosen(origins, cond.cond) {
                continue;
            }
            let mut stack = vec![cond.cond];
            while let Some(tag) = stack.pop() {
                if !seen.insert(tag.index()) {
                    continue;
                }
                match origins.node(tag) {
                    Node::Load { address, slot, key } => {
                        if chosen(origins, slot) {
                            footprint.accounts.insert(address);
                        } else {
                            footprint.slots.insert((address, key));
                        }
                        stack.push(slot);
                    }
                    Node::Balance(inner) => {
                        footprint.balances = true;
                        stack.push(inner);
                    }
                    Node::SelfBalance => footprint.balances = true,
                    Node::Timestamp | Node::Number => footprint.clock = true,
                    Node::Derived(inner) | Node::Not(inner) | Node::Returned { inner, .. } => {
                        stack.push(inner);
                    }
                    Node::Hash { key, base, .. } => stack.extend([key, base]),
                    Node::Compare { a, b, .. } => stack.extend([a, b]),
                    Node::Unknown
                    | Node::Const
                    | Node::Calldata(_)
                    | Node::Caller
                    | Node::CallValue
                    | Node::Origin
                    | Node::This => {}
                }
            }
        }
        footprint
    }

    /// A hash of what `world` and `block` hold where the footprint reads, and of the code of
    /// the accounts it ran: two states with the same hash run the path's inputs alike. The
    /// block's constants count always, the clock only if read.
    pub fn values(&self, world: &World, block: &Block) -> u64 {
        let mut hash = 0;
        self.each_part(world, block, |_, value| hash = mix(hash, value));
        hash
    }

    /// The hash of each part [`Footprint::values`] folds, for `--diagnose` to name what
    /// moved when a domain no longer holds.
    pub fn parts(&self, world: &World, block: &Block) -> Vec<(Part, u64)> {
        let mut parts = Vec::new();
        self.each_part(world, block, |part, value| parts.push((part, value)));
        parts
    }

    fn each_part(&self, world: &World, block: &Block, mut part: impl FnMut(Part, u64)) {
        part(
            Part::Block,
            feature(&(
                block.coinbase,
                block.prevrandao,
                block.gas_limit,
                block.chain_id,
                block.basefee,
                block.blob_basefee,
            )),
        );
        if self.clock {
            part(Part::Clock, feature(&(block.timestamp, block.number)));
        }
        let mut codes = 0_u64;
        for address in &self.codes {
            let code = world
                .accounts
                .get(address)
                .map(|account| account.code.hash());
            codes = mix(codes, feature(&(address, code)));
        }
        part(Part::Code, codes);
        if self.balances {
            // An order-free sum, since accounts are kept in insertion order.
            let mut balances = 0_u64;
            for (address, account) in &world.accounts {
                balances = balances.wrapping_add(feature(&(address, account.balance)));
            }
            part(Part::Balances, balances);
        }
        for &(address, key) in &self.slots {
            let value = world
                .accounts
                .get(&address)
                .and_then(|account| account.storage.get(&key).copied())
                .unwrap_or_default();
            part(Part::Slot(address, key), feature(&value));
        }
        for &address in &self.accounts {
            let mut storage = 0_u64;
            if let Some(account) = world.accounts.get(&address) {
                for (key, value) in account.storage.iter() {
                    storage = storage.wrapping_add(feature(&(key, value)));
                }
            }
            part(Part::Account(address), storage);
        }
    }
}

impl fmt::Display for Footprint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts: Vec<String> = Vec::new();
        if self.clock {
            parts.push(String::from("clock"));
        }
        if self.balances {
            parts.push(String::from("balances"));
        }
        parts.extend(
            self.slots
                .iter()
                .map(|&(address, key)| Part::Slot(address, key).to_string()),
        );
        parts.extend(
            self.accounts
                .iter()
                .map(|&address| Part::Account(address).to_string()),
        );
        if !self.codes.is_empty() {
            parts.push(format!("code of {}", self.codes.len()));
        }
        if parts.is_empty() {
            f.write_str("-")
        } else {
            f.write_str(&parts.join(","))
        }
    }
}

/// One part of a [`Footprint`]'s values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// The block's constants.
    Block,
    /// The timestamp and block number.
    Clock,
    /// The code of the accounts the path ran.
    Code,
    /// Every balance.
    Balances,
    Slot(Address, U256),
    /// An account's whole storage.
    Account(Address),
}

impl fmt::Display for Part {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Block => f.write_str("block"),
            Self::Clock => f.write_str("clock"),
            Self::Code => f.write_str("code"),
            Self::Balances => f.write_str("balances"),
            Self::Slot(address, key) => write!(f, "{address}:{key:#x}"),
            Self::Account(address) => write!(f, "{address}:*"),
        }
    }
}

/// Whether the word tagged `tag` may have come from an input, the sender's or the
/// calldata's, or from where the run lost track.
fn chosen(origins: &Origins, tag: Tag) -> bool {
    let mut stack = vec![tag];
    let mut seen = BTreeSet::new();
    while let Some(tag) = stack.pop() {
        if !seen.insert(tag.index()) {
            continue;
        }
        match origins.node(tag) {
            Node::Unknown | Node::Calldata(_) | Node::Caller | Node::CallValue | Node::Origin => {
                return true;
            }
            Node::Const
            | Node::This
            | Node::Timestamp
            | Node::Number
            | Node::SelfBalance
            | Node::Load { .. } => {}
            Node::Balance(inner)
            | Node::Derived(inner)
            | Node::Not(inner)
            | Node::Returned { inner, .. } => stack.push(inner),
            Node::Hash { key, base, .. } => stack.extend([key, base]),
            Node::Compare { a, b, .. } => stack.extend([a, b]),
        }
    }
    false
}

/// `key`'s hash, the same from run to run.
fn feature(key: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

/// `hash` with `next` folded in, order mattering.
fn mix(hash: u64, next: u64) -> u64 {
    feature(&(hash, next))
}

/// What the domains did in a campaign: the requests, the domains they gave, and how often
/// the calls drawn from domains and the other fresh calls succeeded.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Stats {
    pub requests: u64,
    /// Answers left untaken because the tree no longer held the state they were asked in.
    pub dropped: u64,
    pub domains: u64,
    pub drawn: u64,
    pub drawn_succeeded: u64,
    /// Drawn calls by their domain's label, `[exact, hint]`: those made, those that
    /// succeeded, and those that ran the path their domain came from.
    pub drawn_by_label: [Drawn; 2],
    pub fresh: u64,
    pub fresh_succeeded: u64,
}

/// Calls drawn from domains of one label.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct Drawn {
    pub calls: u64,
    pub succeeded: u64,
    pub on_path: u64,
}

impl Stats {
    /// Adds `other`'s counts, another worker's under `--jobs`.
    pub(super) fn add(&mut self, other: &Self) {
        self.requests += other.requests;
        self.dropped += other.dropped;
        self.domains += other.domains;
        self.drawn += other.drawn;
        self.drawn_succeeded += other.drawn_succeeded;
        for (mine, theirs) in self.drawn_by_label.iter_mut().zip(&other.drawn_by_label) {
            mine.calls += theirs.calls;
            mine.succeeded += theirs.succeeded;
            mine.on_path += theirs.on_path;
        }
        self.fresh += other.fresh;
        self.fresh_succeeded += other.fresh_succeeded;
    }

    /// Counts a call drawn from a domain, `exact` or not, that `succeeded` and ran its
    /// domain's path or not.
    pub(super) fn drawn_call(&mut self, exact: bool, succeeded: bool, on_path: bool) {
        self.drawn += 1;
        self.drawn_succeeded += u64::from(succeeded);
        if let Some(label) = self.drawn_by_label.get_mut(usize::from(!exact)) {
            label.calls += 1;
            label.succeeded += u64::from(succeeded);
            label.on_path += u64::from(on_path);
        }
    }
}

/// A request for the domains of a handler in one state, which a thread of its own can
/// answer: the state as the engine takes it, the handler's code, the hash inputs known, the
/// handler, the most value it may be sent if payable, and what the request may spend.
pub(super) struct Job {
    env: Env,
    code: Vec<u8>,
    preimages: Vec<Vec<u8>>,
    target: Address,
    function: Function,
    max_value: U256,
    budget: Budget,
    /// The arguments of the call the request was asked at, if any ([`domain::Request::args`]).
    args: Option<Vec<ArgValue<U256>>>,
    /// That call's sender and value ([`domain::Request::caller`]).
    caller: Option<(Address, U256)>,
    /// The arguments known to key storage ([`domain::Request::keyed`]).
    keyed: Vec<domain::Keyed>,
    /// What a symbolic worker's request aims at ([`domain::Request::goal`]).
    goal: Option<domain::Goal>,
}

impl Job {
    /// A request for `function` at `target` in `world` and `block`.
    pub(super) fn new(
        (world, block): (&World, &Block),
        (target, function, max_value): (Address, &Function, U256),
        preimages: Vec<Vec<u8>>,
        budget: Budget,
    ) -> Result<Self, String> {
        let code = world
            .accounts
            .get(&target)
            .map(|account| account.code.bytes().to_vec())
            .filter(|code| !code.is_empty())
            .ok_or_else(|| format!("{target} has no code"))?;
        Ok(Self {
            env: env_of(world, block, (target, Address::ZERO, U256::ZERO)),
            code,
            preimages,
            target,
            function: function.clone(),
            max_value,
            budget,
            args: None,
            caller: None,
            keyed: Vec::new(),
            goal: None,
        })
    }

    /// The request asked at a call with `args` ([`domain::Request::args`]).
    pub(super) fn at(self, args: &[ArgValue<U256>]) -> Self {
        Self {
            args: Some(args.to_vec()),
            ..self
        }
    }

    /// The request asked from `sender` with `value` ([`domain::Request::caller`]).
    pub(super) fn from(self, sender: Address, value: U256) -> Self {
        Self {
            caller: Some((sender, value)),
            ..self
        }
    }

    /// The request with the arguments at `keyed` fixed up front ([`domain::Request::keyed`]).
    pub(super) fn keyed(self, keyed: &[domain::Keyed]) -> Self {
        Self {
            keyed: keyed.to_vec(),
            ..self
        }
    }

    /// The request aimed at `goal` ([`domain::Request::goal`]).
    pub(super) fn aimed(self, goal: domain::Goal) -> Self {
        Self {
            goal: Some(goal),
            ..self
        }
    }

    /// Its answer, from any of `senders`.
    fn run(
        &self,
        index: &Index,
        artifact: &Artifact,
        options: &Options,
        senders: &[Address],
    ) -> Result<Answer, String> {
        let request = domain::Request {
            env: &self.env,
            code: &self.code,
            preimages: &self.preimages,
            target: self.target,
            function: &self.function,
            senders,
            max_value: self.max_value,
            budget: self.budget,
            args: self.args.as_deref(),
            caller: self.caller,
            keyed: &self.keyed,
            goal: self.goal.as_ref(),
        };
        domain::request(index, artifact, options, &request).map_err(|error| error.to_string())
    }
}

/// A request's answer as the helper sends it back, and how long it took.
pub(super) struct Done {
    answer: Result<Answer, String>,
    took: Duration,
}

/// The thread that answers a campaign's requests, one at a time, as Echidna's constraint
/// discovery worker does, so the campaign waits for the engine only when told to
/// ([`super::Domains::wait`]). It has its own copy of the build and isn't joined: a campaign
/// that ends during a request leaves it to finish alone.
pub(super) struct Helper {
    jobs: Sender<Job>,
    done: Receiver<Done>,
}

impl Helper {
    /// A helper for `artifact`'s campaign under `options`, its requests from `senders`.
    pub(super) fn spawn(
        index: &Index,
        artifact: &Artifact,
        options: &Options,
        senders: &[Address],
    ) -> Self {
        let (index, artifact) = (index.clone(), artifact.clone());
        let (options, senders) = (options.clone(), senders.to_vec());
        let (jobs, inbox) = mpsc::channel::<Job>();
        let (reply, done) = mpsc::channel();
        // Named, so a profile tells its time from the campaign's.
        let spawned = thread::Builder::new()
            .name("domains".into())
            .spawn(move || {
                for job in inbox {
                    let started = Instant::now();
                    let answer = job.run(&index, &artifact, &options, &senders);
                    // A campaign that is gone has no use for it.
                    if reply
                        .send(Done {
                            answer,
                            took: started.elapsed(),
                        })
                        .is_err()
                    {
                        break;
                    }
                }
            });
        if let Err(error) = spawned {
            diagnose::event("domains-error", &[&"the helper thread", &error]);
        }
        Self { jobs, done }
    }

    /// Hands `job` to the thread; whether it took it.
    pub(super) fn send(&self, job: Job) -> bool {
        self.jobs.send(job).is_ok()
    }

    /// The pending request's answer if it is in, or once it is when `wait`; `Ok(None)` if
    /// not in yet, `Err(Gone)` if the thread is gone (the engine panicked), so the campaign
    /// stops waiting on it.
    pub(super) fn take(&self, wait: bool) -> Result<Option<Done>, Gone> {
        if wait {
            return self.done.recv().map(Some).map_err(|_| Gone);
        }
        match self.done.try_recv() {
            Ok(done) => Ok(Some(done)),
            Err(mpsc::TryRecvError::Empty) => Ok(None),
            Err(mpsc::TryRecvError::Disconnected) => Err(Gone),
        }
    }
}

/// The helper thread ended without an answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Gone;

/// Sends the helper a request for the domains of `target` (callee `at`) in `world` and
/// `block`, asked at a call of it with `args` from `caller`, its sender and value. Whether it
/// went: a handler with no code gets none, an empty answer.
pub(super) fn send(
    helper: &Helper,
    (world, block): (&World, &Block),
    (at, target, max_value, args): (usize, &Target<'_>, U256, &[ArgValue<U256>]),
    caller: (Address, U256),
    preimages: Vec<Vec<u8>>,
    budget: Budget,
    book: &mut Book,
) -> bool {
    book.stats.requests += 1;
    if diagnose::enabled() {
        diagnose::event("domains-ask", &[&target.name(), &book.stats.requests]);
        diagnose::flush();
    }
    let sent = Job::new(
        (world, block),
        (target.address, target.function, max_value),
        preimages,
        budget,
    )
    .map_err(|error| diagnose::event("domains-error", &[&target.name(), &error]))
    .is_ok_and(|job| helper.send(job.at(args).from(caller.0, caller.1).keyed(book.keyed(at))));
    if !sent {
        book.answered(at, 0, false);
    } else if runner::coverage::enabled()
        && let Some(key) = handler(world, target)
    {
        book.stages.asked.entry(key).or_default().sent += 1;
    }
    sent
}

/// The inputs of the call that answers a symbolic worker's request (`descent`) for `target`
/// (callee `at`): a gap's, if `gap`, or a novel path's, or the new-state fallback's, if any.
pub(super) fn witness(
    done: Done,
    (at, target): (usize, &Target<'_>),
    gap: bool,
    stats: &mut descent::Stats,
) -> Option<Witness> {
    stats.busy += done.took;
    match done.answer {
        Ok(answer) => {
            let ending = answer.ending();
            stats.ended(at, gap, Some(ending));
            let spent = answer.spent;
            let cut = answer.cut.unwrap_or_default();
            let fallback = answer.fallback;
            let witness = answer.found.into_iter().next().map(|found| found.witness);
            if witness.is_some() {
                if fallback {
                    stats.fallback += 1;
                } else {
                    stats.novel += 1;
                }
            }
            diagnose::event(
                "symbolic-done",
                &[
                    &target.name(),
                    &witness.is_some(),
                    &fallback,
                    &done.took.as_millis(),
                    &spent.paths,
                    &spent.machines,
                    &spent.stuck,
                    &spent.returned,
                    &cut,
                    &format_args!("{ending:?}"),
                ],
            );
            witness
        }
        Err(error) => {
            stats.errors += 1;
            stats.ended(at, gap, None);
            diagnose::event("symbolic-error", &[&target.name(), &error]);
            None
        }
    }
}

/// Adds to `book` the domains of `done`, the answer for `target` (callee `at`) in the loaded
/// state of `tree`, the one it was asked in, whose witness, rerun, succeeds: each with its
/// path's pieces and its footprint (design, 3d). A witness that fails is a modelling bug,
/// left out and logged. Returns the interpreter, back in the loaded state, and how many
/// domains it added.
pub(super) fn absorb<'a>(
    mut interp: Interp<'a, Trace>,
    (tree, coverage): (&Tree, &mut Coverage),
    done: Done,
    (at, target): (usize, &Target<'_>),
    book: &mut Book,
) -> (Interp<'a, Trace>, usize) {
    let answer = match done.answer {
        Ok(answer) => answer,
        Err(error) => {
            diagnose::event("domains-error", &[&target.name(), &error]);
            if let Some(empty) = book.empty.get_mut(at) {
                *empty += 1;
            }
            return (interp, 0);
        }
    };
    let call = |found: &Found| Call {
        sender: found.witness.sender,
        value: found.witness.value,
        delay: (U256::ZERO, U256::ZERO),
        to: Some(target.address),
        calldata: calldata(target, &found.witness.args),
        reverts: false,
    };
    book.learn_keyed(at, &answer.keyed);
    let (spent, cut, exhausted) = (answer.spent, answer.cut, answer.exhausted);
    let returned = answer.found.len();
    let staging = runner::coverage::enabled();
    let key = handler(&interp.world, target);
    let mut complete = answer.complete;
    let replayed = Instant::now();
    let mut kept = Vec::new();
    for found in answer.found {
        interp.rec.clear();
        let outcome = replay::run_call(&mut interp, &call(&found));
        let features = outcome
            .as_ref()
            .is_ok_and(replay::succeeded)
            .then(|| coverage.path_features(&interp.world, &interp.rec));
        if staging && features.is_some() {
            book.stages
                .witnessed
                .extend(coverage.paths_run(&interp.world, &interp.rec));
        }
        complete &= features.is_some();
        tree.discard(&mut interp);
        match features {
            Some(features) => kept.push((found, features)),
            None => diagnose::event(
                "domains-witness-fails",
                &[&target.name(), &format!("{:?}", found.witness)],
            ),
        }
    }
    let replay = replayed.elapsed();
    let footprinted = Instant::now();
    let (mut rerun, trace) = interp.with_recorder(Origins::new());
    let mut footprints = Vec::new();
    for (found, _) in &kept {
        rerun.rec = Origins::new();
        let _ = replay::run_call(&mut rerun, &call(found));
        tree.discard(&mut rerun);
        footprints.push(Footprint::of(&rerun.rec));
    }
    let (interp, _) = rerun.with_recorder(trace);
    let footprinting = footprinted.elapsed();
    if staging
        && complete
        && let Some(key) = key
    {
        book.stages.asked.entry(key).or_default().complete += 1;
    }
    let added = kept.len();
    book.stats.domains += added as u64;
    book.settle(at, &interp.world, (returned, complete), (added, exhausted));
    let request = book.stats.requests;
    for ((found, features), footprint) in kept.into_iter().zip(footprints) {
        if diagnose::enabled() {
            diagnose::event(
                "domains-found",
                &[
                    &target.name(),
                    &request,
                    &match &found.label {
                        Label::Exact => String::from("exact"),
                        Label::Hint(why) => format!("hint: {why}"),
                    },
                    &found
                        .leaves
                        .iter()
                        .map(|pieces| shown(pieces))
                        .collect::<Vec<_>>()
                        .join(" "),
                    &shown(&found.sender),
                    &shown(&found.value),
                    &footprint,
                ],
            );
        }
        let values = footprint.values(&interp.world, &interp.block);
        let parts = if diagnose::enabled() {
            footprint.parts(&interp.world, &interp.block)
        } else {
            Vec::new()
        };
        book.add(at, footprint, (values, parts), found, features);
    }
    let ms = |duration: std::time::Duration| duration.as_millis();
    progress::fuzz_note(Note::Domains, || {
        let cut = cut
            .as_deref()
            .map_or_else(String::new, |why| format!(", cut by {why}"));
        format!(
            "domains: {} answered in {} ms: {added} added of {returned} paths{cut}",
            target.name(),
            ms(done.took)
        )
    });
    diagnose::event(
        "domains-request",
        &[
            &target.name(),
            &request,
            &ms(done.took),
            &ms(spent.explore),
            &ms(spent.solve),
            &ms(replay),
            &ms(footprinting),
            &spent.machines,
            &spent.paths,
            &spent.returned,
            &spent.stuck,
            &spent.late,
            &spent.queries,
            &format!(
                "{}/{}/{}",
                spent.branch_exact, spent.branch_left, spent.branch_undecided
            ),
            &spent.sides,
            &returned,
            &added,
            &cut.as_deref().unwrap_or("-"),
            &ms(spent.witness),
            &ms(spent.bounds),
            &ms(spent.exact),
            &spent.fixed,
        ],
    );
    (interp, added)
}

/// The domains a campaign has learned, by callee, grouped by footprint: one lookup per group
/// hashes the footprint's values in the loaded state, and an entry with that hash holds
/// there (design, 4).
pub(super) struct Book {
    groups: Vec<Vec<Group>>,
    pub(super) stats: Stats,
    /// By callee, the requests in a row that found no domain.
    empty: Vec<u32>,
    /// By callee, the arguments its requests found a storage key made of, by index.
    keyed: Vec<Vec<domain::Keyed>>,
    /// Callees and the storages (by [`storage_key`]) where a complete exploration found no
    /// input that succeeds: asked again only from another storage.
    refuted: BTreeSet<(usize, u64)>,
    /// By callee, how its lookups went, kept under `--diagnose`.
    lookups: Vec<Lookups>,
    /// What the requests showed of the handlers' paths, kept under `--coverage`.
    pub(super) stages: Stages,
}

/// What the requests showed of the paths of the handlers asked about, for `paths.json`
/// (input-domains design, section 13).
#[derive(Debug, Default)]
pub(super) struct Stages {
    /// The ids a witness's replay ran, as `(code, function, id)` in
    /// [`Coverage::frontier`]'s numbering.
    pub(super) witnessed: BTreeSet<(u32, u32, u64)>,
    /// By handler, its code's hash and selector: the requests sent, and those whose answer
    /// came back complete with every witness replaying. A handler whose every request did
    /// has no input from any state asked that runs an exit no witness ran.
    pub(super) asked: BTreeMap<(B256, [u8; 4]), Asked>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Asked {
    pub(super) sent: u32,
    pub(super) complete: u32,
}

/// The key [`Stages::asked`] has `target` under in `world`, if its account has code.
fn handler(world: &World, target: &Target<'_>) -> Option<(B256, [u8; 4])> {
    let account = world.accounts.get(&target.address)?;
    Some((account.code.hash(), real_selector(target.function)))
}

/// How one callee's lookups went: tries, those a domain held for, those that found no group
/// (a footprint never met) and those whose groups' values all moved, then how a miss went
/// on: asked, or not while another request was pending or for the empty answers before.
/// And which
/// parts moved, counted against the nearest entry of each group.
#[derive(Default)]
struct Lookups {
    tries: u64,
    hits: u64,
    unmet: u64,
    moved: u64,
    asked: u64,
    pending: u64,
    empty_capped: u64,
    parts: BTreeMap<Part, u64>,
}

/// The undirected fresh calls of a callee [`Stalls`] looks back on.
const WINDOW: u32 = 32;

/// How many of the last [`WINDOW`] must have reverted for a callee to count as stalled: half,
/// where a harness writer would clamp the handler by hand. On Aave v4, asking for and drawing
/// from every handler's domains from its first call cost a quarter of the calls and a tenth of
/// the paths at 600 s, for handlers the fuzzer already passed; at 30 of 32 almost no handler
/// stalled (2 of 43 on Aave), while `borrow` reverts 77% of its calls. At half, Centrifuge
/// (8 workers, 300 s, seeds 1-3) failed 11 checks a run against 8-11 without domains, 3
/// that run never failed, for 7% fewer calls; Aave was unchanged.
const STALLED: u32 = 16;

/// By callee, whether each of its last [`WINDOW`] undirected fresh calls reverted, one bit
/// each and the newest lowest, and how many it has had, up to the window. Domains are asked
/// for and drawn from only for a stalled callee, so a campaign runs as without them until
/// the fuzzer stops getting past a guard. Calls drawn from a domain aren't counted: the
/// window measures the fuzzer's own values, which keep being tried beside the drawn ones.
pub(super) struct Stalls {
    reverted: Vec<u32>,
    seen: Vec<u32>,
}

impl Stalls {
    pub(super) fn new(callees: usize) -> Self {
        Self {
            reverted: vec![0; callees],
            seen: vec![0; callees],
        }
    }

    /// Counts an undirected fresh call of callee `at`, `reverted` or not.
    pub(super) fn record(&mut self, at: usize, reverted: bool) {
        if let (Some(bits), Some(seen)) = (self.reverted.get_mut(at), self.seen.get_mut(at)) {
            *bits = (*bits << 1) | u32::from(reverted);
            *seen = (*seen + 1).min(WINDOW);
        }
    }

    /// Whether at least [`STALLED`] of callee `at`'s last [`WINDOW`] undirected fresh calls
    /// reverted.
    pub(super) fn stalled(&self, at: usize) -> bool {
        self.seen.get(at) == Some(&WINDOW)
            && self
                .reverted
                .get(at)
                .is_some_and(|bits| bits.count_ones() >= STALLED)
    }
}

/// The requests in a row a callee may answer with no domain before it is asked no more: one
/// that never succeeds from the states the campaign reaches, or the engine can't follow. One
/// that used its whole budget of paths or machines ends the asking at once: it is the
/// costliest kind.
const MAX_EMPTY: u32 = 3;

/// Whether a function gets domains: one that changes state and takes an argument. A view
/// function changes nothing a later call reads, and one without arguments has none to
/// draw.
pub(super) fn eligible(function: &Function) -> bool {
    let changes = match function.state_mutability {
        StateMutability::Pure | StateMutability::View => false,
        StateMutability::NonPayable | StateMutability::Payable => true,
    };
    changes && !function.inputs.is_empty()
}

/// Why a callee isn't asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Refusal {
    /// Another request is pending: the helper answers one at a time.
    Pending,
    /// Its answers have been empty too often.
    Empty,
}

#[derive(Clone)]
struct Group {
    footprint: Footprint,
    entries: Vec<Entry>,
}

/// A domain, the hash of its footprint's values where it came from, and the pieces of the
/// path it is for as [`Coverage::hits`] counts them.
#[derive(Clone)]
pub(super) struct Entry {
    values: u64,
    /// Under `--diagnose`, the parts `values` folds.
    parts: Vec<(Part, u64)>,
    /// Whether its footprint holds the clock.
    clock: bool,
    pub(super) found: Found,
    pub(super) features: Vec<u64>,
}

impl Entry {
    /// The wait, `delay` drawn, of a call drawn from the domain: none if its footprint holds
    /// the clock, which a wait would move out from under it.
    pub(super) fn delay(&self, delay: (U256, U256)) -> (U256, U256) {
        if self.clock {
            (U256::ZERO, U256::ZERO)
        } else {
            delay
        }
    }
}

/// Every callee's domains, as the lead shares them with the other workers under `--jobs`:
/// a domain's footprint names accounts and slots, which every worker's deployment shares.
#[derive(Clone, Default)]
pub(super) struct Shelf(Vec<Vec<Group>>);

impl Book {
    pub(super) fn new(callees: usize) -> Self {
        Self {
            groups: (0..callees).map(|_| Vec::new()).collect(),
            stats: Stats::default(),
            empty: vec![0; callees],
            keyed: vec![Vec::new(); callees],
            refuted: BTreeSet::new(),
            lookups: (0..callees).map(|_| Lookups::default()).collect(),
            stages: Stages::default(),
        }
    }

    /// Its domains, for the other workers to [`Book::stock`].
    pub(super) fn shelf(&self) -> Shelf {
        Shelf(self.groups.clone())
    }

    /// Takes the lead's domains in `shelf` as its own: a worker that doesn't ask has none.
    pub(super) fn stock(&mut self, shelf: Shelf) {
        self.groups = shelf.0;
    }

    /// Whether callee `at` may be asked for domains in `world`, another request `pending` or
    /// not: not where a request from the same storage found no input that succeeds.
    pub(super) fn may_ask(&self, at: usize, pending: bool, world: &World) -> bool {
        self.refusal(at, pending).is_none() && !self.refuted.contains(&(at, storage_key(world)))
    }

    /// Counts an answer for callee `at` asked in `world`: `returned` paths that succeeded,
    /// `complete` if nothing was left unexplored, and `added` domains, `exhausted` if a
    /// budget of paths or machines stopped it. A complete answer with no path that succeeds
    /// says a call the handler needs first is missing, not a value: only this storage is
    /// ruled out, and the empty answers that end the asking everywhere aren't counted.
    fn settle(
        &mut self,
        at: usize,
        world: &World,
        (returned, complete): (usize, bool),
        (added, exhausted): (usize, bool),
    ) {
        if complete && returned == 0 {
            self.refuted.insert((at, storage_key(world)));
        } else {
            self.answered(at, added, exhausted);
        }
    }

    fn refusal(&self, at: usize, pending: bool) -> Option<Refusal> {
        if self.empty.get(at).is_none_or(|&empty| empty >= MAX_EMPTY) {
            Some(Refusal::Empty)
        } else if pending {
            Some(Refusal::Pending)
        } else {
            None
        }
    }

    /// The domains of callee `at` that hold in `world` and `block`, and whether any group
    /// of its matched: none matching is a footprint not met before.
    pub(super) fn valid(&self, at: usize, world: &World, block: &Block) -> (Vec<&Entry>, bool) {
        let mut valid = Vec::new();
        let mut matched = false;
        for group in self.groups.get(at).into_iter().flatten() {
            let values = group.footprint.values(world, block);
            let before = valid.len();
            valid.extend(group.entries.iter().filter(|entry| entry.values == values));
            matched |= valid.len() > before;
        }
        (valid, matched)
    }

    /// Counts an answer for callee `at` that added `added` domains, `exhausted` if a budget
    /// of paths or machines stopped its exploration.
    fn answered(&mut self, at: usize, added: usize, exhausted: bool) {
        if let Some(empty) = self.empty.get_mut(at) {
            *empty = match (added, exhausted) {
                (0, true) => MAX_EMPTY,
                (0, false) => *empty + 1,
                _ => 0,
            };
        }
    }

    /// Under `--diagnose`, counts a lookup of callee `at` in `world` and `block`: whether a
    /// domain `matched`, and if not whether it was `asked` for, another request `pending`
    /// or not.
    pub(super) fn note(
        &mut self,
        at: usize,
        (matched, asked, pending): (bool, bool, bool),
        world: &World,
        block: &Block,
    ) {
        let refusal = self.refusal(at, pending);
        let (Some(groups), Some(lookups)) = (self.groups.get(at), self.lookups.get_mut(at)) else {
            return;
        };
        lookups.tries += 1;
        if matched {
            lookups.hits += 1;
            return;
        }
        if groups.is_empty() {
            lookups.unmet += 1;
        } else {
            lookups.moved += 1;
            for group in groups {
                let now = group.footprint.parts(world, block);
                let nearest = group
                    .entries
                    .iter()
                    .map(|entry| {
                        now.iter()
                            .filter(|part| !entry.parts.contains(part))
                            .map(|&(part, _)| part)
                            .collect::<Vec<_>>()
                    })
                    .min_by_key(Vec::len);
                for part in nearest.into_iter().flatten() {
                    *lookups.parts.entry(part).or_default() += 1;
                }
            }
        }
        match (asked, refusal) {
            (true, _) => lookups.asked += 1,
            (false, Some(Refusal::Pending)) => lookups.pending += 1,
            (false, Some(Refusal::Empty)) => lookups.empty_capped += 1,
            (false, None) => {}
        }
    }

    /// Under `--diagnose`, a `domains-lookups` line per callee looked up, `names` naming
    /// them: its counts and the parts that moved most often.
    pub(super) fn report(&self, names: impl Iterator<Item = String>) {
        for (name, lookups) in names.zip(&self.lookups) {
            if lookups.tries == 0 {
                continue;
            }
            let mut parts: Vec<(&Part, &u64)> = lookups.parts.iter().collect();
            parts.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
            let parts = parts
                .iter()
                .take(8)
                .map(|(part, count)| format!("{part}={count}"))
                .collect::<Vec<_>>()
                .join(",");
            diagnose::event(
                "domains-lookups",
                &[
                    &name,
                    &lookups.tries,
                    &lookups.hits,
                    &lookups.unmet,
                    &lookups.moved,
                    &lookups.asked,
                    &lookups.pending,
                    &lookups.empty_capped,
                    &if parts.is_empty() { "-" } else { &parts },
                ],
            );
        }
    }

    /// Adds the domain `found` of callee `at`, its path's `features`, with its `footprint`
    /// and that footprint's `values` where it came from; one already there for the same
    /// path and values is kept instead.
    pub(super) fn add(
        &mut self,
        at: usize,
        footprint: Footprint,
        (values, parts): (u64, Vec<(Part, u64)>),
        found: Found,
        features: Vec<u64>,
    ) {
        let Some(groups) = self.groups.get_mut(at) else {
            return;
        };
        let at = if let Some(at) = groups.iter().position(|group| group.footprint == footprint) {
            at
        } else {
            groups.push(Group {
                footprint,
                entries: Vec::new(),
            });
            groups.len() - 1
        };
        let Some(group) = groups.get_mut(at) else {
            return;
        };
        if group
            .entries
            .iter()
            .any(|entry| entry.values == values && entry.features == features)
        {
            return;
        }
        group.entries.push(Entry {
            values,
            parts,
            clock: group.footprint.clock,
            found,
            features,
        });
    }

    /// Notes that callee `at`'s request found storage keys made of the arguments `keyed`,
    /// so its later requests fix them up front. An argument known to key a mapping stays
    /// known to.
    pub(super) fn learn_keyed(&mut self, at: usize, keyed: &[domain::Keyed]) {
        let Some(known) = self.keyed.get_mut(at) else {
            return;
        };
        for &new in keyed {
            match known.iter_mut().find(|old| old.at == new.at) {
                Some(old) => {
                    if old.mapping.is_none() {
                        *old = new;
                    }
                }
                None => known.push(new),
            }
        }
        known.sort_unstable_by_key(|keyed| keyed.at);
    }

    /// The arguments callee `at`'s requests found storage keys made of.
    pub(super) fn keyed(&self, at: usize) -> &[domain::Keyed] {
        self.keyed.get(at).map_or(&[], Vec::as_slice)
    }
}

/// `pieces` as `--diagnose` shows them: `[lo,hi]`, `=v` for one value, with the known bits
/// the range doesn't imply as `&1:ONES&0:ZEROS`, joined by `|`; `*` for no box.
fn shown(pieces: &[Abs]) -> String {
    let number = |x: U256| {
        if x.bit_len() <= 64 {
            x.to_string()
        } else {
            format!("{x:#x}")
        }
    };
    if pieces.is_empty() {
        return String::from("*");
    }
    pieces
        .iter()
        .map(|piece| {
            let mut text = if piece.lo() == piece.hi() {
                format!("={}", number(piece.lo()))
            } else {
                format!("[{},{}]", number(piece.lo()), number(piece.hi()))
            };
            // The bits above the highest one where the ends differ are the range's own.
            let free = (U256::from(1) << (piece.lo() ^ piece.hi()).bit_len()) - U256::from(1);
            let (ones, zeros) = (piece.ones() & free, piece.zeros() & free);
            if ones != U256::ZERO || zeros != U256::ZERO {
                let _ = write!(text, "&1:{ones:#x}&0:{zeros:#x}");
            }
            text
        })
        .collect::<Vec<_>>()
        .join("|")
}

/// Which of `entries` to draw from: one whose path has a piece no kept call ran, else the
/// one whose rarest piece kept calls ran least, ties to the first (design, 5).
pub(super) fn pick<'e>(entries: &[&'e Entry], coverage: &Coverage) -> Option<&'e Entry> {
    entries.iter().copied().min_by_key(|entry| {
        entry
            .features
            .iter()
            .map(|&feature| coverage.hits(feature))
            .min()
            .unwrap_or(u32::MAX)
    })
}

/// Arguments drawn from `found`'s boxes. A leaf of `given`, the fuzzer's own arguments,
/// stays when it lies in its box, or has none, as Echidna leaves an argument with no bound
/// alone: the box only repairs a value its path
/// can't take, and the fuzzer's own values, small numbers and words seen, keep what they
/// reach beyond the guard, such as the end of a harness's clamp. `given` in another shape
/// than the witness's is replaced whole. Each leaf drawn lies inside its box with its known
/// bits, from an Exact box by [`inside`]'s mix; from a Hint box, its witness's value changed
/// inside the box, or a value just past it, which tests whether the box is too narrow
/// (design, 5).
pub(super) fn sample(
    found: &Found,
    given: &[ArgValue<U256>],
    words: &[U256],
    rng: &mut Rng,
) -> Vec<ArgValue<U256>> {
    let exact = found.label == domain::Label::Exact;
    let mut witnessed = Vec::new();
    for arg in &found.witness.args {
        arg.map(&mut |leaf| witnessed.push(leaf));
    }
    let shape = |args: &[ArgValue<U256>]| -> Vec<ArgValue<()>> {
        args.iter().map(|arg| arg.map(&mut |_| ())).collect()
    };
    let same_shape = shape(given) == shape(&found.witness.args);
    let mut own = Vec::new();
    if same_shape {
        for arg in given {
            arg.map(&mut |leaf| own.push(leaf));
        }
    }
    let mut args = if same_shape {
        given.to_vec()
    } else {
        found.witness.args.clone()
    };
    for (leaf, (pieces, &old)) in found.leaves.iter().zip(&witnessed).enumerate() {
        if let Some(&mine) = own.get(leaf)
            && (pieces.is_empty() || pieces.iter().any(|piece| piece.contains(mine)))
        {
            continue;
        }
        let Some(piece) = pieces.get(rng.below(pieces.len().max(1))) else {
            continue;
        };
        let value = if exact {
            inside(piece, words, own.get(leaf).copied().unwrap_or(old), rng)
        } else {
            near(piece, old, rng)
        };
        args = input::set_leaf(&args, leaf, value);
    }
    args
}

/// The sender and value of a call drawn from `found` with `args`, kept as the fuzzer chose
/// them when they lie in the domain's boxes, as [`sample`] keeps its arguments. Otherwise a
/// sender of `senders` inside its box, and a value inside its box no more than `most` allows
/// that sender; with none that fits, the fuzzer's own, and the call may leave the path. A
/// value the domain ties to an argument ([`Found::value_arg`]) is that argument's, up to `most`.
pub(super) fn caller(
    found: &Found,
    (sender, value, args): (Address, U256, &[ArgValue<U256>]),
    senders: &[Address],
    most: impl Fn(Address) -> U256,
    rng: &mut Rng,
) -> (Address, U256) {
    let within = |pieces: &[Abs], word: U256| {
        pieces.is_empty() || pieces.iter().any(|piece| piece.contains(word))
    };
    let word = |address: Address| U256::from_be_bytes(address.into_word().0);
    let sender = if within(&found.sender, word(sender)) {
        sender
    } else {
        let fitting: Vec<Address> = senders
            .iter()
            .copied()
            .filter(|&other| within(&found.sender, word(other)))
            .collect();
        fitting
            .get(rng.below(fitting.len().max(1)))
            .copied()
            .unwrap_or(sender)
    };
    let most = most(sender);
    if let Some(&ArgValue::Scalar(_, tied)) = found.value_arg.and_then(|at| args.get(at)) {
        return (sender, tied.min(most));
    }
    if value <= most && within(&found.value, value) {
        return (sender, value);
    }
    let drawn = found
        .value
        .get(rng.below(found.value.len().max(1)))
        .and_then(|piece| {
            let drawn = inside(piece, &[], value, rng);
            [drawn, piece.lo()].into_iter().find(|&drawn| drawn <= most)
        });
    (sender, drawn.unwrap_or_else(|| value.min(most)))
}

/// A value of `piece`, by the Exact mix: 35% at or just inside a guard's end, or at twice a
/// low one or half a high one, where off-by-one and rounding bugs sit; 5% at either end (40%
/// when neither is a guard's); 30% a word of `words` inside it;
/// 25% `own`, the value the draw replaces, clamped into it as a harness's `between` does,
/// so a small value lands just past the bound it missed; 5% uniform. A uniform draw over a
/// box with one open end is astronomically large (on Aave a `targetHealthFactor` of about
/// 2^127), as is its type's end, so both get small shares.
fn inside(piece: &Abs, words: &[U256], own: U256, rng: &mut Rng) -> U256 {
    let (lo, hi) = (piece.lo(), piece.hi());
    let guards: Vec<bool> = [lo, hi].iter().map(|&end| !type_end(end)).collect();
    let roll = rng.below(100);
    let candidate = if roll < 35 && guards.contains(&true) {
        let from_lo = match guards.as_slice() {
            [true, true] => rng.one_in(2),
            [low, _] => *low,
            _ => true,
        };
        let step = U256::from(if rng.one_in(2) { 1 } else { rng.below(16) + 1 });
        match (from_lo, rng.below(10)) {
            (true, 0..4) => lo,
            (true, 4..8) => lo.saturating_add(step),
            (true, _) => lo.saturating_mul(U256::from(2u8)),
            (false, 0..4) => hi,
            (false, 4..8) => hi.saturating_sub(step),
            (false, _) => hi / U256::from(2u8),
        }
    } else if roll < 40 {
        if rng.one_in(2) { lo } else { hi }
    } else if roll < 70 {
        let fitting: Vec<U256> = words
            .iter()
            .copied()
            .filter(|&word| piece.contains(word))
            .collect();
        match fitting.get(rng.below(fitting.len().max(1))) {
            Some(&word) => word,
            None => clamped(piece, own),
        }
    } else if roll < 95 {
        clamped(piece, own)
    } else {
        uniform(piece, rng)
    };
    fitted(piece, candidate)
}

/// A value near `old` in `piece`, or just past one of its ends, for a Hint box.
fn near(piece: &Abs, old: U256, rng: &mut Rng) -> U256 {
    let one = U256::from(1u8);
    match rng.below(10) {
        0 => piece.lo().wrapping_sub(one),
        1 => piece.hi().wrapping_add(one),
        2 | 3 => fitted(piece, uniform(piece, rng)),
        _ => {
            let step = U256::from(rng.below(16) + 1);
            let moved = if rng.one_in(2) {
                old.saturating_add(step)
            } else {
                old.saturating_sub(step)
            };
            fitted(piece, moved)
        }
    }
}

/// Whether `end` is where a type ends rather than where a guard put a bound: zero, all ones
/// of 64 bits or more (a `uint64` and wider's top), or a power of two from `2^63` (a signed
/// type's edge, raw). A narrower type's top stays a guard's: `x < 256` reads as one.
fn type_end(end: U256) -> bool {
    let top = end
        .checked_add(U256::from(1u8))
        .is_none_or(|next| next.is_power_of_two());
    end.is_zero() || (top && end.bit_len() >= 64) || (end.is_power_of_two() && end.bit_len() > 63)
}

/// `value` taken into `piece`'s range as `lo + value mod size`, before its known bits.
fn clamped(piece: &Abs, value: U256) -> U256 {
    let span = piece.hi() - piece.lo();
    match span.checked_add(U256::from(1u8)) {
        Some(size) => piece.lo() + value % size,
        None => value,
    }
}

/// A value of `piece` drawn evenly from its range, before its known bits.
fn uniform(piece: &Abs, rng: &mut Rng) -> U256 {
    let random = U256::from_limbs([
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
    ]);
    let span = piece.hi() - piece.lo();
    match span.checked_add(U256::from(1u8)) {
        Some(size) => piece.lo() + random % size,
        None => random,
    }
}

/// A value of `piece` near `value`: `value` with `piece`'s known bits if that lies in it,
/// else the nearest above or below that has them, else `piece`'s lowest.
fn fitted(piece: &Abs, value: U256) -> U256 {
    let set = (value | piece.ones()) & !piece.zeros();
    if piece.contains(set) {
        return set;
    }
    [
        at_least(value, piece.ones(), piece.zeros()),
        at_most(value, piece.ones(), piece.zeros()),
        at_least(piece.lo(), piece.ones(), piece.zeros()),
    ]
    .into_iter()
    .flatten()
    .find(|&candidate| piece.contains(candidate))
    .unwrap_or_else(|| piece.lo())
}

/// The least value from `floor` up with the bits `ones` set and `zeros` clear: `floor`'s
/// bits above the lowest place it can be raised at, a one there, then only `ones`.
fn at_least(floor: U256, ones: U256, zeros: U256) -> Option<U256> {
    if floor & ones == ones && floor & zeros == U256::ZERO {
        return Some(floor);
    }
    for place in 0..256 {
        let bit: U256 = U256::from(1u8) << place;
        let above = if place == 255 {
            U256::ZERO
        } else {
            !((bit << 1_usize) - U256::from(1u8))
        };
        let prefix = floor & above;
        if floor & bit != U256::ZERO
            || zeros & bit != U256::ZERO
            || prefix & zeros != U256::ZERO
            || prefix & ones != ones & above
        {
            continue;
        }
        return Some(prefix | bit | (ones & (bit - U256::from(1u8))));
    }
    None
}

/// The greatest value up to `ceiling` with the bits `ones` set and `zeros` clear:
/// [`at_least`] of the complements.
fn at_most(ceiling: U256, ones: U256, zeros: U256) -> Option<U256> {
    at_least(!ceiling, zeros, ones).map(|value| !value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ouroboros_concrete::{Account, Code};
    use ouroboros_evm::Hardfork;
    use ouroboros_expr::Width;
    use std::rc::Rc;

    const A: Address = Address::repeat_byte(0xaa);
    const B: Address = Address::repeat_byte(0xbb);

    /// Two accounts with code, `A` holding slots 1 and 2 and `B` slot 1.
    fn world() -> World {
        let mut world = World::default();
        for (address, slots) in [(A, &[1_u64, 2][..]), (B, &[1][..])] {
            let mut account = Account::with_code(Rc::new(Code::new(&[0x00], Hardfork::Osaka)));
            for &slot in slots {
                account.storage.insert(U256::from(slot), U256::from(7));
            }
            world.accounts.insert(address, account);
        }
        world
    }

    /// Whether changing `world` with `change` changes what `footprint` hashes.
    fn moved(footprint: &Footprint, change: impl FnOnce(&mut World, &mut Block)) -> bool {
        !moved_parts(footprint, change).is_empty()
    }

    /// The parts of `footprint` that `change` moves, checked against its values.
    fn moved_parts(
        footprint: &Footprint,
        change: impl FnOnce(&mut World, &mut Block),
    ) -> Vec<Part> {
        let (mut world, mut block) = (world(), Block::default());
        let (values, parts) = (
            footprint.values(&world, &block),
            footprint.parts(&world, &block),
        );
        change(&mut world, &mut block);
        let moved: Vec<Part> = footprint
            .parts(&world, &block)
            .into_iter()
            .filter(|part| !parts.contains(part))
            .map(|(part, _)| part)
            .collect();
        assert_eq!(
            footprint.values(&world, &block) != values,
            !moved.is_empty()
        );
        moved
    }

    fn set(world: &mut World, address: Address, slot: u64, value: u64) {
        if let Some(account) = world.accounts.get_mut(&address) {
            account.storage.insert(U256::from(slot), U256::from(value));
        }
    }

    #[test]
    fn a_footprint_moves_with_what_it_reads_and_nothing_else() {
        let slot = Footprint {
            slots: BTreeSet::from([(A, U256::from(1))]),
            ..Footprint::default()
        };
        assert!(moved(&slot, |world, _| set(world, A, 1, 8)));
        assert!(!moved(&slot, |world, _| set(world, A, 2, 8)));
        assert!(!moved(&slot, |world, _| set(world, B, 1, 8)));
        // A slot read but never written is zero, and moves once written.
        let unset = Footprint {
            slots: BTreeSet::from([(A, U256::from(9))]),
            ..Footprint::default()
        };
        assert!(moved(&unset, |world, _| set(world, A, 9, 1)));
        let account = Footprint {
            accounts: BTreeSet::from([A]),
            ..Footprint::default()
        };
        assert!(moved(&account, |world, _| set(world, A, 2, 8)));
        assert!(moved(&account, |world, _| set(world, A, 50, 1)));
        assert!(!moved(&account, |world, _| set(world, B, 1, 8)));
        let balance = |world: &mut World, _: &mut Block| {
            if let Some(account) = world.accounts.get_mut(&B) {
                account.balance = U256::from(1);
            }
        };
        assert!(!moved(&slot, balance));
        let balances = Footprint {
            balances: true,
            ..Footprint::default()
        };
        assert!(moved(&balances, balance));
        let wait = |_: &mut World, block: &mut Block| block.timestamp = U256::from(100);
        assert!(!moved(&slot, wait));
        let clock = Footprint {
            clock: true,
            ..Footprint::default()
        };
        assert!(moved(&clock, wait));
        // The code of an account the path ran counts; code deployed elsewhere, as a handler
        // that deploys a contract does on every call, doesn't.
        let ran = Footprint {
            codes: BTreeSet::from([B]),
            ..Footprint::default()
        };
        let recode = |at: Address| {
            move |world: &mut World, _: &mut Block| {
                let code = Rc::new(Code::new(&[0x01], Hardfork::Osaka));
                match world.accounts.get_mut(&at) {
                    Some(account) => account.code = code,
                    None => {
                        world.accounts.insert(at, Account::with_code(code));
                    }
                }
            }
        };
        assert_eq!(moved_parts(&ran, recode(B)), [Part::Code]);
        assert!(!moved(&ran, recode(A)));
        assert!(!moved(&ran, recode(Address::repeat_byte(0xcc))));
        // Code deployed where the path ran an empty account moves it.
        let empty_ran = Footprint {
            codes: BTreeSet::from([Address::repeat_byte(0xcc)]),
            ..Footprint::default()
        };
        assert!(moved(&empty_ran, recode(Address::repeat_byte(0xcc))));
        // The block's constants count for every footprint.
        let empty = Footprint::default();
        assert!(moved(&empty, |_, block| block.chain_id = U256::from(5)));
        // `--diagnose` names the part that moved.
        let both = Footprint {
            slots: BTreeSet::from([(A, U256::from(1))]),
            accounts: BTreeSet::from([B]),
            clock: true,
            ..Footprint::default()
        };
        assert_eq!(
            moved_parts(&both, |world, _| set(world, A, 1, 8)),
            [Part::Slot(A, U256::from(1))]
        );
        assert_eq!(
            moved_parts(&both, |world, _| set(world, B, 7, 8)),
            [Part::Account(B)]
        );
        assert_eq!(moved_parts(&both, wait), [Part::Clock]);
        assert_eq!(both.to_string(), format!("clock,{A}:0x1,{B}:*"));
    }

    #[test]
    fn requests_wait_for_the_pending_one_and_stop_after_costly_empty_answers() {
        let mut book = Book::new(2);
        let world = world();
        assert!(
            book.may_ask(0, false, &world),
            "the first request goes at once"
        );
        assert_eq!(book.refusal(0, true), Some(Refusal::Pending));
        // Empty answers in a row end the asking; one with a domain starts the count over.
        for _ in 0..MAX_EMPTY - 1 {
            book.answered(0, 0, false);
        }
        book.answered(0, 1, false);
        book.answered(0, 0, false);
        assert!(book.may_ask(0, false, &world));
        for _ in 0..MAX_EMPTY - 1 {
            book.answered(0, 0, false);
        }
        assert_eq!(book.refusal(0, false), Some(Refusal::Empty));
        // One empty answer whose budget stopped its exploration ends it at once.
        book.answered(1, 0, true);
        assert_eq!(book.refusal(1, false), Some(Refusal::Empty));
        assert_eq!(
            book.refusal(2, false),
            Some(Refusal::Empty),
            "no such callee"
        );
    }

    /// A complete exploration that found no input succeeding rules out its storage only: a
    /// storage the campaign reaches later, with the call the handler needed made, is asked
    /// again, and the empty answers that end the asking everywhere aren't counted.
    #[test]
    fn a_handler_no_input_passes_is_asked_again_from_another_storage() {
        let mut book = Book::new(1);
        let mut world = world();
        for _ in 0..MAX_EMPTY {
            book.settle(0, &world, (0, true), (0, false));
        }
        assert!(!book.may_ask(0, false, &world), "the same storage");
        set(&mut world, A, 3, 1);
        assert!(book.may_ask(0, false, &world), "a slot written since");
        assert_eq!(book.refusal(0, false), None);
        // An empty answer the exploration didn't finish counts as before.
        for _ in 0..MAX_EMPTY {
            book.settle(0, &world, (0, false), (0, false));
        }
        assert_eq!(book.refusal(0, false), Some(Refusal::Empty));
    }

    #[test]
    fn only_functions_that_change_state_and_take_arguments_get_domains() {
        let function = |signature: &str, mutability| Function {
            state_mutability: mutability,
            ..Function::parse(signature).unwrap()
        };
        assert!(eligible(&function(
            "f(uint256)",
            StateMutability::NonPayable
        )));
        assert!(eligible(&function("f(uint256)", StateMutability::Payable)));
        assert!(!eligible(&function("f(uint256)", StateMutability::View)));
        assert!(!eligible(&function("f(uint256)", StateMutability::Pure)));
        assert!(!eligible(&function("f()", StateMutability::NonPayable)));
    }

    #[test]
    fn drawn_calls_are_counted_by_their_domain_label_and_whether_they_ran_its_path() {
        let mut stats = Stats::default();
        stats.drawn_call(true, true, true);
        stats.drawn_call(true, true, false);
        stats.drawn_call(false, false, false);
        stats.drawn_call(false, true, true);
        stats.drawn_call(false, true, false);
        assert_eq!((stats.drawn, stats.drawn_succeeded), (5, 4));
        let [exact, hint] = stats.drawn_by_label;
        assert_eq!(
            exact,
            Drawn {
                calls: 2,
                succeeded: 2,
                on_path: 1
            }
        );
        assert_eq!(
            hint,
            Drawn {
                calls: 3,
                succeeded: 2,
                on_path: 1
            }
        );
    }

    #[test]
    fn pieces_show_as_ranges_values_and_known_bits() {
        let range =
            |lo: u64, hi: u64| Abs::range(U256::from(lo), U256::from(hi), Width::WORD).unwrap();
        assert_eq!(shown(&[]), "*");
        assert_eq!(shown(&[range(10, 19), range(30, 30)]), "[10,19]|=30");
        assert_eq!(
            shown(&[Abs::range(U256::ZERO, U256::MAX, Width::WORD).unwrap()]),
            format!("[0,{:#x}]", U256::MAX)
        );
        let odd = Abs::bits(U256::from(1), U256::ZERO, Width::WORD).unwrap();
        assert_eq!(shown(&[odd]), format!("[1,{:#x}]&1:0x1&0:0x0", U256::MAX));
        // Bits that only restate the range aren't shown.
        let low = Abs::range(U256::ZERO, U256::from(4), Width::WORD).unwrap();
        assert_eq!(shown(&[low]), "[0,4]");
    }

    #[test]
    fn a_domain_on_the_clock_draws_calls_that_dont_wait() {
        let entry = |clock| Entry {
            values: 0,
            parts: Vec::new(),
            clock,
            found: one_leaf(Vec::new(), domain::Label::Exact),
            features: Vec::new(),
        };
        let wait = (U256::from(60), U256::from(5));
        assert_eq!(entry(true).delay(wait), (U256::ZERO, U256::ZERO));
        assert_eq!(entry(false).delay(wait), wait);
    }

    /// A domain of one leaf, in `pieces`, labelled `label`, witnessed at 10.
    fn one_leaf(pieces: Vec<Abs>, label: domain::Label) -> Found {
        let byte = ouroboros_evm::abi::Scalar::Uint(ouroboros_expr::Width::WORD);
        Found {
            leaves: vec![pieces],
            sender: Vec::new(),
            value: Vec::new(),
            label,
            witness: domain::Witness {
                args: vec![ArgValue::Scalar(byte, U256::from(10))],
                sender: A,
                value: U256::ZERO,
            },
            value_arg: None,
        }
    }

    fn leaf(args: &[ArgValue<U256>]) -> U256 {
        let mut out = U256::ZERO;
        for arg in args {
            arg.map(&mut |leaf| out = leaf);
        }
        out
    }

    /// An Exact box's samples lie in it, its known bits set, its ends among them, and a
    /// dictionary word inside it too; a Hint box's also step just past it.
    #[test]
    fn samples_of_an_exact_box_stay_in_it_and_a_hints_probe_its_ends() {
        let width = ouroboros_expr::Width::WORD;
        let (lo, hi) = (U256::from(1000), U256::from(5000));
        let piece = Abs::range(lo, hi, width)
            .and_then(|range| range.meet(Abs::bits(U256::from(1), U256::from(2), width)?))
            .unwrap();
        let other = Abs::range(U256::from(9000), U256::from(9001), width).unwrap();
        let word = U256::from(3333);
        let exact = one_leaf(vec![piece, other], domain::Label::Exact);
        let mut rng = Rng::new(1);
        let drawn: Vec<U256> = (0..2000)
            .map(|_| leaf(&sample(&exact, &[], &[word, U256::from(7)], &mut rng)))
            .collect();
        assert!(
            drawn
                .iter()
                .all(|&value| piece.contains(value) || other.contains(value)),
            "{drawn:?}"
        );
        // The box's ends are its least and greatest values that are 1 mod 4.
        let (low, high) = (U256::from(1001), U256::from(4997));
        assert_eq!(fitted(&piece, piece.lo()), low);
        assert_eq!(fitted(&piece, piece.hi()), high);
        assert_eq!(fitted(&piece, U256::from(4999)), high);
        assert!(
            drawn.iter().filter(|&&value| value == word).count() > 100,
            "the dictionary word is drawn as often as the others"
        );
        for expected in [low, high, word, U256::from(9000), U256::from(9001)] {
            assert!(drawn.contains(&expected), "{expected} never drawn");
        }
        let hint = one_leaf(vec![piece], domain::Label::Hint(String::new()));
        let drawn: Vec<U256> = (0..2000)
            .map(|_| leaf(&sample(&hint, &[], &[], &mut rng)))
            .collect();
        assert!(drawn.contains(&(piece.lo() - U256::from(1))), "{drawn:?}");
        assert!(drawn.contains(&(piece.hi() + U256::from(1))), "{drawn:?}");
        assert!(
            drawn
                .iter()
                .any(|&value| piece.contains(value) && value != low)
        );
    }

    /// The fuzzer's own value stays when it lies in its box or the box is unbounded; one
    /// outside is drawn again inside, whatever the label.
    #[test]
    fn a_value_the_box_holds_stays_and_one_outside_is_drawn_inside() {
        let width = ouroboros_expr::Width::WORD;
        let piece = Abs::range(U256::from(1000), U256::from(5000), width).unwrap();
        let given = |value: u64| {
            [ArgValue::Scalar(
                ouroboros_evm::abi::Scalar::Uint(width),
                U256::from(value),
            )]
        };
        let mut rng = Rng::new(1);
        for label in [domain::Label::Exact, domain::Label::Hint(String::new())] {
            let boxed = one_leaf(vec![piece], label.clone());
            let open = one_leaf(Vec::new(), label);
            for _ in 0..200 {
                assert_eq!(
                    leaf(&sample(&boxed, &given(1234), &[], &mut rng)),
                    U256::from(1234)
                );
                assert_eq!(
                    leaf(&sample(&open, &given(3), &[], &mut rng)),
                    U256::from(3)
                );
                let drawn = leaf(&sample(&boxed, &given(3), &[], &mut rng));
                assert!(drawn != U256::from(3), "an outside value is drawn again");
            }
        }
        let exact = one_leaf(vec![piece], domain::Label::Exact);
        for _ in 0..200 {
            let drawn = leaf(&sample(&exact, &given(3), &[], &mut rng));
            assert!(piece.contains(drawn), "{drawn}");
        }
    }

    /// A drawn call keeps its own sender and value inside the domain's boxes, and otherwise
    /// takes a sender of the box and a value of the box the sender can send.
    #[test]
    fn a_drawn_call_takes_its_sender_and_value_from_the_boxes() {
        let width = ouroboros_expr::Width::WORD;
        let word = |address: Address| U256::from_be_bytes(address.into_word().0);
        let mut found = one_leaf(Vec::new(), domain::Label::Exact);
        found.sender = vec![Abs::range(word(B), word(B), width).unwrap()];
        found.value = vec![Abs::range(U256::from(10), U256::from(20), width).unwrap()];
        let mut rng = Rng::new(1);
        let plenty = |_| U256::from(100);
        let kept = caller(&found, (B, U256::from(15), &[]), &[A, B], plenty, &mut rng);
        assert_eq!(kept, (B, U256::from(15)));
        for _ in 0..200 {
            let (sender, value) = caller(&found, (A, U256::ZERO, &[]), &[A, B], plenty, &mut rng);
            assert_eq!(sender, B);
            assert!((10..=20).contains(&value.to::<u64>()), "{value}");
        }
        // A sender that can't send the box's least value keeps what it can.
        let poor = |_| U256::from(5);
        let (_, value) = caller(&found, (A, U256::from(7), &[]), &[A, B], poor, &mut rng);
        assert_eq!(value, U256::from(5));
        // No sender in the box: the fuzzer's own stays.
        let (sender, _) = caller(&found, (A, U256::ZERO, &[]), &[A], plenty, &mut rng);
        assert_eq!(sender, A);
        // Open boxes keep both.
        let open = one_leaf(Vec::new(), domain::Label::Exact);
        let kept = caller(&open, (A, U256::from(3), &[]), &[A, B], plenty, &mut rng);
        assert_eq!(kept, (A, U256::from(3)));
    }

    /// The arguments a callee's requests found storage keys made of add up, by index and
    /// once each, apart from other callees': one found keying a mapping stays so.
    #[test]
    fn a_book_remembers_each_callees_keyed_arguments() {
        let keyed = |at, mapping: Option<u8>| domain::Keyed {
            at,
            mapping: mapping.map(|slot| (A, U256::from(slot))),
        };
        let mut book = Book::new(2);
        assert_eq!(book.keyed(0), []);
        book.learn_keyed(0, &[keyed(2, Some(5))]);
        book.learn_keyed(0, &[keyed(0, None), keyed(2, None)]);
        book.learn_keyed(0, &[keyed(0, Some(7))]);
        book.learn_keyed(1, &[]);
        assert_eq!(book.keyed(0), [keyed(0, Some(7)), keyed(2, Some(5))]);
        assert_eq!(book.keyed(1), []);
        assert_eq!(book.keyed(5), []);
    }

    /// A domain whose value is tied to an argument sends that argument's value, up to what
    /// the sender holds, whatever the fuzzer's own value or the value's box.
    #[test]
    fn a_drawn_call_sends_the_argument_its_value_is_tied_to() {
        let width = ouroboros_expr::Width::WORD;
        let mut found = one_leaf(Vec::new(), domain::Label::Exact);
        found.value = vec![Abs::range(U256::from(10), U256::from(20), width).unwrap()];
        found.value_arg = Some(0);
        let mut rng = Rng::new(1);
        let word = ouroboros_evm::abi::Scalar::Uint(width);
        let args = [ArgValue::Scalar(word, U256::from(12))];
        let plenty = |_| U256::from(100);
        let drawn = caller(&found, (A, U256::from(15), &args), &[A], plenty, &mut rng);
        assert_eq!(drawn, (A, U256::from(12)));
        let poor = |_| U256::from(5);
        let drawn = caller(&found, (A, U256::from(15), &args), &[A], poor, &mut rng);
        assert_eq!(drawn, (A, U256::from(5)));
    }

    /// A value below an open-ended Exact box is clamped to just past its bound, as a
    /// harness's `between` does; the guard's end and the values just inside it are drawn
    /// often, and few draws are astronomically large.
    #[test]
    fn a_value_below_an_open_box_lands_just_past_its_bound() {
        let width = ouroboros_expr::Width::WORD;
        let lo = U256::from(10).pow(U256::from(18));
        let hi = (U256::from(1) << 128) - U256::from(1);
        let exact = one_leaf(
            vec![Abs::range(lo, hi, width).unwrap()],
            domain::Label::Exact,
        );
        let word = ouroboros_evm::abi::Scalar::Uint(width);
        let given = vec![ArgValue::Scalar(word, U256::from(5))];
        let mut rng = Rng::new(1);
        let drawn: Vec<U256> = (0..2000)
            .map(|_| leaf(&sample(&exact, &given, &[], &mut rng)))
            .collect();
        let near = drawn
            .iter()
            .filter(|&&value| value == lo + U256::from(5))
            .count();
        let huge = drawn.iter().filter(|&&value| value > lo << 20).count();
        let at = |value: U256| drawn.iter().filter(|&&drawn| drawn == value).count();
        assert!(near > 500, "{near} of 2000 clamped");
        assert!(at(lo) > 200, "{} of 2000 at the guard's end", at(lo));
        assert!(
            at(lo + U256::from(1)) > 50,
            "{} of 2000 one past it",
            at(lo + U256::from(1))
        );
        assert!(huge < 400, "{huge} of 2000 astronomically large");
    }

    /// A callee is stalled once its window of undirected calls is full and at least half of
    /// them reverted, and stops being so once enough of them succeed.
    #[test]
    fn a_callee_stalls_when_its_own_calls_keep_reverting() {
        let mut stalls = Stalls::new(2);
        for _ in 0..WINDOW - 1 {
            stalls.record(0, true);
        }
        assert!(!stalls.stalled(0), "a window not yet full");
        stalls.record(0, true);
        assert!(stalls.stalled(0));
        for _ in 0..WINDOW - STALLED {
            stalls.record(0, false);
        }
        assert!(stalls.stalled(0), "a few successes in the window");
        stalls.record(0, false);
        assert!(!stalls.stalled(0));
        assert!(!stalls.stalled(1) && !stalls.stalled(2));
    }

    /// A helper's answer comes back once it is in; once the thread is gone, waiting or not,
    /// the campaign is told so rather than left waiting or polling forever.
    #[test]
    fn a_helper_whose_thread_is_gone_says_so() {
        let helper = |answers: usize| {
            let (jobs, _inbox) = mpsc::channel::<Job>();
            let (reply, done) = mpsc::channel();
            for _ in 0..answers {
                reply
                    .send(Done {
                        answer: Err(String::from("no answer")),
                        took: Duration::ZERO,
                    })
                    .unwrap();
            }
            (Helper { jobs, done }, reply)
        };
        let (pending, _reply) = helper(0);
        assert!(matches!(pending.take(false), Ok(None)));
        let (answered, reply) = helper(1);
        drop(reply);
        assert!(matches!(answered.take(false), Ok(Some(_))));
        assert_eq!(answered.take(false).err(), Some(Gone));
        assert_eq!(answered.take(true).err(), Some(Gone));
    }
}
