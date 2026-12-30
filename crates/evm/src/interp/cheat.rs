//! Foundry's cheatcodes and halmos's svm, run by the engine: a call to either address does
//! what the cheat says instead of running code. A selector that is no cheat in forge's `Vm`
//! reverts, as in forge; a cheat neither the engine nor the [`Host`] runs, or a selector svm
//! doesn't have, leaves the path stuck, so a run that needs it is never reported as complete.

pub mod table;

use std::rc::Rc;

use alloy_primitives::{Address, U256};
use ouroboros_expr::{BinOp, ExprId, ExprPool, Sort, Width};

use self::table::{Assertion, CalldataBy, Cheat, Filters, Fresh, Kevm, Reason, Route, params_of};
use super::account::{
    Lookup, Resolved, account_key, create_address_at, create_preimage, create2_preimage,
    hashed_address,
};
use super::expect;
use super::identity::decided_bytes;
use super::mock;
use super::{
    CALL_DEPTH_LIMIT, CHEATCODES, Call, CalldataChoice, CalldataTarget, Config, Created, EnvOr,
    EnvType, Exit, Frame, Halt, Host, Machine, Next, Offer, Prank, Resume, StuckReason,
    address_word, word_address,
};
use crate::alias::{self, Bounds as _};
use crate::calldata::{CALLDATA, CallInput, padded};
use crate::forge_env::CREATE2_DEPLOYER;
use crate::hardfork::Hardfork;
use crate::layout::{self, OVERRUN, Stop};
use crate::memory::{Byte, ENUMERATED_OFFSETS, ReturnData};
use crate::program::{Pc, Program};
use crate::storage::Storage;
use crate::word::{self, Word, well_sorted};

pub(super) use self::table::nonce_use;

/// Where a call copies what it returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Ret {
    pub(super) offset: Word,
    /// Symbolic where the path leaves the call's output size open.
    pub(super) size: Word,
}

/// The word at head position `index` of ABI-encoded arguments, zero past their end.
pub(super) fn arg(pool: &mut ExprPool, args: &[Byte], index: usize) -> Word {
    let bytes = padded(args, U256::from(index * 32), 32, Byte::Concrete(0));
    word::from_bytes(pool, &bytes)
}

pub(super) fn concrete_arg(pool: &mut ExprPool, args: &[Byte], index: usize) -> Result<U256, Exit> {
    known(arg(pool, args, index))
}

/// The value of an argument a cheat can't run without.
fn known(word: Word) -> Result<U256, Exit> {
    match word {
        Word::Concrete(value) => Ok(value),
        Word::Symbolic(id) => Err(Exit::Open(id)),
    }
}

pub(super) fn address_arg(
    pool: &mut ExprPool,
    args: &[Byte],
    index: usize,
) -> Result<Address, Exit> {
    word_address(concrete_arg(pool, args, index)?)
}

/// The `bytes` or `string` whose offset is at head position `index`. The offset and length
/// must be concrete, and the bytes within the arguments; the bytes may be symbolic.
fn dynamic_arg(pool: &mut ExprPool, args: &[Byte], index: usize) -> Result<Vec<Byte>, Exit> {
    sequence_arg(pool, args, index, 1)
}

/// The bytes of the `bytes`, `string` or array whose offset is at head position `index`,
/// for elements `element` bytes long.
fn sequence_arg(
    pool: &mut ExprPool,
    args: &[Byte],
    index: usize,
    element: usize,
) -> Result<Vec<Byte>, Exit> {
    let offset = concrete_arg(pool, args, index)?;
    let length = padded(args, offset, 32, Byte::Concrete(0));
    let length = known(word::from_bytes(pool, &length))?
        .checked_mul(U256::from(element))
        .ok_or(Exit::Stuck(StuckReason::InvalidCheatArgument))?;
    let start = offset.saturating_add(U256::from(32u8));
    if start.saturating_add(length) > U256::from(args.len()) {
        return Err(Exit::Stuck(StuckReason::InvalidCheatArgument));
    }
    // Within the arguments, so both fit.
    let length = usize::try_from(length).unwrap_or(usize::MAX);
    Ok(padded(args, start, length, Byte::Concrete(0)))
}

/// The arguments from the offset at head position `index` on: the dynamic tuple or array
/// it points to, whose offsets count from there.
fn tail_arg<'a>(pool: &mut ExprPool, args: &'a [Byte], index: usize) -> Result<&'a [Byte], Exit> {
    let offset = concrete_arg(pool, args, index)?;
    usize::try_from(offset)
        .ok()
        .and_then(|offset| args.get(offset..))
        .ok_or(Exit::Stuck(StuckReason::InvalidCheatArgument))
}

/// The length of the array of dynamic elements whose offset is at head position `index`,
/// and the arguments its elements' offsets count from.
fn array_arg<'a>(
    pool: &mut ExprPool,
    args: &'a [Byte],
    index: usize,
) -> Result<(usize, &'a [Byte]), Exit> {
    let tail = tail_arg(pool, args, index)?;
    let length = concrete_arg(pool, tail, 0)?;
    let items = tail.get(32..).unwrap_or_default();
    // Each element has a head word within the arguments.
    let length = usize::try_from(length)
        .ok()
        .filter(|&length| {
            length
                .checked_mul(32)
                .is_some_and(|size| size <= items.len())
        })
        .ok_or(Exit::Stuck(StuckReason::InvalidCheatArgument))?;
    Ok((length, items))
}

/// One `PotentialRevert` of `assumeNoRevert`, the tuple `(address,bool,bytes)` in `tuple`.
fn revert_filter(pool: &mut ExprPool, tuple: &[Byte]) -> Result<expect::RevertFilter, Exit> {
    Ok(expect::RevertFilter {
        reverter: arg(pool, tuple, 0),
        partial: !concrete_arg(pool, tuple, 1)?.is_zero(),
        data: dynamic_arg(pool, tuple, 2)?,
    })
}

/// Whether `a` and `b` hold the same bytes, compared a word at a time.
pub(super) fn same_bytes(pool: &mut ExprPool, a: &[Byte], b: &[Byte]) -> ExprId {
    if a.len() != b.len() {
        return pool.bool_const(false);
    }
    let mut same = pool.bool_const(true);
    for (x, y) in a.chunks(32).zip(b.chunks(32)) {
        let [x, y] = [x, y].map(|chunk| {
            let mut chunk = chunk.to_vec();
            chunk.resize(32, Byte::Concrete(0));
            chunk
        });
        let (x, y) = (word::from_bytes(pool, &x), word::from_bytes(pool, &y));
        let (x, y) = (x.expr(pool), y.expr(pool));
        let equal = well_sorted(pool.eq(x, y));
        same = well_sorted(pool.and(same, equal));
    }
    same
}

fn concrete_bytes(bytes: &[Byte]) -> Option<Vec<u8>> {
    bytes.iter().map(|byte| byte.concrete()).collect()
}

fn string_arg(pool: &mut ExprPool, args: &[Byte], index: usize) -> Result<String, Exit> {
    let bytes = dynamic_arg(pool, args, index)?;
    let bytes = concrete_bytes(&bytes).ok_or(Exit::Stuck(StuckReason::SymbolicCheatArgument))?;
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

/// [`table::cheat_args_overrun`] for arguments that may be symbolic: false where an offset or
/// length it reads is.
fn args_overrun(selector: [u8; 4], args: &[Byte]) -> bool {
    let Some(params) = params_of(selector) else {
        return false;
    };
    let word = |at: usize| {
        let bytes = args.get(at..at.checked_add(32)?)?;
        let mut word = [0u8; 32];
        for (slot, byte) in word.iter_mut().zip(bytes) {
            *slot = byte.concrete()?;
        }
        Some(U256::from_be_bytes(word))
    };
    layout::decode(params, args.len(), &word) == Err(Stop::Overrun)
}

/// `CheatcodeError(message)`, as forge reverts a failed cheat.
pub(super) fn cheatcode_error(message: &str) -> Vec<Byte> {
    table::cheatcode_error(message)
        .into_iter()
        .map(Byte::Concrete)
        .collect()
}

/// `data` ABI-encoded as the only return value of type `bytes`.
pub(super) fn encode_bytes(data: &[Byte]) -> Vec<Byte> {
    let mut out = Vec::with_capacity(64 + data.len().next_multiple_of(32));
    for word in [U256::from(32u8), U256::from(data.len())] {
        out.extend(word.to_be_bytes::<32>().map(Byte::Concrete));
    }
    out.extend_from_slice(data);
    out.resize(64 + data.len().next_multiple_of(32), Byte::Concrete(0));
    out
}

/// A name for a variable the pool will print in SMT-LIB: letters, digits and `_`.
fn symbol_name(raw: &str) -> String {
    let name: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if name.is_empty() {
        String::from("svm")
    } else {
        name
    }
}

/// The Bool that `word` is nonzero.
fn nonzero(pool: &mut ExprPool, word: Word) -> ExprId {
    let (value, zero) = (word.expr(pool), pool.word(U256::ZERO));
    let is_zero = well_sorted(pool.eq(value, zero));
    well_sorted(pool.not(is_zero))
}

#[expect(
    clippy::expect_used,
    reason = "called only with constant widths within 1..=256"
)]
fn width(bits: u16) -> Width {
    Width::new(bits).expect("a width within 1..=256")
}

fn holds(pool: &mut ExprPool, assertion: Assertion, a: Word, b: Word) -> ExprId {
    let (x, y) = (a.expr(pool), b.expr(pool));
    let less = |pool: &mut ExprPool, signed: bool, x, y| {
        well_sorted(if signed {
            pool.slt(x, y)
        } else {
            pool.ult(x, y)
        })
    };
    match assertion {
        Assertion::True => nonzero(pool, a),
        Assertion::False => {
            let nonzero = nonzero(pool, a);
            well_sorted(pool.not(nonzero))
        }
        Assertion::Eq => well_sorted(pool.eq(x, y)),
        Assertion::NotEq => {
            let eq = well_sorted(pool.eq(x, y));
            well_sorted(pool.not(eq))
        }
        Assertion::Lt { signed } => less(pool, signed, x, y),
        Assertion::Gt { signed } => less(pool, signed, y, x),
        Assertion::Le { signed } => {
            let more = less(pool, signed, y, x);
            well_sorted(pool.not(more))
        }
        Assertion::Ge { signed } => {
            let fewer = less(pool, signed, x, y);
            well_sorted(pool.not(fewer))
        }
    }
}

/// The bitvector variables in `bytes`, as words.
fn word_variables(pool: &mut ExprPool, bytes: &[Byte]) -> Vec<ExprId> {
    let roots: Vec<ExprId> = bytes
        .iter()
        .filter_map(|byte| match *byte {
            Byte::Symbolic(id) => Some(id),
            Byte::Concrete(_) => None,
        })
        .collect();
    let mut words = Vec::new();
    for var in pool.vars_in_order(&roots) {
        let Sort::BitVec(width) = pool.var_sort(var) else {
            continue;
        };
        let var = pool.var_expr(var);
        let by = Width::WORD.bits() - width.bits();
        words.push(if by == 0 {
            var
        } else {
            well_sorted(pool.zero_extend(by, var))
        });
    }
    words
}

impl Machine {
    /// [`Self::cheat`] with every argument it needs the value of known: read off the path's
    /// constraints, or, where the path leaves a few values, a split on the next of them, after
    /// which each side runs the cheat again. An argument is read before the cheat changes
    /// anything, so running it again starts from the same state.
    #[expect(
        clippy::too_many_arguments,
        reason = "the call's inputs, each needed here"
    )]
    pub(super) fn cheat_with_values(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        callee: (Address, bool),
        input: &[Byte],
        ret: Ret,
        pc: Pc,
    ) -> Result<Next, Exit> {
        let open = match self.cheat(pool, config, host, callee, input, ret, pc) {
            Err(Exit::Open(word)) => word,
            done => return done,
        };
        let stuck = || Exit::Stuck(StuckReason::SymbolicCheatArgument);
        // A loop's exit pins its count by two bounds, which the constraints alone don't show.
        let mut known = self.constraints.clone();
        for var in word_variables(pool, input) {
            if let Some(&[value]) = self.few_values(pool, var).as_deref() {
                let value = pool.word(value);
                known.push(well_sorted(pool.eq(var, value)));
            }
        }
        let decided = decided_bytes(pool, &known, input).map_err(|_| stuck())?;
        let open = if decided == input {
            open
        } else {
            match self.cheat(pool, config, host, callee, &decided, ret, pc) {
                Err(Exit::Open(word)) => word,
                done => return done,
            }
        };
        // The argument's own values, or else those of a variable it is made of, as the memory
        // written after an array of symbolic length is.
        if let Some(cond) = self.next_value(pool, open) {
            return Ok(Next::Split { cond });
        }
        for var in word_variables(pool, &[Byte::Symbolic(open)]) {
            if let Some(cond) = self.next_value(pool, var) {
                return Ok(Next::Split { cond });
            }
        }
        Err(stuck())
    }

    /// The next of the few values `word` can take for the path to split on, `None` if it can
    /// take more or a split would change nothing. `word` may be a single byte, as a
    /// selector's are.
    fn next_value(&self, pool: &mut ExprPool, word: ExprId) -> Option<ExprId> {
        let Sort::BitVec(width) = pool.sort(word) else {
            return None;
        };
        for value in self.few_values(pool, word)? {
            let value = well_sorted(pool.bv_const(value, width));
            let cond = well_sorted(pool.eq(word, value));
            let excluded = well_sorted(pool.not(cond));
            if pool.bool_value(cond) == Some(false) || self.constraints.contains(&excluded) {
                continue;
            }
            // Equal to it already, yet still not read as it.
            let settled = pool.bool_value(cond).is_some() || self.constraints.contains(&cond);
            return (!settled).then_some(cond);
        }
        None
    }

    /// The values `word` can take, by its form or its bounds on the path, if there are a few.
    fn few_values(&self, pool: &ExprPool, word: ExprId) -> Option<Vec<U256>> {
        pool.values(word, ENUMERATED_OFFSETS).or_else(|| {
            let (lower, upper) = self.bounds.ask(pool, &self.constraints, |bounds| {
                (bounds.lower(pool, word), bounds.upper(pool, word))
            });
            let lower = lower.unwrap_or_default();
            let count = usize::try_from(upper?.checked_sub(lower)?).ok()?;
            (count < ENUMERATED_OFFSETS)
                .then(|| (0..=count).map(|step| lower + U256::from(step)).collect())
        })
    }

    /// A call to the cheatcode address or to svm, with `input` as its calldata.
    #[expect(
        clippy::too_many_arguments,
        reason = "the call's inputs, each needed by some cheat"
    )]
    pub(super) fn cheat(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        (to, is_static): (Address, bool),
        input: &[Byte],
        ret: Ret,
        pc: Pc,
    ) -> Result<Next, Exit> {
        let mut selector = [0u8; 4];
        for (slot, byte) in selector.iter_mut().zip(input) {
            *slot = match *byte {
                Byte::Concrete(value) => value,
                Byte::Symbolic(id) => return Err(Exit::Open(id)),
            };
        }
        let args = input.get(4..).unwrap_or_default();
        let cheat = match table::route(to, selector, input.len()) {
            Route::Cheat(cheat) => cheat,
            Route::Host => return self.host_cheat(pool, host, to, selector, args, ret),
            Route::Revert(message) => {
                return self.cheat_return(pool, ret, cheatcode_error(&message), false);
            }
            // halmos's regression suite expects an error on any selector svm's interface
            // doesn't hold: stuck here.
            Route::UnknownSvm => {
                return Err(Exit::Stuck(StuckReason::UnsupportedCheatcode {
                    address: to,
                    selector,
                }));
            }
        };
        if to == CHEATCODES && args_overrun(selector, args) {
            return self.cheat_return(pool, ret, cheatcode_error(OVERRUN), false);
        }
        let reads_nonces = match cheat {
            Cheat::GetNonce
            | Cheat::SetNonce { .. }
            | Cheat::ResetNonce
            | Cheat::CloneAccount
            | Cheat::DeployCode { .. }
            | Cheat::SignDelegation { .. }
            | Cheat::AttachDelegation { .. } => true,
            Cheat::Assume
            | Cheat::Prank { .. }
            | Cheat::StopPrank
            | Cheat::ReadCallers
            | Cheat::Deal
            | Cheat::Warp
            | Cheat::Roll
            | Cheat::SetBlockhash
            | Cheat::IsIsolateMode
            | Cheat::RegisterHook { .. }
            | Cheat::RegisterMappingHook
            | Cheat::Record(_)
            | Cheat::ComputeCreateAddress
            | Cheat::ComputeCreate2Address { .. }
            | Cheat::Store
            | Cheat::Load
            | Cheat::CopyStorage
            | Cheat::Etch
            | Cheat::Label
            | Cheat::GetCode
            | Cheat::Assert(_)
            | Cheat::AssertApproxAbs { .. }
            | Cheat::AssertSame { .. }
            | Cheat::CreateSized { .. }
            | Cheat::Create(_)
            | Cheat::CreateBytes
            | Cheat::CreateCalldata { .. }
            | Cheat::EnableSymbolicStorage
            | Cheat::SymbolicStorage
            | Cheat::Kevm { .. }
            | Cheat::ExecuteFromHere
            | Cheat::SetArbitraryStorage { .. }
            | Cheat::Signer(_)
            | Cheat::Random(_)
            | Cheat::StateSnapshot(_)
            | Cheat::SnapshotStorage
            | Cheat::Block(_)
            | Cheat::ExpectRevert(..)
            | Cheat::ExpectEmit { .. }
            | Cheat::Mock { .. }
            | Cheat::ClearMockedCalls
            | Cheat::MockFunction
            | Cheat::ExpectCall { .. }
            | Cheat::AssumeNoRevert(_)
            | Cheat::ExpectCreate { .. }
            | Cheat::AccessList
            | Cheat::NoAccessList
            | Cheat::Blobhashes
            | Cheat::GetBlobhashes => false,
        };
        if reads_nonces && let Some(next) = self.settle_nonces(pool)? {
            return Ok(next);
        }
        let mut returned = Vec::new();
        match cheat {
            Cheat::Signer(signer) => return self.signer_cheat(pool, signer, args, ret),
            Cheat::SignDelegation { attach, third } => {
                let unsupported = || {
                    Exit::Stuck(StuckReason::UnsupportedCheatcode {
                        address: to,
                        selector,
                    })
                };
                return self.sign_delegation(pool, (attach, third), args, ret, unsupported);
            }
            Cheat::AttachDelegation { cross_chain_arg } => {
                let unsupported = || {
                    Exit::Stuck(StuckReason::UnsupportedCheatcode {
                        address: to,
                        selector,
                    })
                };
                return self.attach_delegation(pool, cross_chain_arg, args, ret, unsupported);
            }
            Cheat::Random(random) => return self.random_cheat(pool, config, random, args, ret),
            // No call a test makes sees the list (see `Cheat::AccessList`).
            Cheat::AccessList | Cheat::NoAccessList => {}
            Cheat::Blobhashes => return self.set_blob_hashes(pool, args, ret),
            Cheat::GetBlobhashes => return self.get_blob_hashes(pool, ret),
            Cheat::StateSnapshot(cheat) => return self.state_snapshot(pool, cheat, args, ret),
            Cheat::SnapshotStorage => return self.storage_snapshot(pool, args, ret),
            Cheat::ExecuteFromHere => return self.execute_from_here(pool, config, host, ret),
            Cheat::Block(cheat) => return self.block_cheat(pool, cheat, args, ret),
            Cheat::Record(cheat) => return self.record_cheat(pool, cheat, args, ret),
            Cheat::RegisterHook { store } => {
                if let Some(message) = self.register_hook(pool, args, store)? {
                    return self.cheat_return(pool, ret, cheatcode_error(message), false);
                }
            }
            Cheat::RegisterMappingHook => {
                if let Some(message) = self.register_mapping_hook(pool, args)? {
                    return self.cheat_return(pool, ret, cheatcode_error(message), false);
                }
            }
            Cheat::IsIsolateMode => {
                let isolate = Word::Concrete(U256::from(u8::from(config.isolate)));
                let data = word::to_bytes(pool, isolate);
                return self.cheat_return(pool, ret, data, true);
            }
            Cheat::Assume => {
                let value = arg(pool, args, 0);
                let cond = nonzero(pool, value);
                self.cheat_return(pool, ret, Vec::new(), true)?;
                return Ok(Next::Assume { cond, own: true });
            }
            Cheat::Assert(assertion) => {
                let (a, b) = (arg(pool, args, 0), arg(pool, args, 1));
                let cond = holds(pool, assertion, a, b);
                self.cheat_return(pool, ret, Vec::new(), true)?;
                return Ok(Next::Assert { cond });
            }
            Cheat::AssertApproxAbs { signed } => {
                let (a, b) = (arg(pool, args, 0), arg(pool, args, 1));
                let (x, y) = (a.expr(pool), b.expr(pool));
                let max_delta = arg(pool, args, 2).expr(pool);
                let below = well_sorted(if signed {
                    pool.slt(x, y)
                } else {
                    pool.ult(x, y)
                });
                // The difference of the larger and the smaller fits in a word, as the
                // numbers' distance, signed or not.
                let up = well_sorted(pool.bin(BinOp::Sub, y, x));
                let down = well_sorted(pool.bin(BinOp::Sub, x, y));
                let delta = well_sorted(pool.ite(below, up, down));
                let over = well_sorted(pool.ult(max_delta, delta));
                let cond = well_sorted(pool.not(over));
                self.cheat_return(pool, ret, Vec::new(), true)?;
                return Ok(Next::Assert { cond });
            }
            Cheat::AssertSame { equal, element } => {
                let a = sequence_arg(pool, args, 0, element)?;
                let b = sequence_arg(pool, args, 1, element)?;
                let same = same_bytes(pool, &a, &b);
                let cond = if equal {
                    same
                } else {
                    well_sorted(pool.not(same))
                };
                self.cheat_return(pool, ret, Vec::new(), true)?;
                return Ok(Next::Assert { cond });
            }
            Cheat::Prank {
                origin,
                persistent,
                delegate,
            } => {
                let name = table::prank_name(persistent);
                let refusal = |message: &str| cheatcode_error(&format!("vm.{name}: {message}"));
                let sender = arg(pool, args, 0);
                let delegate =
                    delegate && !concrete_arg(pool, args, 1 + usize::from(origin))?.is_zero();
                let origin = origin.then(|| arg(pool, args, 1));
                if delegate {
                    let has_code = match self.resolve(pool, sender, Lookup::Code)? {
                        Ok(Resolved::Account(account)) => self
                            .world
                            .code
                            .get(&account)
                            .is_some_and(|program| !program.code().is_empty()),
                        Ok(Resolved::Fresh(_)) => false,
                        Err(cond) => return Ok(Next::Split { cond }),
                    };
                    if !has_code {
                        let data = refusal(table::PRANK_DELEGATE_FROM_EOA);
                        return self.cheat_return(pool, ret, data, false);
                    }
                }
                // forge keeps a prank for each depth and checks the one in force here.
                let depth = self.callers.len();
                let current = self
                    .prank_at(depth)
                    .map(|current| (current.used, current.persistent));
                if let Some(message) = table::prank_refusal(current, persistent) {
                    return self.cheat_return(pool, ret, refusal(message), false);
                }
                self.pranks.insert(
                    depth,
                    Prank {
                        sender,
                        origin,
                        setter: self.frame.call.account,
                        depth,
                        persistent,
                        delegate,
                        used: false,
                    },
                );
            }
            // Only this depth's, as forge: a prank an outer frame set stays.
            Cheat::StopPrank => {
                self.pranks.remove(&self.callers.len());
            }
            // As forge 1.9: with no prank, both are the `tx.origin` the cheat's caller sees.
            Cheat::ReadCallers => {
                let origin = self.frame.call.origin;
                let (mode, sender, origin) = match self.prank_at(self.callers.len()) {
                    Some(prank) => (
                        table::caller_mode(prank.persistent),
                        prank.sender,
                        prank.origin.unwrap_or(origin),
                    ),
                    None => (0, origin, origin),
                };
                returned = word::to_bytes(pool, Word::Concrete(U256::from(mode)));
                returned.extend(word::to_bytes(pool, sender));
                returned.extend(word::to_bytes(pool, origin));
            }
            Cheat::ExpectRevert(reason, reverter) => {
                if self.expected_revert.is_some() {
                    let message = expect::expect_again(reason == Reason::PartialSelector);
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                let (reason, partial) = match reason {
                    Reason::Any => (None, false),
                    // Symbolic data too: the revert splits on whether it matches.
                    Reason::Bytes => (Some(dynamic_arg(pool, args, 0)?), false),
                    Reason::Selector | Reason::PartialSelector => {
                        // Left-aligned in its word.
                        let selector = padded(args, U256::ZERO, 4, Byte::Concrete(0));
                        (Some(selector), reason == Reason::PartialSelector)
                    }
                };
                // The reverter comes after the reason, if there is one.
                let reverter = reverter.then(|| arg(pool, args, usize::from(reason.is_some())));
                self.expected_revert = Some(expect::ExpectedRevert {
                    reason,
                    partial,
                    depth: self.callers.len(),
                    reverter,
                    reverted_by: None,
                });
            }
            Cheat::ExpectEmit { flags, emitter } => {
                let mut checks = [true; 5];
                if flags {
                    for (index, check) in checks.iter_mut().skip(1).enumerate() {
                        *check = !concrete_arg(pool, args, index)?.is_zero();
                    }
                }
                let emitter = emitter.then(|| arg(pool, args, if flags { 4 } else { 0 }));
                self.expect_emit(checks, emitter);
            }
            Cheat::Mock {
                returns,
                value,
                selector,
                many,
                inject_arg,
            } => {
                let callee = arg(pool, args, 0);
                let at = 1 + usize::from(value);
                let value = value.then(|| arg(pool, args, 1));
                let data = if selector {
                    // Left-aligned in its word.
                    padded(args, U256::from(at * 32), 4, Byte::Concrete(0))
                } else {
                    dynamic_arg(pool, args, at)?
                };
                let answers = if many {
                    let (length, items) = array_arg(pool, args, at + 1)?;
                    (0..length)
                        .map(|index| Ok((returns, dynamic_arg(pool, items, index)?)))
                        .collect::<Result<Vec<_>, Exit>>()?
                } else {
                    vec![(returns, dynamic_arg(pool, args, at + 1)?)]
                };
                let inject = !inject_arg || !concrete_arg(pool, args, 3)?.is_zero();
                // forge gives an account without code a `STOP`, so Solidity's check for code
                // before a call passes.
                let account = if inject {
                    match self.resolve(pool, callee, Lookup::Code)? {
                        Ok(resolved) => Some(resolved),
                        Err(cond) => return Ok(Next::Split { cond }),
                    }
                } else {
                    None
                };
                let mock = mock::Mock::new(callee, data, value, answers);
                if let Err(cond) = self.add_mock(pool, mock) {
                    return Ok(Next::Split { cond });
                }
                let account = match account {
                    Some(Resolved::Account(account)) => Some(account),
                    Some(Resolved::Fresh(address)) => {
                        let id = self.world.next_id();
                        self.world.symbolic.insert(id, address);
                        Some(id)
                    }
                    None => None,
                };
                if let Some(account) = account
                    && self
                        .world
                        .code
                        .get(&account)
                        .is_none_or(|program| program.code().is_empty())
                {
                    self.world.exist(account);
                    self.world
                        .code
                        .insert(account, Rc::new(Program::decode(&[0x00])));
                }
            }
            Cheat::ClearMockedCalls => self.mocks.calls.clear(),
            Cheat::MockFunction => {
                let callee = arg(pool, args, 0);
                let target = arg(pool, args, 1);
                let data = dynamic_arg(pool, args, 2)?;
                let redirect = mock::Redirect::new(callee, target, data);
                if let Err(cond) = self.add_redirect(pool, redirect) {
                    return Ok(Next::Split { cond });
                }
            }
            Cheat::ExpectCall {
                value,
                count,
                delegate,
            } => {
                let callee = arg(pool, args, 0);
                let at = 1 + usize::from(value);
                let value = value.then(|| arg(pool, args, 1));
                let data = dynamic_arg(pool, args, at)?;
                let (count, exact) = if count {
                    let count = u64::try_from(concrete_arg(pool, args, at + 1)?)
                        .map_err(|_| Exit::Stuck(StuckReason::InvalidCheatArgument))?;
                    (count, true)
                } else {
                    (1, false)
                };
                let call = expect::ExpectedCall {
                    callee,
                    data,
                    value,
                    delegate,
                    count,
                    exact,
                    seen: 0,
                };
                match self.expect_call(pool, call) {
                    Err(cond) => return Ok(Next::Split { cond }),
                    Ok(Err(message)) => {
                        return self.cheat_return(pool, ret, cheatcode_error(message), false);
                    }
                    Ok(Ok(())) => {}
                }
            }
            Cheat::ExpectCreate { create2 } => {
                let bytecode = dynamic_arg(pool, args, 0)?;
                let deployer = arg(pool, args, 1);
                self.expected_creates.push(expect::ExpectedCreate {
                    deployer,
                    bytecode,
                    create2,
                });
            }
            Cheat::AssumeNoRevert(filters) => {
                if self.assumed_no_revert.is_some() {
                    let message = cheatcode_error(expect::ASSUME_AGAIN);
                    return self.cheat_return(pool, ret, message, false);
                }
                let filters = match filters {
                    Filters::None => Vec::new(),
                    Filters::One => {
                        let tuple = tail_arg(pool, args, 0)?;
                        vec![revert_filter(pool, tuple)?]
                    }
                    Filters::Many => {
                        let (length, items) = array_arg(pool, args, 0)?;
                        (0..length)
                            .map(|index| {
                                let tuple = tail_arg(pool, items, index)?;
                                revert_filter(pool, tuple)
                            })
                            .collect::<Result<Vec<_>, Exit>>()?
                    }
                };
                self.assumed_no_revert = Some(expect::AssumedNoRevert {
                    depth: self.callers.len(),
                    filters,
                    reverted_by: None,
                });
            }
            Cheat::Deal => {
                // Any account, so a symbolic one too: balances are kept by address word.
                let account = arg(pool, args, 0);
                if let Word::Concrete(account) = account {
                    self.world.exist(word_address(account)?);
                }
                let key = account_key(pool, account);
                let balance = arg(pool, args, 1);
                self.world.balances.store(key, balance);
            }
            Cheat::Warp => self.block.timestamp = arg(pool, args, 0),
            Cheat::Roll => {
                let number = arg(pool, args, 0);
                self.roll(pool, number);
            }
            Cheat::SetBlockhash => {
                if let Some(message) = self.set_block_hash(pool, args)? {
                    let data = cheatcode_error(&format!("vm.setBlockhash: {message}"));
                    return self.cheat_return(pool, ret, data, false);
                }
            }
            Cheat::Store => {
                // A symbolic address splits on the accounts it may be, as a call's does,
                // precompiles among them, which forge 1.9 refuses; otherwise it is a new
                // account, at that address.
                let address = arg(pool, args, 0);
                let account = match self.resolve(pool, address, Lookup::Call)? {
                    Ok(Resolved::Account(account)) => account,
                    Ok(Resolved::Fresh(address)) => {
                        let id = self.world.next_id();
                        self.world.symbolic.insert(id, address);
                        id
                    }
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                if self.hardfork.has_precompile(account) {
                    let message =
                        format!("vm.store: cannot use precompile {account} as an argument");
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                let (key, value) = (arg(pool, args, 1), arg(pool, args, 2));
                if let Some(key) = key.concrete().filter(|_| account != CHEATCODES) {
                    pool.storage_key(key);
                }
                self.store_explicit(pool, account, key);
                self.world.exist(account);
                self.world
                    .storage
                    .entry(account)
                    .or_insert_with(Storage::zero)
                    .store(key, value);
            }
            Cheat::CloneAccount => {
                let (source, target) = match self.account_args(pool, args)? {
                    Ok(accounts) => accounts,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                self.clone_account(pool, source, target)?;
            }
            Cheat::CopyStorage => {
                let (from, to) = match self.account_args(pool, args)? {
                    Ok(accounts) => accounts,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                if self.arbitrary.contains_key(&to) {
                    let data = cheatcode_error(
                        "vm.copyStorage: target address cannot have arbitrary storage",
                    );
                    return self.cheat_return(pool, ret, data, false);
                }
                self.copy_storage(pool, from, to)?;
            }
            Cheat::Load => {
                // As `store`: an address that is no account's has nothing stored.
                let address = arg(pool, args, 0);
                let account = match self.resolve(pool, address, Lookup::Code)? {
                    Ok(Resolved::Account(account)) => account,
                    Ok(Resolved::Fresh(_)) => {
                        let zero = word::to_bytes(pool, Word::Concrete(U256::ZERO));
                        return self.cheat_return(pool, ret, zero, true);
                    }
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                let key = arg(pool, args, 1);
                // The cheat address holds ds-test's `failed` flag, never a slot solc folded
                // into a constant, so its keys don't start the slot search, which hashes
                // hundreds of thousands of candidates.
                if let Some(key) = key.concrete().filter(|_| account != CHEATCODES) {
                    pool.storage_key(key);
                }
                let value = match self.world.storage.get(&account) {
                    Some(storage) => storage.load(
                        pool,
                        key,
                        &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
                    )?,
                    None => Word::Concrete(U256::ZERO),
                };
                let value = self.load_arbitrary(pool, account, key, value, false)?;
                returned = word::to_bytes(pool, value);
            }
            Cheat::ComputeCreateAddress => {
                let deployer = arg(pool, args, 0);
                let fits = match arg(pool, args, 1) {
                    Word::Concrete(nonce) => u64::try_from(nonce).ok().map(|nonce| {
                        let preimage = create_preimage(pool, deployer, nonce);
                        hashed_address(pool, &preimage)
                    }),
                    Word::Symbolic(sym_nonce) => {
                        let limit = pool.word(U256::from(1u8) << 64usize);
                        let fits = well_sorted(pool.ult(sym_nonce, limit));
                        let mut facts = alias::PathFacts::shared(&self.constraints, &self.bounds);
                        match self.decided(pool, fits).or_else(|| facts.truth(pool, fits)) {
                            Some(true) => Some(create_address_at(pool, deployer, sym_nonce)),
                            Some(false) => None,
                            None => return Ok(Next::Split { cond: fits }),
                        }
                    }
                };
                let Some(address) = fits else {
                    let error = cheatcode_error(table::CREATE_NONCE_TOO_LARGE);
                    return self.cheat_return(pool, ret, error, false);
                };
                returned = word::to_bytes(pool, address);
            }
            Cheat::ComputeCreate2Address { deployer } => {
                let (salt, code_hash) = (arg(pool, args, 0), arg(pool, args, 1));
                let deployer = if deployer {
                    arg(pool, args, 2)
                } else {
                    address_word(CREATE2_DEPLOYER)
                };
                let preimage = create2_preimage(pool, deployer, salt, code_hash);
                let address = hashed_address(pool, &preimage);
                returned = word::to_bytes(pool, address);
            }
            Cheat::GetNonce => {
                // As `load`: an address that is no account's has nonce zero.
                let address = arg(pool, args, 0);
                let nonce = match self.resolve(pool, address, Lookup::Nonce)? {
                    Ok(Resolved::Account(account)) => self.world.nonce(account),
                    Ok(Resolved::Fresh(_)) => 0,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                returned = word::to_bytes(pool, Word::Concrete(U256::from(nonce)));
            }
            Cheat::SetNonce { checked } => {
                // As `store`: an address that is no account's becomes one.
                let address = arg(pool, args, 0);
                let nonce = concrete_arg(pool, args, 1)?;
                // The ABI decoder refuses a `uint64` past its range, which Solidity never
                // passes.
                let nonce = u64::try_from(nonce).map_err(|_| {
                    Exit::Stuck(StuckReason::UnsupportedCheatcode {
                        address: to,
                        selector,
                    })
                })?;
                let account = match self.resolve(pool, address, Lookup::Nonce)? {
                    Ok(Resolved::Account(account)) => account,
                    Ok(Resolved::Fresh(address)) => {
                        let id = self.world.next_id();
                        self.world.symbolic.insert(id, address);
                        id
                    }
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                let current = self.world.nonce(account);
                if let Some(message) = table::set_nonce_refusal(nonce, current, checked) {
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                self.world.exist(account);
                self.world.nonces.insert(account, nonce);
            }
            Cheat::ResetNonce => {
                // As `getNonce`: an address that is no account's keeps nonce zero.
                let address = arg(pool, args, 0);
                let account = match self.resolve(pool, address, Lookup::Nonce)? {
                    Ok(Resolved::Account(account)) => Some(account),
                    Ok(Resolved::Fresh(_)) => None,
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                if let Some(account) = account {
                    let nonce = self
                        .world
                        .code
                        .get(&account)
                        .map_or(0, |program| table::reset_nonce(program.code()));
                    self.world.nonces.insert(account, nonce);
                }
            }
            Cheat::Etch => {
                // As `store`: a symbolic address may also be a precompile, which forge refuses.
                let address = arg(pool, args, 0);
                let account = match self.resolve(pool, address, Lookup::Call)? {
                    Ok(Resolved::Account(account)) => account,
                    Ok(Resolved::Fresh(address)) => {
                        let id = self.world.next_id();
                        self.world.symbolic.insert(id, address);
                        id
                    }
                    Err(cond) => return Ok(Next::Split { cond }),
                };
                if self.hardfork.has_precompile(account) {
                    let message =
                        format!("vm.etch: cannot use precompile {account} as an argument");
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                let code = dynamic_arg(pool, args, 1)?;
                // forge refuses code that starts as an EIP-7702 delegation but isn't one, with
                // evm2's reasons.
                let malformed = if let Some(code) = concrete_bytes(&code) {
                    table::malformed_delegation(&code)
                } else {
                    // The same, as a condition the path may need to split on.
                    let prefix = [Byte::Concrete(0xef), Byte::Concrete(0x01)];
                    let delegation = same_bytes(pool, code.get(..2).unwrap_or_default(), &prefix);
                    let (bad, reason) = if code.len() == 23 {
                        let version = code.get(2..3).unwrap_or_default();
                        let zero = same_bytes(pool, version, &[Byte::Concrete(0)]);
                        (well_sorted(pool.not(zero)), "Unsupported Eip7702 version.")
                    } else {
                        (pool.bool_const(true), "Eip7702 is not 23 bytes long")
                    };
                    let malformed = well_sorted(pool.and(delegation, bad));
                    match self.decided(pool, malformed) {
                        Some(false) => None,
                        Some(true) => Some(reason),
                        None => return Ok(Next::Split { cond: malformed }),
                    }
                };
                if let Some(reason) = malformed {
                    let message = format!("vm.etch: failed to create bytecode: {reason}");
                    return self.cheat_return(pool, ret, cheatcode_error(&message), false);
                }
                self.world.exist(account);
                self.world
                    .code
                    .insert(account, Rc::new(Program::from_bytes(&code)));
            }
            Cheat::Label => {
                // Only a concrete address can be named; a label changes nothing else.
                if let Some(word) = arg(pool, args, 0).concrete() {
                    self.labels.insert(word_address(word)?);
                }
            }
            Cheat::GetCode => {
                let name = string_arg(pool, args, 0)?;
                let code = host
                    .artifact(&name)
                    .ok_or(Exit::Stuck(StuckReason::MissingArtifact(name)))?;
                let code: Vec<Byte> = code.into_iter().map(Byte::Concrete).collect();
                returned = encode_bytes(&code);
            }
            Cheat::DeployCode {
                args: with_args,
                value,
                salt,
            } => {
                return self.deploy_code(
                    pool,
                    config,
                    host,
                    args,
                    [with_args, value, salt, is_static],
                    ret,
                    pc,
                );
            }
            Cheat::CreateSized { signed } => {
                let bits = concrete_arg(pool, args, 0)?;
                let name = symbol_name(&string_arg(pool, args, 1)?);
                let width = u16::try_from(bits)
                    .ok()
                    .and_then(Width::new)
                    .ok_or(Exit::Stuck(StuckReason::InvalidCheatArgument))?;
                let var = self.fresh_input(pool, &name, Sort::BitVec(width));
                self.created.push_back(Created::Var(var));
                let wide = well_sorted(pool.zero_extend(256 - width.bits(), var));
                let mut value = Word::from_expr(pool, wide);
                if signed && width != Width::WORD {
                    // Up to the top bits and back, copying the sign bit: any width works.
                    let shift = Word::Concrete(U256::from(256 - width.bits()));
                    value = word::bin(pool, BinOp::Shl, shift, value);
                    value = word::bin(pool, BinOp::Sar, shift, value);
                }
                returned = word::to_bytes(pool, value);
            }
            Cheat::Create(fresh) => {
                let name = symbol_name(&string_arg(pool, args, 0)?);
                let value = match fresh {
                    Fresh::Word => {
                        let var = self.fresh_input(pool, &name, Sort::BitVec(Width::WORD));
                        self.created.push_back(Created::Var(var));
                        var
                    }
                    Fresh::Address => self.fresh_extended(pool, &name, Width::ADDRESS),
                    Fresh::Bool => self.fresh_extended(pool, &name, width(1)),
                    Fresh::Bytes4 => {
                        // Left-aligned, as `bytes4` is in a word.
                        let var = self.fresh_input(pool, &name, Sort::BitVec(width(32)));
                        self.created.push_back(Created::Var(var));
                        let zeros = well_sorted(pool.bv_const(U256::ZERO, width(224)));
                        well_sorted(pool.concat(var, zeros))
                    }
                };
                let value = Word::from_expr(pool, value);
                returned = word::to_bytes(pool, value);
            }
            Cheat::Kevm { fresh, named } => {
                return self.kevm_fresh(pool, config, fresh, named, args, ret);
            }
            Cheat::CreateBytes => {
                let name = symbol_name(&string_arg(pool, args, 1)?);
                returned = self.fresh_bytes(pool, config, args, &name)?;
            }
            Cheat::CreateCalldata {
                by,
                include_view_arg,
            } => {
                let (target, next) = match by {
                    CalldataBy::Address => {
                        let address = address_arg(pool, args, 0)?;
                        let code = self
                            .world
                            .code
                            .get(&address)
                            .map(|program| program.code().to_vec())
                            .filter(|code| !code.is_empty())
                            .ok_or_else(|| {
                                Exit::Stuck(StuckReason::Calldata(format!("no code at {address}")))
                            })?;
                        (CalldataTarget::Code(code), 1)
                    }
                    CalldataBy::Name => (
                        CalldataTarget::Name {
                            file: None,
                            contract: string_arg(pool, args, 0)?,
                        },
                        1,
                    ),
                    CalldataBy::FileAndName => (
                        CalldataTarget::Name {
                            file: Some(string_arg(pool, args, 0)?),
                            contract: string_arg(pool, args, 1)?,
                        },
                        2,
                    ),
                };
                let include_view = include_view_arg && !concrete_arg(pool, args, next)?.is_zero();
                // Named by the call's place on the path, so names don't depend on what
                // other paths did.
                let earlier = self
                    .created
                    .iter()
                    .filter(|created| matches!(created, Created::Calldata { .. }))
                    .count();
                let prefix = format!("calldata{earlier}_");
                let choices = self.offered(pool, host, target, include_view, prefix)?;
                if choices.is_empty() {
                    return Err(Exit::Stuck(StuckReason::Calldata(String::from(
                        "the contract has no functions to call",
                    ))));
                }
                return Ok(Next::Choose {
                    choices,
                    ret,
                    execute: false,
                });
            }
            Cheat::SetArbitraryStorage { overwrite_arg } => {
                let account = address_arg(pool, args, 0)?;
                let overwrite = if overwrite_arg {
                    match concrete_arg(pool, args, 1)? {
                        U256::ZERO => false,
                        U256::ONE => true,
                        _ => return Err(Exit::Stuck(StuckReason::InvalidCheatArgument)),
                    }
                } else {
                    false
                };
                self.mark_arbitrary(account, overwrite);
            }
            Cheat::SymbolicStorage => {
                let account = address_arg(pool, args, 0)?;
                self.world.exist(account);
                let (storage, array) = Storage::symbolic(pool, "storage");
                self.world.storage.insert(account, storage);
                self.enables += 1;
                self.created.push_back(Created::Storage {
                    array,
                    kept: Vec::new(),
                });
            }
            Cheat::EnableSymbolicStorage => {
                let account = address_arg(pool, args, 0)?;
                self.world.exist(account);
                let made = self
                    .world
                    .storage
                    .entry(account)
                    .or_insert_with(Storage::zero)
                    .make_symbolic(pool, "storage");
                if let Some((array, kept)) = made {
                    self.enables += 1;
                    self.created.push_back(Created::Storage { array, kept });
                }
            }
        }
        self.cheat_return(pool, ret, returned, true)
    }

    /// Returns the calldata of `choice`, which `createCalldata` picked for this path, from
    /// the cheat's call.
    pub(super) fn chosen(
        &mut self,
        pool: &mut ExprPool,
        ret: Ret,
        choice: CalldataChoice,
    ) -> Result<(), Exit> {
        let returned = encode_bytes(&choice.bytes);
        self.created.push_back(Created::Calldata {
            signature: choice.signature,
            bytes: choice.bytes,
        });
        self.cheat_return(pool, ret, returned, true)?;
        self.frame.index += 1;
        Ok(())
    }

    /// `executeFromHere`: on one path per function of the contract that called it, which
    /// the host picks, that function runs first, called by the contract itself with
    /// symbolic calldata, and on one more path the cheat returns at once. A reentrant
    /// callback that calls it explores what the handler could do from inside the callback.
    /// Past [`Config::reentry_depth`] of these calls inside one another it only returns.
    fn execute_from_here(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        ret: Ret,
    ) -> Result<Next, Exit> {
        if self.reentries >= config.reentry_depth {
            self.created.push_back(Created::Reentry {
                call: None,
                bounded: true,
            });
            return self.cheat_return(pool, ret, Vec::new(), true);
        }
        let account = self.frame.call.account;
        let code = self
            .world
            .code
            .get(&account)
            .map(|program| program.code().to_vec())
            .filter(|code| !code.is_empty())
            .ok_or_else(|| Exit::Stuck(StuckReason::Calldata(format!("no code at {account}"))))?;
        // Named by the call's place on the path, as `createCalldata`'s are.
        let earlier = self
            .created
            .iter()
            .filter(|created| matches!(created, Created::Reentry { .. }))
            .count();
        let prefix = format!("reentry{earlier}_");
        let target = CalldataTarget::Handler {
            code,
            accounts: self
                .world
                .code
                .iter()
                .filter(|(address, _)| !self.world.symbolic.contains_key(*address))
                .map(|(&address, program)| (address, !program.code().is_empty()))
                .collect(),
            labels: self.labels.iter().copied().collect(),
        };
        let choices = self.offered(pool, host, target, false, prefix)?;
        Ok(Next::Choose {
            choices,
            ret,
            execute: true,
        })
    }

    /// The calls `host` offers for `target`, or offered the first path that asked.
    fn offered(
        &self,
        pool: &mut ExprPool,
        host: &dyn Host,
        target: CalldataTarget,
        include_view: bool,
        prefix: String,
    ) -> Result<Vec<CalldataChoice>, Exit> {
        let earlier = self.tx.offers.borrow().iter().find_map(|offer| {
            (offer.prefix == prefix && offer.include_view == include_view && offer.target == target)
                .then(|| offer.choices.clone())
        });
        if let Some(choices) = earlier {
            return Ok(choices);
        }
        let choices = host
            .calldata(pool, &target, include_view, &prefix)
            .map_err(|reason| Exit::Stuck(StuckReason::Calldata(reason)))?;
        self.tx.offers.borrow_mut().push(Offer {
            target,
            include_view,
            prefix,
            choices: choices.clone(),
        });
        Ok(choices)
    }

    /// Makes `executeFromHere`'s `call` for this path, a function's signature and its
    /// calldata, from the contract running to itself; or with `None` returns at once. A
    /// call too deep to start returns at once too, as a failed one would.
    pub(super) fn execute(
        &mut self,
        pool: &mut ExprPool,
        ret: Ret,
        call: Option<CalldataChoice>,
    ) -> Result<(), Exit> {
        // A call too deep to start is recorded as none, so the counterexample doesn't show
        // a call that never ran.
        let call = call.filter(|_| self.callers.len() < CALL_DEPTH_LIMIT);
        let bytes = call.as_ref().map(|call| call.bytes.to_vec());
        self.created.push_back(Created::Reentry {
            call: call.map(|call| (call.signature, call.bytes)),
            bounded: false,
        });
        let program = self.world.code.get(&self.frame.call.account).map(Rc::clone);
        let (Some(bytes), Some(program)) = (bytes, program) else {
            self.cheat_return(pool, ret, Vec::new(), true)?;
            self.frame.index += 1;
            return Ok(());
        };
        let current = &self.frame.call;
        let callee = Call {
            account: current.account,
            code: current.account,
            address: current.address,
            caller: current.address,
            origin: current.origin,
            callvalue: Word::Concrete(U256::ZERO),
            calldata: CallInput::from_bytes(bytes),
            is_static: current.is_static,
            most_gas: current.most_gas,
        };
        let world = self.world.clone();
        self.reentries += 1;
        self.enter(Frame::new(program, callee), Resume::Execute, world, false);
        Ok(())
    }

    /// A Foundry cheat only the host runs, which takes concrete arguments, but for `envOr`'s
    /// default ([`Self::env_or_symbolic`]).
    fn host_cheat(
        &mut self,
        pool: &mut ExprPool,
        host: &dyn Host,
        to: Address,
        selector: [u8; 4],
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let unsupported = Exit::Stuck(StuckReason::UnsupportedCheatcode {
            address: to,
            selector,
        });
        if !host.runs_cheat(selector) {
            return Err(unsupported);
        }
        let Some(concrete) = concrete_bytes(args) else {
            return self.env_or_symbolic(pool, host, selector, args, ret);
        };
        match host.cheat(selector, &concrete) {
            Some(Ok(data)) => self.cheat_return(pool, ret, bytes_of(data), true),
            Some(Err(data)) => self.cheat_return(pool, ret, bytes_of(data), false),
            None => Err(unsupported),
        }
    }

    /// `envOr(name, default)` with a static default, the second head word, symbolic:
    /// whether the default is returned depends only on whether the variable is set, so the
    /// host runs the cheat with the default zeroed.
    fn env_or_symbolic(
        &mut self,
        pool: &mut ExprPool,
        host: &dyn Host,
        selector: [u8; 4],
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let stuck = || Exit::Stuck(StuckReason::SymbolicCheatArgument);
        let mut zeroed = args.to_vec();
        for byte in zeroed.iter_mut().skip(32).take(32) {
            *byte = Byte::Concrete(0);
        }
        let zeroed = concrete_bytes(&zeroed).ok_or_else(stuck)?;
        match host.env_or(selector, &zeroed).ok_or_else(stuck)? {
            EnvOr::Returns(data) => self.cheat_return(pool, ret, bytes_of(data), true),
            EnvOr::Reverts(data) => self.cheat_return(pool, ret, bytes_of(data), false),
            EnvOr::Default(ty) => {
                let default = arg(pool, args, 1);
                let decoded = match ty {
                    EnvType::Bool => {
                        let cond = nonzero(pool, default);
                        let (one, zero) = (pool.word(U256::from(1u8)), pool.word(U256::ZERO));
                        let bit = well_sorted(pool.ite(cond, one, zero));
                        Word::from_expr(pool, bit)
                    }
                    EnvType::Address => account_key(pool, default),
                    EnvType::Word => default,
                };
                let data = word::to_bytes(pool, decoded);
                self.cheat_return(pool, ret, data, true)
            }
        }
    }

    /// Kontrol's `kevm.fresh*` cheat `fresh`, whose value is named by its last argument if
    /// `named`, as Kontrol names it otherwise.
    fn kevm_fresh(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        fresh: Kevm,
        named: bool,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        let sized = matches!(fresh, Kevm::UInt | Kevm::Bytes);
        let name = if named {
            symbol_name(&string_arg(pool, args, usize::from(sized))?)
        } else {
            "kevm_fresh".to_owned()
        };
        let (value, cond) = match fresh {
            Kevm::UInt => {
                let bytes = arg(pool, args, 0);
                if let Some(bytes) = bytes.concrete() {
                    let width = u16::try_from(bytes)
                        .ok()
                        .filter(|bytes| (1..=32).contains(bytes))
                        .and_then(|bytes| Width::new(bytes * 8))
                        .ok_or(Exit::Stuck(StuckReason::InvalidCheatArgument))?;
                    (self.fresh_extended(pool, &name, width), None)
                } else {
                    // A word whose bits from 8n up are clear: a shift by 256 clears every
                    // bit, so `n = 32` leaves it unbounded. Kontrol doesn't run the cheat
                    // for `n` outside 1..=32, so those paths are assumed away.
                    let var = self.fresh_input(pool, &name, Sort::BitVec(Width::WORD));
                    self.created.push_back(Created::Var(var));
                    let n = bytes.expr(pool);
                    let shift = word::bin(pool, BinOp::Shl, Word::Concrete(U256::from(3)), bytes);
                    let high = word::bin(pool, BinOp::Shr, shift, Word::from_expr(pool, var));
                    let set = nonzero(pool, high);
                    let fits = well_sorted(pool.not(set));
                    let one = pool.word(U256::from(1));
                    let below = well_sorted(pool.bin(BinOp::Sub, n, one));
                    let max = pool.word(U256::from(32));
                    let in_range = well_sorted(pool.ult(below, max));
                    (var, Some(well_sorted(pool.and(fits, in_range))))
                }
            }
            Kevm::Bool => (self.fresh_extended(pool, &name, width(1)), None),
            Kevm::Address => {
                let value = self.fresh_extended(pool, &name, Width::ADDRESS);
                let test = self
                    .callers
                    .front()
                    .map_or(&self.frame, |caller| &caller.frame)
                    .call
                    .account;
                let mut cond = None;
                for excluded in [test, CHEATCODES] {
                    let excluded = pool.word(U256::from_be_slice(excluded.as_slice()));
                    let same = well_sorted(pool.eq(value, excluded));
                    let other = well_sorted(pool.not(same));
                    cond = Some(match cond {
                        Some(cond) => well_sorted(pool.and(cond, other)),
                        None => other,
                    });
                }
                (value, cond)
            }
            Kevm::Bytes => {
                let data = self.fresh_bytes(pool, config, args, &name)?;
                return self.cheat_return(pool, ret, data, true);
            }
        };
        let value = Word::from_expr(pool, value);
        let data = word::to_bytes(pool, value);
        self.cheat_return(pool, ret, data, true)?;
        Ok(match cond {
            Some(cond) => Next::Assume { cond, own: true },
            None => Next::Continue,
        })
    }

    /// Fresh `bytes` named `name`, as many as the first of `args`, ABI-encoded.
    fn fresh_bytes(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        args: &[Byte],
        name: &str,
    ) -> Result<Vec<Byte>, Exit> {
        let size = concrete_arg(pool, args, 0)?;
        // Past the memory cap, the bytes couldn't be copied anywhere.
        let size = usize::try_from(size)
            .ok()
            .filter(|&size| size <= config.memory_limit.get())
            .ok_or(Exit::Halt(Halt::MemoryLimit))?;
        let array = self.fresh_input(pool, name, CALLDATA);
        self.created.push_back(Created::Bytes { array, size });
        let mut bytes = Vec::with_capacity(size);
        for index in 0..size {
            let index = pool.word(U256::from(index));
            let byte = well_sorted(pool.select(array, index));
            bytes.push(word::byte_of(pool, byte));
        }
        Ok(encode_bytes(&bytes))
    }

    /// The variable a cheat that makes one gives, to be added to [`Machine::created`]: the
    /// transaction's paths that made as many values before share it, as they do the calls a host
    /// offers ([`super::Tx::offers`]), so ones that split before the cheat may merge after.
    fn fresh_input(&self, pool: &mut ExprPool, name: &str, sort: Sort) -> ExprId {
        let key = (self.created.len(), name.to_owned(), sort);
        *(self.tx.inputs.borrow_mut().entry(key)).or_insert_with(|| pool.fresh_var(name, sort))
    }

    /// A fresh variable `width` bits wide, as a word with the bits above it zero.
    fn fresh_extended(&mut self, pool: &mut ExprPool, name: &str, width: Width) -> ExprId {
        let var = self.fresh_input(pool, name, Sort::BitVec(width));
        self.created.push_back(Created::Var(var));
        well_sorted(pool.zero_extend(256 - width.bits(), var))
    }

    /// Ends the cheat's call: `data` is what it returned, or reverted with if not `success`.
    pub(super) fn cheat_return(
        &mut self,
        pool: &mut ExprPool,
        ret: Ret,
        data: Vec<Byte>,
        success: bool,
    ) -> Result<Next, Exit> {
        let data = ReturnData::Bytes(data);
        self.copy_out(pool, ret.offset, ret.size, &data);
        self.frame.returndata = data;
        self.push_value(U256::from(u8::from(success)))?;
        Ok(Next::Continue)
    }

    /// `deployCode`: runs an artifact's creation code with `args` appended, as a `CREATE`
    /// (or a `CREATE2` with `salt`) from the frame that called it, or from its prank. The
    /// cheat returns the new address, or reverts with what the initcode reverted with.
    #[expect(
        clippy::too_many_arguments,
        reason = "the call's inputs, each needed here"
    )]
    fn deploy_code(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        host: &dyn Host,
        args: &[Byte],
        [with_args, with_value, with_salt, is_static]: [bool; 4],
        ret: Ret,
        pc: Pc,
    ) -> Result<Next, Exit> {
        let name = string_arg(pool, args, 0)?;
        let mut code = bytes_of(
            host.artifact(&name)
                .ok_or(Exit::Stuck(StuckReason::MissingArtifact(name)))?,
        );
        let mut index = 1;
        if with_args {
            code.extend(dynamic_arg(pool, args, index)?);
            index += 1;
        }
        let value = if with_value {
            index += 1;
            concrete_arg(pool, args, index - 1)?
        } else {
            U256::ZERO
        };
        if is_static {
            return self.cheat_return(pool, ret, Vec::new(), false);
        }
        if code.len() > config.initcode_size_limit() {
            let refusal = cheatcode_error("vm.deployCode: initcode size limit exceeded");
            return self.cheat_return(pool, ret, refusal, false);
        }
        let (sender, caller) = match self.creator(pool)? {
            Ok(creator) => creator,
            Err(next) => return Ok(next),
        };
        let target = if with_salt {
            let salt = arg(pool, args, index);
            self.create2_target(pool, caller, salt, &code)?
        } else {
            self.create_target(pool, sender)?
        };
        let target = match self.deploy_target(pool, sender, target) {
            Ok(target) => target,
            Err(next) => return Ok(next),
        };
        let enough = match self.balance(pool, self.world.account_word(sender))? {
            Word::Concrete(balance) => balance >= value,
            Word::Symbolic(_) if value.is_zero() => true,
            Word::Symbolic(_) => return Err(Exit::Stuck(StuckReason::SymbolicCheatArgument)),
        };
        if !enough || self.callers.len() >= CALL_DEPTH_LIMIT {
            // forge spends the prank on a create that fails before its initcode runs too, and
            // its `create_end` ends a `vm.prank`.
            self.spend_prank();
            self.end_call_prank();
            return self.cheat_return(pool, ret, Vec::new(), false);
        }
        let value = Word::Concrete(value);
        // As in forge (checked with forge 1.8.5), a prank picks who deploys and is spent.
        let origin = self.spend_prank().and_then(|prank| prank.origin);
        let origin = origin.unwrap_or(self.frame.call.origin);
        let Some((address, frame, world)) =
            self.begin_create(pool, sender, caller, origin, value, &code, target)?
        else {
            self.end_call_prank();
            return self.cheat_return(pool, ret, Vec::new(), false);
        };
        let isolated = self.isolates(config);
        self.enter(
            frame,
            Resume::DeployCode {
                address,
                pc,
                ret,
                create2: with_salt,
            },
            world,
            isolated,
        );
        Ok(Next::Called)
    }
}

fn bytes_of(data: Vec<u8>) -> Vec<Byte> {
    data.into_iter().map(Byte::Concrete).collect()
}

impl Machine {
    /// The accounts at the first two address arguments, or the condition to split on first.
    /// An address that is no account's becomes a new account there, as forge loads it.
    fn account_args(
        &mut self,
        pool: &mut ExprPool,
        args: &[Byte],
    ) -> Result<Result<(Address, Address), ExprId>, Exit> {
        let (first, second) = (arg(pool, args, 0), arg(pool, args, 1));
        let first = match self.resolve(pool, first, Lookup::Nonce)? {
            Ok(first) => first,
            Err(cond) => return Ok(Err(cond)),
        };
        let second = match self.resolve(pool, second, Lookup::Nonce)? {
            Ok(second) => second,
            Err(cond) => return Ok(Err(cond)),
        };
        let [first, second] = [first, second].map(|account| match account {
            Resolved::Account(account) => account,
            Resolved::Fresh(address) => {
                let id = self.world.next_id();
                self.world.symbolic.insert(id, address);
                id
            }
        });
        Ok(Ok((first, second)))
    }

    /// `cloneAccount(source, target)`, as forge 1.8.6 runs it: `target` gets `source`'s
    /// code (none if it has none), balance and nonce, and its value at each slot the
    /// transaction has loaded of it, which is what forge's journal holds; `target`'s other
    /// slots stay.
    fn clone_account(
        &mut self,
        pool: &mut ExprPool,
        source: Address,
        target: Address,
    ) -> Result<(), Exit> {
        let code = self
            .world
            .code
            .get(&source)
            .cloned()
            .unwrap_or_else(|| Rc::new(Program::decode(&[])));
        self.world.code.insert(target, code);
        let balance = self.balance(pool, self.world.account_word(source))?;
        let key = self.world.account_word(target);
        self.world.balances.store(key, balance);
        let nonce = self.world.nonce(source);
        self.world.nonces.insert(target, nonce);
        self.copy_loaded(pool, source, target)
    }

    /// `copyStorage(from, to)`, as forge 1.10.1 runs it: each slot of `from` loaded in the
    /// transaction is stored in `to`, whose other slots stay, and a copy of arbitrary storage
    /// reads the source's generated values.
    fn copy_storage(
        &mut self,
        pool: &mut ExprPool,
        from: Address,
        to: Address,
    ) -> Result<(), Exit> {
        self.world.exist(to);
        self.copy_loaded(pool, from, to)?;
        self.mark_copy(from, to);
        Ok(())
    }

    /// Stores at `to` the value of each slot of `from` the transaction has loaded, loading
    /// it there too.
    fn copy_loaded(&mut self, pool: &mut ExprPool, from: Address, to: Address) -> Result<(), Exit> {
        for slot in self.world.warm.slots(from) {
            let value = match self.world.storage.get(&from) {
                Some(storage) => storage.load(
                    pool,
                    slot,
                    &mut alias::PathFacts::shared(&self.constraints, &self.bounds),
                )?,
                None => Word::Concrete(U256::ZERO),
            };
            self.world
                .storage
                .entry(to)
                .or_insert_with(Storage::zero)
                .store(slot, value);
            self.world.warm.touch(to, slot);
        }
        Ok(())
    }

    /// `blobhashes`: from Cancun on, what `BLOBHASH` reads from here on.
    fn set_blob_hashes(
        &mut self,
        pool: &mut ExprPool,
        args: &[Byte],
        ret: Ret,
    ) -> Result<Next, Exit> {
        if self.hardfork < Hardfork::Cancun {
            let message = table::blob_hashes_before_cancun("blobhashes");
            return self.cheat_return(pool, ret, cheatcode_error(&message), false);
        }
        let bytes = sequence_arg(pool, args, 0, 32)?;
        let hashes = bytes
            .chunks(32)
            .map(|hash| word::from_bytes(pool, hash))
            .collect();
        self.blob_hashes = Some(hashes);
        self.cheat_return(pool, ret, Vec::new(), true)
    }

    /// `getBlobhashes`: from Cancun on, what `blobhashes` set, else none.
    fn get_blob_hashes(&mut self, pool: &mut ExprPool, ret: Ret) -> Result<Next, Exit> {
        if self.hardfork < Hardfork::Cancun {
            let message = table::blob_hashes_before_cancun("getBlobhashes");
            return self.cheat_return(pool, ret, cheatcode_error(&message), false);
        }
        let hashes = self.blob_hashes.clone().unwrap_or_default();
        let head = [U256::from(32u8), U256::from(hashes.len())].map(Word::Concrete);
        let returned = head
            .iter()
            .chain(hashes.iter())
            .flat_map(|&word| word::to_bytes(pool, word))
            .collect();
        self.cheat_return(pool, ret, returned, true)
    }
}
