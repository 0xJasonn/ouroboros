//! The `fast` stream: each section of the code with its stack shuffles resolved ahead of
//! time, as evm2's JIT does with its section-local virtual stack.
//!
//! Inside a section, translation keeps where each stack item is: a stack slot, relative to
//! the height the section started at, or a pushed constant. `PUSH`, `DUP`, `SWAP` and `POP`
//! only change that record and emit nothing. The instructions [`slots`] lists read their
//! operands from the slots the record names and write their result to a slot nothing else
//! is in. Before any other instruction, and at the section's end, the stack is written back
//! as the code left it: moves, exchanges for cycles, then constants, then one height
//! change. A section ends wherever `run` can enter the code, so it runs from its start
//! with the height that the section's check admitted.
//!
//! Every slot written is one the original code has an item in at that point (its result
//! goes to a free slot below the original height), so a section admitted by its heights
//! stays inside the stack. A section whose slots don't fit an `i8` is copied as it is.
//!
//! A section that jumps to a known `JUMPDEST` grows into a trace: translation goes on at the
//! target with the record as it is, instead of writing the stack back and jumping. The target
//! keeps its own translation for every other way in, so this duplicates its code. Solidity's
//! internal calls push their return address as a constant, so the return `JUMP` is known as
//! well and the trace goes on at the return site; after a branch, the constants the
//! write-back put in their slots stay known for this. A trace stops at a jump to a
//! `JUMPDEST` it has entered (a loop still writes back once per iteration), at anything that
//! leaves `run`, and past [`TRACE_LIMIT`] instructions. It is entered with the heights of
//! its whole path, and the jumps it folded are counted where it is left (see [`TARGET`]).

use fixedbitset::FixedBitSet;

use crate::code::{
    Inst, NONE, Op, TARGET, immediate, index, leaves_run, signed_arg, slots, swapped,
};

pub(crate) struct Fast {
    pub(crate) insts: Vec<Inst>,
    pub(crate) orig: Vec<u32>,
    pub(crate) of: Vec<u32>,
    pub(crate) folded: Vec<u8>,
    /// For each instruction, the static gas of the instructions of `insts` it stands for:
    /// itself and those translated into nothing just before it, and for a section's last
    /// instruction those translated into nothing after it too.
    pub(crate) gas: Vec<u32>,
    /// For each instruction, the part of its `gas` that is for instructions after it.
    pub(crate) after: Vec<u32>,
    /// Each `PushJumpEq`, by index in order, with the instruction of `insts` its `EQ` is.
    pub(crate) eqs: Vec<(u32, u32)>,
    /// Each section that grew into a trace, with the instructions of `insts` it runs, in
    /// order.
    pub(crate) traces: Vec<(usize, Vec<u32>)>,
}

/// A trace that has run this many instructions of `insts` stops at its next jump or
/// fall-through.
const TRACE_LIMIT: usize = 128;

/// Where a stack item is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Loc {
    Slot(i32),
    /// A constant, by the `PUSH` (an index into `insts`) that pushed it.
    Const(usize),
}

/// The stack of a section being translated: the items from `low` up to the top, by slot
/// relative to the section's start. Below `low` the stack is as the section found it.
struct VStack {
    low: i32,
    items: Vec<Loc>,
}

impl VStack {
    fn new() -> Self {
        Self {
            low: 0,
            items: Vec::new(),
        }
    }

    fn top(&self) -> i32 {
        self.low + wide(self.items.len())
    }

    /// Tracks the items down to slot `slot`.
    fn reach(&mut self, slot: i32) {
        if slot < self.low {
            let below = (slot..self.low).map(Loc::Slot);
            self.items.splice(0..0, below);
            self.low = slot;
        }
    }

    /// The position of the item `depth` below the top.
    fn position(&mut self, depth: usize) -> usize {
        let slot = self.top() - 1 - wide(depth);
        self.reach(slot);
        usize::try_from(slot - self.low).unwrap_or(0)
    }

    fn pop(&mut self) -> Loc {
        let at = self.position(0);
        let loc = self.items.get(at).copied().unwrap_or(Loc::Slot(0));
        self.items.truncate(at);
        loc
    }

    fn used(&self, slot: i32, also: &[i32]) -> bool {
        self.items.contains(&Loc::Slot(slot)) || also.contains(&slot)
    }

    /// A slot no item is in and not in `also`, below `top`: `preferred` if it is free.
    fn free(&self, preferred: i32, top: i32, also: &[i32]) -> Option<i32> {
        if preferred >= self.low && preferred < top && !self.used(preferred, also) {
            return Some(preferred);
        }
        (self.low..top).find(|&slot| !self.used(slot, also))
    }
}

/// Stack depths here are at most the stack limit.
fn wide(n: usize) -> i32 {
    i32::try_from(n).unwrap_or(i32::MAX)
}

fn slot(n: i32) -> Option<i8> {
    i8::try_from(n).ok()
}

/// Where slot `s` is in [`Section::values`].
fn value_at(s: i32) -> Option<usize> {
    usize::try_from(i32::from(slot(s)?) - i32::from(i8::MIN)).ok()
}

/// A constant's `PUSH` written to slot `d`.
fn constant(push: Inst, d: i8) -> Inst {
    let op = if push.op == Op::PushSmall {
        Op::ConstSmall
    } else {
        Op::ConstWide
    };
    Inst {
        d,
        ..Inst::new(op, push.arg)
    }
}

/// A word a section computes with, named the same way in every translation of the section:
/// by the instruction that made it (its position in the section's path), or by the slot it
/// was in when the section (or the part after a write-back, its `epoch`) began.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Input { epoch: u32, slot: i32 },
    Made(usize),
    Const(usize),
}

/// What one translation of a section learns about its values, for the next one.
#[derive(Default)]
struct Plan {
    /// The slot the write-back moved each instruction's result to.
    hints: Vec<(usize, i32)>,
    /// The last instruction that reads each value as an operand.
    reads: Vec<(Value, usize)>,
    /// Values a write-back keeps, or a branch reads after one.
    survives: Vec<Value>,
}

impl Plan {
    fn hint(&self, orig: usize) -> Option<i32> {
        self.hints
            .iter()
            .find(|&&(k, _)| k == orig)
            .map(|&(_, s)| s)
    }

    fn read(&mut self, value: Value, orig: usize) {
        match self.reads.iter_mut().find(|(v, _)| *v == value) {
            Some((_, last)) => *last = (*last).max(orig),
            None => self.reads.push((value, orig)),
        }
    }

    /// Whether nothing needs `value` once the instruction at `orig` has read its operands.
    fn dead_after(&self, value: Value, orig: usize) -> bool {
        !self.survives.contains(&value)
            && self
                .reads
                .iter()
                .find(|(v, _)| *v == value)
                .is_none_or(|&(_, last)| last <= orig)
    }

    fn clear(&mut self) {
        self.hints.clear();
        self.reads.clear();
        self.survives.clear();
    }
}

/// `inst` with the jumps it stands for in its `arg`: itself, and the `folded` before it.
fn counted(mut inst: Inst, folded: u8) -> Inst {
    let jumps = u32::from(folded) + 1;
    if matches!(
        inst.op,
        Op::PushJump | Op::PushJumpI | Op::PushJumpZ | Op::PushJumpEq
    ) {
        inst.arg = inst.arg.min(TARGET) | jumps << 24;
    } else if matches!(inst.op, Op::Jump | Op::JumpI) {
        inst.arg = jumps;
    } else if inst.op == Op::Goto {
        inst.arg = inst.arg.min(TARGET) | u32::from(folded) << 24;
    }
    inst
}

/// Whether the instruction after `op` may run next.
fn falls_through(op: Op) -> bool {
    !(leaves_run(op)
        || matches!(
            op,
            Op::Stop | Op::Return | Op::Revert | Op::SelfDestruct | Op::Jump | Op::PushJump
        ))
}

struct Section<'a> {
    insts: &'a [Inst],
    /// Each instruction's static gas.
    gas: &'a [u16],
    /// The static gas of the instructions translated since the last one emitted.
    pending: u32,
    /// The gas [`Section::finish`] gave the last instruction for those after it.
    after: u32,
    /// For each byte offset, the index of the `JUMPDEST` there, or [`NONE`].
    dests: &'a [u32],
    starts: &'a FixedBitSet,
    /// Whether the section may grow into a trace.
    tracing: bool,
    /// The instructions of `insts` translated so far, in order.
    path: Vec<u32>,
    /// The jumps the trace folded so far.
    folded: u8,
    /// The sections the trace has run, by start: a jump or fall-through to one stops it.
    entered: Vec<usize>,
    /// Slots known to hold a constant (by its push) since the last branch.
    placed: Vec<(i32, usize)>,
    /// The constants the last write-back left in their slots, by slot after it.
    carry: Vec<(i32, usize)>,
    stack: VStack,
    out: Vec<(Inst, u32, u8, u32)>,
    /// Each `PushJumpEq` in `out`, by position, with the instruction of `insts` its `EQ` is.
    eqs: Vec<(usize, u32)>,
    /// From an earlier translation of the section: where results should go, and which values
    /// are dead when.
    plan: Plan,
    /// The same, found by this translation.
    seen: Plan,
    /// The value in each slot written since the last write-back, by slot from `i8::MIN` (a
    /// slot written fits an `i8`), with the `written` it was written at; any other slot
    /// holds its `Value::Input`.
    values: Vec<(u32, Value)>,
    /// Counts the write-backs of every translation, so that a value written before the last
    /// one is stale.
    written: u32,
    /// Write-backs so far.
    epoch: u32,
    /// A write-back's moves and constants, kept for their capacity.
    moves: Vec<(i32, i32)>,
    consts: Vec<(i32, usize)>,
}

impl<'a> Section<'a> {
    fn new(insts: &'a [Inst], gas: &'a [u16], dests: &'a [u32], starts: &'a FixedBitSet) -> Self {
        Self {
            insts,
            gas,
            pending: 0,
            after: 0,
            dests,
            starts,
            tracing: false,
            path: Vec::new(),
            folded: 0,
            entered: Vec::new(),
            placed: Vec::new(),
            carry: Vec::new(),
            stack: VStack::new(),
            out: Vec::new(),
            eqs: Vec::new(),
            plan: Plan::default(),
            seen: Plan::default(),
            values: vec![(0, Value::Made(0)); 256],
            written: 1,
            epoch: 0,
            moves: Vec::new(),
            consts: Vec::new(),
        }
    }

    fn emit(&mut self, inst: Inst, orig: usize) {
        let gas = std::mem::take(&mut self.pending);
        self.out
            .push((counted(inst, self.folded), index(orig), self.folded, gas));
    }

    /// Instruction `k` of `insts` is translated next.
    fn step(&mut self, k: usize) {
        self.path.push(index(k));
        self.pending += u32::from(self.gas.get(k).copied().unwrap_or(0));
    }

    /// Gives the gas of instructions translated into nothing at the end to the last one
    /// emitted, or to a new instruction that does nothing if none was. The last one keeps it
    /// as gas for after it: an instruction that reads evm2's remaining gas, such as `GAS`,
    /// must not count it as spent.
    fn finish(&mut self, orig: usize) {
        if self.pending == 0 {
            return;
        }
        match self.out.last_mut() {
            Some(last) => {
                self.after = std::mem::take(&mut self.pending);
                last.3 += self.after;
            }
            None => self.emit(Inst::new(Op::Height, 0), orig),
        }
    }

    /// Where the section that `k` is in ends.
    fn end(&self, k: usize) -> usize {
        (k + 1..self.insts.len())
            .find(|&e| e >= self.starts.len() || self.starts.contains(e))
            .unwrap_or(self.insts.len())
    }

    /// Slot `s` is written: it no longer holds a known constant.
    fn clobber(&mut self, s: i32) {
        self.placed.retain(|&(q, _)| q != s);
    }

    /// Whether pushes `a` and `b` push the same word.
    fn same(&self, a: usize, b: usize) -> bool {
        let push = |k: usize| self.insts.get(k).map(|i| (i.op, i.arg));
        a == b || push(a) == push(b)
    }

    /// The instruction of `insts` a jump to the constant pushed by `push` goes to: a wide
    /// constant is past any code.
    fn const_target(&self, push: usize) -> u32 {
        let pc = self.insts.get(push).filter(|push| push.op == Op::PushSmall);
        pc.map_or(NONE, |pc| {
            self.dests.get(pc.arg as usize).copied().unwrap_or(NONE)
        })
    }

    /// The `JUMPDEST` that the trace goes on at instead of running `inst`, a jump: one it
    /// hasn't entered, while it is short enough.
    fn followed(&mut self, inst: Inst) -> Option<usize> {
        if !self.tracing || self.path.len() >= TRACE_LIMIT {
            return None;
        }
        let target = if inst.op == Op::PushJump {
            inst.arg
        } else if inst.op == Op::Jump {
            let at = self.stack.position(0);
            match self.stack.items.get(at) {
                Some(&Loc::Const(push)) => self.const_target(push),
                Some(Loc::Slot(_)) | None => return None,
            }
        } else {
            return None;
        };
        let target = target as usize;
        (target != NONE as usize && !self.entered.contains(&target)).then_some(target)
    }

    /// After a branch the trace goes on past: the constants its write-back put in place stay
    /// on the record, so a later jump to one is known, and stay in place until written over.
    fn carry_constants(&mut self) -> Option<()> {
        std::mem::swap(&mut self.placed, &mut self.carry);
        self.carry.clear();
        for &(s, push) in &self.placed {
            self.stack.reach(s);
            let at = usize::try_from(s - self.stack.low).ok()?;
            *self.stack.items.get_mut(at)? = Loc::Const(push);
        }
        Some(())
    }

    fn value(&self, s: i32) -> Value {
        match value_at(s).and_then(|at| self.values.get(at)) {
            Some(&(written, v)) if written == self.written => v,
            Some(_) | None => Value::Input {
                epoch: self.epoch,
                slot: s,
            },
        }
    }

    fn holds(&mut self, s: i32, value: Value) {
        debug_assert!(slot(s).is_some(), "a slot written fits an `i8`");
        let written = self.written;
        if let Some(entry) = value_at(s).and_then(|at| self.values.get_mut(at)) {
            *entry = (written, value);
        }
    }

    /// Every slot holds its `Value::Input` again.
    fn forget_values(&mut self) {
        self.written = self.written.wrapping_add(1);
        if self.written == 0 {
            self.values.fill((0, Value::Made(0)));
            self.written = 1;
        }
    }

    /// The slot for the result of the instruction at path position `orig`, below `top` (the height after
    /// it): where the earlier translation's write-back moved it, if that slot is free or holds
    /// a value nothing reads after this instruction or keeps; else the top slot or the
    /// lowest free one. A wrong plan costs a move, never a value: a value is only written
    /// over where the plan says it is dead, and every translation names values alike.
    fn result_slot(&mut self, orig: usize, top: i32) -> Option<i32> {
        if let Some(s) = self.plan.hint(orig).filter(|&s| s < top) {
            let dead = self.plan.dead_after(self.value(s), orig);
            if s < self.stack.low {
                if dead {
                    self.stack.reach(s);
                    return Some(s);
                }
            } else if dead || !self.stack.used(s, &[]) {
                return Some(s);
            }
        }
        self.stack.free(top - 1, top, &[])
    }

    /// Writes constant `loc` to a free slot, for the instruction `orig` at path position
    /// `step` that reads it, keeping clear of the operand slots `taken`.
    fn place(
        &mut self,
        loc: Loc,
        (orig, step): (usize, usize),
        top: i32,
        taken: &[i32],
    ) -> Option<i32> {
        match loc {
            Loc::Slot(s) => {
                self.seen.read(self.value(s), step);
                Some(s)
            }
            Loc::Const(push) => {
                let s = self.stack.free(top - 1, top, taken)?;
                let inst = self.insts.get(push).copied()?;
                self.clobber(s);
                self.emit(constant(inst, slot(s)?), orig);
                self.holds(s, Value::Const(push));
                Some(s)
            }
        }
    }

    /// Writes the stack back as the code left it, for the instruction at `orig`.
    fn materialize(&mut self, orig: usize) -> Option<()> {
        let top = self.write_back(orig, 0)?;
        if top != 0 {
            self.emit(Inst::new(Op::Height, signed_arg(top)), orig);
        }
        Some(())
    }

    /// The slot of the top item, for a jump that reads it there after the stack below it
    /// is written back: `None` if it is a constant, or in a slot the write-back changes.
    fn kept_top(&mut self) -> Option<i32> {
        let at = self.stack.position(0);
        let Some(&Loc::Slot(kept)) = self.stack.items.get(at) else {
            return None;
        };
        self.kept(kept, at).then_some(kept)
    }

    /// Whether writing back the items below position `at` leaves slot `s` as it is.
    fn kept(&self, s: i32, at: usize) -> bool {
        let below = self.stack.items.get(..at).unwrap_or_default();
        !(self.stack.low..)
            .zip(below)
            .any(|(p, &loc)| p == s && loc != Loc::Slot(p))
    }

    /// A branch on the top item that takes its condition from the instruction just emitted
    /// instead: `ISZERO` (or two of them) or `EQ` whose result nothing else reads, with
    /// operands the write-back leaves in place. Drops that instruction and returns the
    /// branch, its slots, and for an `EQ` the instruction of `insts` it was ([`NONE`] else).
    fn condition(&mut self) -> Option<(Op, i32, i32, u32)> {
        let at = self.stack.position(0);
        let cond = match self.stack.items.get(at) {
            Some(&Loc::Slot(cond)) => cond,
            Some(Loc::Const(_)) | None => return None,
        };
        let (mut op, mut a, mut b, mut eq) = (Op::PushJumpI, cond, 0, NONE);
        loop {
            // The branch pops the top item, so it doesn't count.
            let only = !(0..)
                .zip(&self.stack.items)
                .any(|(p, &l)| p != at && l == Loc::Slot(a));
            let Some(&(last, _, _, _)) = self.out.last() else {
                break;
            };
            if !only || i32::from(last.d) != a {
                break;
            }
            let (next, x, y) = if last.op == Op::IsZero && op == Op::PushJumpI {
                (Op::PushJumpZ, last.a, 0)
            } else if last.op == Op::IsZero && op == Op::PushJumpZ {
                (Op::PushJumpI, last.a, 0)
            } else if last.op == Op::Eq && op == Op::PushJumpI {
                (Op::PushJumpEq, last.a, last.b)
            } else {
                break;
            };
            let (x, y) = (i32::from(x), i32::from(y));
            if !self.kept(x, at) || (next == Op::PushJumpEq && !self.kept(y, at)) {
                break;
            }
            if let Some((_, orig, _, gas)) = self.out.pop() {
                self.pending += gas;
                if next == Op::PushJumpEq {
                    eq = orig;
                }
            }
            (op, a, b) = (next, x, y);
        }
        (op != Op::PushJumpI || a != cond).then_some((op, a, b, eq))
    }

    /// Writes back all but the top `keep` items, as [`Self::materialize`] does, and returns
    /// how far the height moves, which the caller applies.
    fn write_back(&mut self, orig: usize, keep: usize) -> Option<i32> {
        let low = self.stack.low;
        let below = self.stack.items.len().checked_sub(keep)?;
        let mut moves = std::mem::take(&mut self.moves);
        let mut consts = std::mem::take(&mut self.consts);
        moves.clear();
        consts.clear();
        for (p, loc) in (low..).zip(self.stack.items.get(..below)?.iter().copied()) {
            match loc {
                Loc::Slot(s) if s == p => {}
                Loc::Slot(s) => moves.push((p, s)),
                Loc::Const(push) => consts.push((p, push)),
            }
        }
        for at in 0..self.stack.items.len() {
            if let Some(&Loc::Slot(s)) = self.stack.items.get(at) {
                let value = self.value(s);
                self.seen.survives.push(value);
            }
        }
        for &(p, s) in &moves {
            if let Value::Made(k) = self.value(s) {
                self.seen.hints.push((k, p));
            }
        }
        let top = self.stack.top() - wide(keep);
        self.carry.clear();
        self.carry
            .extend(consts.iter().map(|&(p, push)| (p - top, push)));
        while !moves.is_empty() {
            let ready = moves
                .iter()
                .position(|&(d, _)| !moves.iter().any(|&(_, s)| s == d));
            if let Some(k) = ready {
                let (d, s) = moves.remove(k);
                self.clobber(d);
                let inst = Inst {
                    d: slot(d)?,
                    a: slot(s)?,
                    ..Inst::new(Op::Move, 0)
                };
                self.emit(inst, orig);
            } else {
                // Only cycles are left: exchanging a move's two slots does it, and the
                // others' sources follow the words.
                let (d, s) = moves.remove(0);
                self.clobber(d);
                self.clobber(s);
                let inst = Inst {
                    a: slot(d)?,
                    b: slot(s)?,
                    ..Inst::new(Op::Exchange, 0)
                };
                self.emit(inst, orig);
                for (_, source) in &mut moves {
                    if *source == d {
                        *source = s;
                    } else if *source == s {
                        *source = d;
                    }
                }
                moves.retain(|&(d, s)| d != s);
            }
        }
        for &(p, push) in &consts {
            let in_place = self
                .placed
                .iter()
                .any(|&(q, c)| q == p && self.same(c, push));
            if !in_place {
                let push = self.insts.get(push).copied()?;
                self.emit(constant(push, slot(p)?), orig);
            }
        }
        self.moves = moves;
        self.consts = consts;
        self.placed.clear();
        self.stack.low = 0;
        self.stack.items.clear();
        // The height moves, so slots after this count from the new one.
        self.forget_values();
        self.epoch += 1;
        Some(top)
    }

    /// A jump that reads its target or condition from the top item's slot (or a branch
    /// that [`Self::condition`] fuses with its condition) and moves the height itself (by
    /// `d`), after the rest is written back; `false` if it can't.
    fn fused_jump(&mut self, inst: Inst, k: usize) -> Option<bool> {
        if inst.op == Op::Jump {
            let at = self.stack.position(0);
            if let Some(&Loc::Const(push)) = self.stack.items.get(at) {
                // A pushed target that isn't next to its jump: as `PUSH JUMP`, the target
                // decoded here (a wide constant is past any code).
                let target = self.const_target(push);
                self.stack.pop();
                let top = self.write_back(k, 0)?;
                let d = slot(top)?;
                self.emit(
                    Inst {
                        d,
                        ..Inst::new(Op::PushJump, target)
                    },
                    k,
                );
                // Stepped over, as the jump after a fused push.
                self.emit(inst, k);
                return Some(true);
            }
        }
        let reads_top = matches!(inst.op, Op::PushJumpI | Op::Jump);
        let fused = if inst.op == Op::PushJumpI {
            self.condition()
        } else {
            None
        };
        let (op, a, b, eq) = match fused {
            Some(fused) => fused,
            None if reads_top => match self.kept_top() {
                Some(kept) => (inst.op, kept, 0, NONE),
                None => return Some(false),
            },
            None => (inst.op, 0, 0, NONE),
        };
        let top = self.write_back(k, usize::from(reads_top))?;
        self.emit(
            Inst {
                op,
                a: slot(a)?,
                b: slot(b)?,
                d: slot(top)?,
                ..inst
            },
            k,
        );
        if op == Op::PushJumpEq {
            self.eqs.push((self.out.len() - 1, eq));
        }
        let branch = matches!(op, Op::PushJumpI | Op::PushJumpZ | Op::PushJumpEq);
        if self.tracing && branch {
            self.carry_constants()?;
        }
        Some(true)
    }

    fn run(&mut self, start: usize) -> Option<()> {
        let mut k = start;
        let mut end = self.end(k);
        self.entered.push(start);
        loop {
            if k >= end {
                if self.folded == 0 {
                    return self.materialize(end.saturating_sub(1));
                }
                // A trace that falls through: past the code's end, a `STOP`.
                if k >= self.insts.len() {
                    self.materialize(k - 1)?;
                    self.emit(Inst::new(Op::Stop, 0), k - 1);
                    return Some(());
                }
                // Falling into a section it has run is a loop too: copying the body again
                // would make the loop alternate between two copies, which costs more in
                // mispredicted dispatch than the jump saves.
                if self.path.len() >= TRACE_LIMIT || self.entered.contains(&k) {
                    self.materialize(k - 1)?;
                    self.emit(Inst::new(Op::Goto, index(k)), k - 1);
                    return Some(());
                }
                self.entered.push(k);
                end = self.end(k);
            }
            let inst = self.insts.get(k).copied()?;
            self.step(k);
            let step = self.path.len();
            let op = inst.op;
            if op == Op::JumpDest && self.folded > 0 {
                // Inside a trace, whose heights were checked where it was entered.
            } else if matches!(op, Op::PushSmall | Op::PushWide) {
                self.stack.items.push(Loc::Const(k));
            } else if op == Op::Dup {
                let at = self.stack.position(inst.arg as usize - 1);
                let loc = self.stack.items.get(at).copied()?;
                self.stack.items.push(loc);
            } else if op == Op::Swap {
                let other = self.stack.position(inst.arg as usize);
                let top = self.stack.position(0);
                self.stack.items.swap(other, top);
            } else if op == Op::Pop {
                self.stack.pop();
            } else if let Some((pops, pushes)) = slots(op) {
                let top = self.stack.top();
                // A small pushed constant as the first operand goes in `arg`; as the second,
                // too, where swapping the operands gives an instruction that has the form.
                let insts = self.insts;
                let small = |loc: Option<Loc>| match loc {
                    Some(Loc::Const(push)) => insts
                        .get(push)
                        .filter(|push| push.op == Op::PushSmall)
                        .map(|push| push.arg),
                    Some(Loc::Slot(_)) | None => None,
                };
                let first = if pops > 0 {
                    let at = self.stack.position(0);
                    immediate(op).zip(small(self.stack.items.get(at).copied()))
                } else {
                    None
                };
                let (imm, skip) = match (first, swapped(op)) {
                    (Some(imm), _) => (Some(imm), 0),
                    (None, Some(iop)) if pops > 1 => {
                        let at = self.stack.position(1);
                        (Some(iop).zip(small(self.stack.items.get(at).copied())), 1)
                    }
                    (None, _) => (None, 0),
                };
                // Not a slot, so it holds none back.
                let mut taken = [i32::MIN; 2];
                for n in 0..pops {
                    let loc = self.stack.pop();
                    if n == skip && imm.is_some() {
                        continue;
                    }
                    let placed = self.place(loc, (k, step), top, taken.get(..n)?)?;
                    *taken.get_mut(n)? = placed;
                }
                // The instruction reads its one slot operand from `b`.
                if imm.is_some() && skip == 1 {
                    let [first, _] = taken;
                    taken = [i32::MIN, first];
                }
                // The result goes where the write-back would move it, if that slot is free
                // or its value dead: `result_slot` checks, so a stale hint costs a move, never
                // a value.
                let d = if pushes == 1 {
                    let after = self.stack.top() + 1;
                    let d = self.result_slot(step, after)?;
                    self.clobber(d);
                    self.stack.items.push(Loc::Slot(d));
                    Some(d)
                } else {
                    None
                };
                let [a, b] = taken;
                let operand = |s: i32| if s == i32::MIN { Some(0) } else { slot(s) };
                let (op, arg) = imm.unwrap_or((op, 0));
                let fast = Inst {
                    op,
                    a: operand(a)?,
                    b: operand(b)?,
                    d: slot(d.unwrap_or(0))?,
                    arg,
                };
                self.emit(fast, k);
                if let Some(d) = d {
                    self.holds(d, Value::Made(step));
                }
            } else if let Some(target) = self.followed(inst) {
                if op == Op::Jump {
                    self.stack.pop();
                } else {
                    // The `JUMP` after the push.
                    k += 1;
                    self.step(k);
                }
                self.step(target);
                self.folded = self.folded.checked_add(1)?;
                self.entered.push(target);
                k = target + 1;
                end = self.end(target);
                continue;
            } else {
                let fused = matches!(op, Op::PushJump | Op::PushJumpI | Op::Jump)
                    && self.fused_jump(inst, k)?;
                if !fused {
                    self.materialize(k)?;
                    self.emit(inst, k);
                }
                // A fused push keeps the jump after it, which its handler steps over and
                // records the branch at.
                if matches!(op, Op::PushJump | Op::PushJumpI) {
                    k += 1;
                    self.step(k);
                    self.emit(self.insts.get(k).copied()?, k);
                }
                if self.folded > 0 && !falls_through(op) {
                    return Some(());
                }
            }
            k += 1;
        }
    }

    /// Translates the section that starts at `k`, with this section's `plan`.
    fn translate(&mut self, k: usize, tracing: bool) -> Option<()> {
        self.pending = 0;
        self.after = 0;
        self.tracing = tracing;
        self.path.clear();
        self.folded = 0;
        self.entered.clear();
        self.placed.clear();
        self.carry.clear();
        self.stack.low = 0;
        self.stack.items.clear();
        self.out.clear();
        self.eqs.clear();
        self.seen.clear();
        self.forget_values();
        self.epoch = 0;
        self.run(k)?;
        self.finish(k);
        Some(())
    }
}

/// The `fast` stream of `insts`, with traces if `tracing`.
pub(crate) fn translate(
    insts: &[Inst],
    gas: &[u16],
    starts: &FixedBitSet,
    dests: &[u32],
    tracing: bool,
) -> Fast {
    let mut fast = Fast {
        insts: Vec::with_capacity(insts.len()),
        orig: Vec::with_capacity(insts.len()),
        of: vec![NONE; insts.len()],
        folded: Vec::with_capacity(insts.len()),
        gas: Vec::with_capacity(insts.len()),
        after: Vec::with_capacity(insts.len()),
        eqs: Vec::new(),
        traces: Vec::new(),
    };
    let mut first = Section::new(insts, gas, dests, starts);
    let mut second = Section::new(insts, gas, dests, starts);
    let mut k = 0;
    while k < insts.len() {
        let end = (k + 1..insts.len())
            .find(|&e| e >= starts.len() || starts.contains(e))
            .unwrap_or(insts.len());
        if let Some(of) = fast.of.get_mut(k) {
            *of = index(fast.insts.len());
        }
        let mut chosen = twice(&mut first, &mut second, k, tracing);
        if chosen.is_none() && tracing {
            chosen = twice(&mut first, &mut second, k, false);
        }
        match chosen {
            Some(second_out) => {
                if first.folded > 0 {
                    fast.traces.push((k, first.path.clone()));
                }
                let section = if second_out { &second } else { &first };
                let base = fast.insts.len();
                for &(at, eq) in &section.eqs {
                    fast.eqs.push((index(base + at), eq));
                }
                for &(inst, orig, folded, g) in &section.out {
                    fast.insts.push(inst);
                    fast.orig.push(orig);
                    fast.folded.push(folded);
                    fast.gas.push(g);
                    fast.after.push(0);
                }
                if let Some(last) = fast.after.last_mut()
                    && !section.out.is_empty()
                {
                    *last = section.after;
                }
            }
            None => {
                for o in k..end {
                    let Some(&inst) = insts.get(o) else {
                        continue;
                    };
                    fast.insts.push(counted(inst, 0));
                    fast.orig.push(index(o));
                    fast.folded.push(0);
                    fast.gas.push(u32::from(gas.get(o).copied().unwrap_or(0)));
                    fast.after.push(0);
                }
            }
        }
        k = end;
    }
    // Fused jumps go to `fast` indices.
    for inst in &mut fast.insts {
        let fused = matches!(
            inst.op,
            Op::PushJump | Op::PushJumpI | Op::PushJumpZ | Op::PushJumpEq | Op::Goto
        );
        let target = inst.arg & TARGET;
        if fused && target != TARGET {
            let to = fast.of.get(target as usize).copied().unwrap_or(NONE);
            inst.arg = inst.arg & !TARGET | to.min(TARGET);
        }
    }
    fast
}

/// Translates the section at `k` into `first`, then into `second` with what `first` found
/// (the second translation writes each result where the first one's write-back moved it):
/// whether `second`'s output is the one to use, or `None` if the section doesn't translate.
/// Both follow the same path, which doesn't depend on slots, so `first` holds it either way.
fn twice(
    first: &mut Section<'_>,
    second: &mut Section<'_>,
    k: usize,
    tracing: bool,
) -> Option<bool> {
    first.translate(k, tracing)?;
    // The plan steers only where results go, so with no hints the second translation
    // would place every result as the first one did.
    if first.seen.hints.is_empty() {
        return Some(false);
    }
    std::mem::swap(&mut second.plan, &mut first.seen);
    Some(second.translate(k, tracing).is_some() && second.out.len() <= first.out.len())
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use alloy_primitives::{Address, U256};
    use ouroboros_evm::Hardfork;

    use super::*;
    use crate::code::{Analysis, Code, Heights, PAD};
    use crate::{Account, Block, Config, Halt, Interp, Outcome, To, Tx, TxLists, World};

    fn ops(bytes: &[u8]) -> Vec<Op> {
        Code::new(bytes, Hardfork::Osaka)
            .analysis()
            .translated_now()
            .fast
            .iter()
            .map(|i| i.op)
            .collect()
    }

    #[test]
    fn a_jump_to_a_pushed_constant_not_next_to_it_jumps_there_directly() {
        // JUMPDEST PUSH1 0 CALLDATASIZE SWAP1 JUMP: back to the trace's own start, which it
        // doesn't follow.
        let code = Code::new(&[0x5b, 0x60, 0x00, 0x36, 0x90, 0x56], Hardfork::Osaka);
        let jump = code
            .analysis()
            .translated_now()
            .fast
            .iter()
            .find(|i| i.op == Op::PushJump);
        assert_eq!(
            jump.map(|i| i.arg & TARGET),
            Some(0),
            "{:?}",
            code.analysis().translated_now().fast
        );
        assert!(
            !code
                .analysis()
                .translated_now()
                .fast
                .iter()
                .any(|i| i.op == Op::ConstSmall),
            "{:?}",
            code.analysis().translated_now().fast
        );
        // JUMPDEST PUSH1 5 CALLDATASIZE SWAP1 JUMP: offset 5 is the JUMP, no JUMPDEST.
        let code = Code::new(&[0x5b, 0x60, 0x05, 0x36, 0x90, 0x56], Hardfork::Osaka);
        let jump = code
            .analysis()
            .translated_now()
            .fast
            .iter()
            .find(|i| i.op == Op::PushJump);
        assert_eq!(
            jump.map(|i| i.arg & TARGET),
            Some(TARGET),
            "{:?}",
            code.analysis().translated_now().fast
        );
    }

    #[test]
    fn an_internal_call_runs_without_a_write_back_at_the_call_or_the_return() {
        // PUSH1 ret CALLDATASIZE PUSH1 f JUMP | ret: JUMPDEST PUSH1 0 SSTORE STOP |
        // f: JUMPDEST PUSH1 1 ADD SWAP1 JUMP
        let code = Code::new(
            &[
                0x60, 0x06, 0x36, 0x60, 0x0b, 0x56, 0x5b, 0x60, 0x00, 0x55, 0x00, 0x5b, 0x60, 0x01,
                0x01, 0x90, 0x56,
            ],
            Hardfork::Osaka,
        );
        let end = code
            .analysis()
            .translated_now()
            .fast
            .iter()
            .position(|i| i.op == Op::JumpDest);
        let trace: Vec<Op> = code
            .analysis()
            .translated_now()
            .fast
            .get(..end.unwrap_or(0))
            .unwrap_or_default()
            .iter()
            .map(|i| i.op)
            .collect();
        assert_eq!(trace.last(), Some(&Op::Stop), "{trace:?}");
        for glue in [Op::Move, Op::Exchange, Op::Height, Op::Jump, Op::PushJump] {
            assert!(!trace.contains(&glue), "{trace:?}");
        }
    }

    /// The first trace in `code`'s fast stream: the instructions before the first
    /// section start it translates.
    fn first_trace(code: &Code) -> Vec<Op> {
        code.analysis()
            .translated_now()
            .fast
            .iter()
            .take_while(|i| i.op != Op::JumpDest)
            .map(|i| i.op)
            .collect()
    }

    #[test]
    fn a_jump_back_to_the_trace_start_is_not_unrolled() {
        // JUMPDEST CALLDATASIZE PUSH1 0 JUMP
        let code = Code::new(&[0x5b, 0x36, 0x60, 0x00, 0x56], Hardfork::Osaka);
        let sizes = code
            .analysis()
            .translated_now()
            .fast
            .iter()
            .filter(|i| i.op == Op::CallDataSize);
        assert_eq!(
            sizes.count(),
            1,
            "{:?}",
            code.analysis().translated_now().fast
        );
    }

    #[test]
    fn a_trace_past_its_limit_stops_at_the_next_fall_through() {
        // PUSH1 A JUMP | A: JUMPDEST (PUSH1 0 POP) x65 CALLDATASIZE PUSH1 B JUMPI |
        // CALLDATASIZE STOP | B: JUMPDEST STOP
        let mut bytes = vec![0x60, 0x03, 0x56, 0x5b];
        for _ in 0..65 {
            bytes.extend([0x60, 0x00, 0x50]);
        }
        let b = u8::try_from(bytes.len() + 6).unwrap_or(0);
        bytes.extend([0x36, 0x60, b, 0x57, 0x36, 0x00, 0x5b, 0x00]);
        let trace = first_trace(&Code::new(&bytes, Hardfork::Osaka));
        assert_eq!(trace.last(), Some(&Op::Goto), "{trace:?}");
        assert!(!trace.contains(&Op::Stop), "{trace:?}");
    }

    #[test]
    fn a_return_address_written_back_at_a_branch_is_still_a_known_target() {
        // PUSH1 ret PUSH1 f JUMP | ret: JUMPDEST PUSH1 0 SSTORE STOP |
        // f: JUMPDEST CALLDATASIZE PUSH1 E JUMPI | CALLDATASIZE SWAP1 JUMP | E: JUMPDEST STOP
        let code = Code::new(
            &[
                0x60, 0x05, 0x60, 0x0a, 0x56, 0x5b, 0x60, 0x00, 0x55, 0x00, 0x5b, 0x36, 0x60, 0x12,
                0x57, 0x36, 0x90, 0x56, 0x5b, 0x00,
            ],
            Hardfork::Osaka,
        );
        let trace = first_trace(&code);
        assert_eq!(trace.last(), Some(&Op::Stop), "{trace:?}");
        assert!(trace.contains(&Op::PushJumpI), "{trace:?}");
        assert!(!trace.contains(&Op::Jump), "{trace:?}");
    }

    #[test]
    fn a_loop_head_still_writes_back_and_jumps() {
        // CALLDATASIZE | L: JUMPDEST PUSH1 1 SWAP1 SUB DUP1 ISZERO PUSH1 end JUMPI |
        // PUSH1 L JUMP | end: JUMPDEST STOP
        let code = Code::new(
            &[
                0x36, 0x5b, 0x60, 0x01, 0x90, 0x03, 0x80, 0x15, 0x60, 0x0e, 0x57, 0x60, 0x01, 0x56,
                0x5b, 0x00,
            ],
            Hardfork::Osaka,
        );
        // The section of `PUSH1 L JUMP` (instruction 9) folds the jump into `L` and goes
        // through the body once. Falling through to its own start again is a loop, so it
        // stops there with a `Goto` that counts the folded jump instead of copying the body.
        let from = code
            .analysis()
            .translated_now()
            .fast_of
            .get(9)
            .copied()
            .unwrap_or(NONE);
        let trace: Vec<_> = code
            .analysis()
            .translated_now()
            .fast
            .get(from as usize..)
            .unwrap_or_default()
            .iter()
            .take_while(|i| i.op != Op::JumpDest)
            .collect();
        let count = |op| trace.iter().filter(|i| i.op == op).count();
        assert_eq!(count(Op::PushJump), 0, "{trace:?}");
        assert_eq!(count(Op::PushJumpZ), 1, "{trace:?}");
        let last = trace.last().map(|i| (i.op, i.arg & TARGET, i.arg >> 24));
        assert_eq!(last, Some((Op::Goto, from, 1)), "{trace:?}");
    }

    #[test]
    fn a_small_constant_second_operand_goes_in_arg_with_the_operands_swapped() {
        // CALLDATASIZE PUSH1 5 SWAP1 <op> STOP: `op(size, 5)`.
        let folded = |op| ops(&[0x36, 0x60, 0x05, 0x90, op, 0x00]);
        assert!(folded(0x01).contains(&Op::AddI));
        assert!(folded(0x10).contains(&Op::GtI), "size < 5 is 5 > size");
        assert!(folded(0x11).contains(&Op::LtI), "size > 5 is 5 < size");
        for op in [0x01, 0x10, 0x11] {
            assert!(!folded(op).contains(&Op::ConstSmall));
        }
        // SUB has no swapped form: the constant goes to a slot.
        assert!(folded(0x03).contains(&Op::ConstSmall));
    }

    #[test]
    fn a_jumpdest_holds_its_sections_heights_for_the_jumps_to_it() {
        // PUSH1 3 JUMP | JUMPDEST ADD STOP: the section needs 2 items and may not grow.
        let code = Code::new(&[0x60, 0x03, 0x56, 0x5b, 0x01, 0x00], Hardfork::Osaka);
        let (k, dest) = code
            .analysis()
            .translated_now()
            .fast
            .iter()
            .enumerate()
            .find(|(_, i)| i.op == Op::JumpDest)
            .expect("the JUMPDEST is in `fast`");
        let orig = code
            .analysis()
            .translated_now()
            .fast_orig
            .get(k)
            .copied()
            .expect("an index in `insts`");
        let want = code
            .analysis()
            .translated_now()
            .blocks
            .get(orig as usize)
            .copied()
            .expect("its section");
        let held = Heights::of_arg(dest.arg);
        assert_ne!(want.need, want.span);
        assert_eq!((held.need, held.span), (want.need, want.span));
    }

    #[test]
    fn a_branch_on_iszero_or_eq_reads_their_operands() {
        // CALLDATASIZE ISZERO PUSH1 6 JUMPI | JUMPDEST
        let iszero = ops(&[0x36, 0x15, 0x60, 0x06, 0x57, 0x00, 0x5b]);
        assert!(iszero.contains(&Op::PushJumpZ));
        assert!(!iszero.contains(&Op::IsZero));
        // CALLDATASIZE ISZERO ISZERO PUSH1 7 JUMPI STOP | JUMPDEST
        let twice = ops(&[0x36, 0x15, 0x15, 0x60, 0x07, 0x57, 0x00, 0x5b]);
        assert!(twice.contains(&Op::PushJumpI));
        assert!(!twice.contains(&Op::IsZero));
        // CALLDATASIZE CALLER EQ PUSH1 7 JUMPI STOP | JUMPDEST
        let eq = ops(&[0x36, 0x33, 0x14, 0x60, 0x07, 0x57, 0x00, 0x5b]);
        assert!(eq.contains(&Op::PushJumpEq));
        assert!(!eq.contains(&Op::Eq));
    }

    #[test]
    fn a_result_goes_where_the_write_back_needs_it_over_a_dead_value() {
        // A loop body with acc and i below the section: acc ^= i, i += 1, as solc writes it
        // (the new values are computed while the old ones are still on the stack).
        // JUMPDEST DUP1 DUP3 XOR SWAP2 POP PUSH1 1 ADD STOP
        let body = ops(&[0x5b, 0x80, 0x82, 0x18, 0x91, 0x50, 0x60, 0x01, 0x01, 0x00]);
        assert!(body.contains(&Op::Xor));
        assert!(!body.contains(&Op::Move), "{body:?}");
        assert!(!body.contains(&Op::Exchange), "{body:?}");
    }

    #[test]
    fn a_result_does_not_overwrite_a_value_read_after_it() {
        // acc = (acc ^ i) + acc: the old acc (slot -2) is read again after the XOR, so only
        // the ADD, its last reader, may write its result there.
        // JUMPDEST DUP1 DUP3 XOR DUP3 ADD SWAP2 POP STOP
        let code = Code::new(
            &[0x5b, 0x80, 0x82, 0x18, 0x82, 0x01, 0x91, 0x50, 0x00],
            Hardfork::Osaka,
        );
        let dest = |op| {
            code.analysis()
                .translated_now()
                .fast
                .iter()
                .find(|i| i.op == op)
                .map(|i| i.d)
        };
        assert_ne!(
            dest(Op::Xor),
            Some(-2),
            "{:?}",
            code.analysis().translated_now().fast
        );
        assert_eq!(
            dest(Op::Add),
            Some(-2),
            "{:?}",
            code.analysis().translated_now().fast
        );
        assert!(
            !code
                .analysis()
                .translated_now()
                .fast
                .iter()
                .any(|i| i.op == Op::Move),
            "{:?}",
            code.analysis().translated_now().fast
        );
    }

    #[test]
    fn a_condition_still_read_after_the_branch_is_computed() {
        // CALLDATASIZE ISZERO DUP1 PUSH1 7 JUMPI STOP | JUMPDEST
        let kept = ops(&[0x36, 0x15, 0x80, 0x60, 0x07, 0x57, 0x00, 0x5b]);
        assert!(kept.contains(&Op::IsZero));
        assert!(!kept.contains(&Op::PushJumpZ));
    }

    #[test]
    fn a_result_made_below_the_start_goes_where_the_write_back_moves_it() {
        // JUMPDEST ADD SWAP1 POP STOP: the sum is made in slot -2 and written back to -3,
        // whose input nothing reads, so the second translation puts it there.
        let code = Code::new(&[0x5b, 0x01, 0x90, 0x50, 0x00], Hardfork::Osaka);
        let add = code
            .analysis()
            .translated_now()
            .fast
            .iter()
            .find(|i| i.op == Op::Add);
        assert_eq!(
            add.map(|i| i.d),
            Some(-3),
            "{:?}",
            code.analysis().translated_now().fast
        );
        assert!(
            !code
                .analysis()
                .translated_now()
                .fast
                .iter()
                .any(|i| i.op == Op::Move),
            "{:?}",
            code.analysis().translated_now().fast
        );
    }

    #[test]
    fn a_section_translates_alike_after_one_that_does_not_translate() {
        // A loop body, as in the dead-value test above: JUMPDEST DUP1 DUP3 XOR SWAP2 POP
        // PUSH1 1 ADD STOP.
        let body = [0x5b, 0x80, 0x82, 0x18, 0x91, 0x50, 0x60, 0x01, 0x01, 0x00];
        let fields = |code: &Code, from: usize| -> Vec<(Op, i8, i8, i8)> {
            let at = code
                .analysis()
                .translated_now()
                .fast_of
                .get(from)
                .copied()
                .unwrap_or(NONE) as usize;
            code.analysis()
                .translated_now()
                .fast
                .get(at..)
                .unwrap_or_default()
                .iter()
                .map(|i| (i.op, i.a, i.b, i.d))
                .collect()
        };
        let alone = fields(&Code::new(&body, Hardfork::Osaka), 0);
        // Before it, CALLDATASIZE ADD (a sum in slot -1, which the body reads) and 130
        // pushes: writing them back needs slots past an `i8`, so that section is copied as
        // it is.
        let mut bytes = vec![0x36, 0x01];
        for _ in 0..130 {
            bytes.extend([0x60, 0x01]);
        }
        bytes.extend(body);
        let after = fields(&Code::new(&bytes, Hardfork::Osaka), 132);
        assert_eq!(after, alone);
    }

    /// `code` run by a call to it, as the only account with code.
    fn call(code: Code) -> Outcome {
        let to = Address::repeat_byte(0x11);
        let mut world = World::default();
        world.accounts.insert(to, Account::with_code(Rc::new(code)));
        let mut interp = Interp::new(world, Block::default(), Config::default(), ());
        interp.transact(&Tx {
            caller: Address::repeat_byte(0x22),
            origin: Address::repeat_byte(0x22),
            to: To::Call(to),
            value: U256::ZERO,
            input: Vec::new(),
            gas_price: U256::ZERO,
            gas_limit: 1_000_000,
            lists: TxLists::default(),
        })
    }

    /// The comparisons a transaction reports under `translate_after`, with where they ran.
    fn conditions(code: Code, translate_after: u32) -> Vec<crate::Condition> {
        let to = Address::repeat_byte(0x11);
        let mut world = World::default();
        world.accounts.insert(to, Account::with_code(Rc::new(code)));
        let config = Config {
            translate_after,
            ..Config::default()
        };
        let mut interp = Interp::new(world, Block::default(), config, crate::Trace::default());
        interp.transact(&Tx {
            caller: Address::repeat_byte(0x22),
            origin: Address::repeat_byte(0x22),
            to: To::Call(to),
            value: U256::ZERO,
            input: vec![0; 5],
            gas_price: U256::ZERO,
            gas_limit: 1_000_000,
            lists: TxLists::default(),
        });
        interp.rec.conditions
    }

    /// A branch on an `EQ` that `fast` fuses with it reports the comparison as the careful
    /// loop does, at the `EQ`'s pc: a campaign scores comparisons by their pc across calls,
    /// which may run in either loop.
    #[test]
    fn a_fused_equality_branch_reports_its_comparison_as_the_careful_loop_does() {
        // CALLDATASIZE CALLDATASIZE EQ PUSH1 8 JUMPI STOP INVALID JUMPDEST(8) STOP
        let bytes = [0x36, 0x36, 0x14, 0x60, 0x08, 0x57, 0x00, 0xfe, 0x5b, 0x00];
        let code = Code::new(&bytes, Hardfork::Osaka);
        assert!(
            code.analysis()
                .translated_now()
                .fast
                .iter()
                .any(|inst| inst.op == Op::PushJumpEq),
            "{:?}",
            code.analysis().translated_now().fast
        );
        let fast = conditions(code, 0);
        let eq = crate::Condition {
            address: Address::repeat_byte(0x11),
            pc: 2,
            kind: crate::Cmp::Eq,
            a: U256::from(5),
            b: U256::from(5),
        };
        assert_eq!(fast, [eq]);
        let careful = conditions(Code::new(&bytes, Hardfork::Osaka), u32::MAX);
        assert_eq!(careful, fast);
    }

    /// The loop reads the stream unchecked, and keeps in bounds on its own checks, not on the
    /// translation being right: a jump that a bad translation points at the padding fails.
    #[test]
    fn a_jump_to_the_padding_is_invalid() {
        // JUMPDEST PUSH1 0 JUMP: back to its start, a fused jump in `fast`.
        let mut code = Code::new(&[0x5b, 0x60, 0x00, 0x56], Hardfork::Osaka);
        let end = index(code.analysis().translated_now().fast.len() - PAD);
        let jump = code
            .translation_mut()
            .fast
            .iter_mut()
            .find(|inst| inst.op == Op::PushJump);
        let Some(jump) = jump else {
            panic!("no fused jump: {:?}", code.analysis().translated_now().fast);
        };
        jump.arg = (jump.arg & !TARGET) | end;
        let outcome = call(code);
        assert_eq!(outcome, Outcome::Halted(Halt::InvalidJump),);
    }

    /// A fused push steps over the `JUMPI` after it; a bad translation's last fused push with no
    /// `JUMPI` after it still stops (falling through, it finds no section past the end and
    /// hands over to the careful loop).
    #[test]
    fn a_fused_branch_with_no_jump_after_it_stops_in_the_padding() {
        // JUMPDEST CALLDATASIZE PUSH1 0 JUMPI: no calldata, so it doesn't jump.
        let mut code = Code::new(&[0x5b, 0x36, 0x60, 0x00, 0x57], Hardfork::Osaka);
        let end = code.analysis().translated_now().fast.len() - PAD;
        let last = code
            .analysis()
            .translated_now()
            .fast
            .get(end.wrapping_sub(2)..end)
            .map(|pair| [pair[0].op, pair[1].op]);
        assert_eq!(
            last,
            Some([Op::PushJumpI, Op::JumpI]),
            "{:?}",
            code.analysis().translated_now().fast
        );
        code.translation_mut().fast.remove(end - 1);
        let outcome = call(code);
        assert_eq!(outcome, Outcome::Halted(Halt::Stop));
    }

    #[test]
    fn both_streams_end_in_padding_stops() {
        // PUSH1 1 and a loop: CALLDATASIZE JUMPDEST PUSH1 1 SWAP1 SUB DUP1 PUSH1 1 JUMPI.
        let programs: [&[u8]; 3] = [
            &[],
            &[0x60, 0x01],
            &[0x36, 0x5b, 0x60, 0x01, 0x90, 0x03, 0x80, 0x60, 0x01, 0x57],
        ];
        for bytes in programs {
            for code in [
                Code::new(bytes, Hardfork::Osaka),
                Code::initcode(bytes, Hardfork::Osaka),
            ] {
                for stream in [
                    &code.analysis().insts,
                    &code.analysis().translated_now().fast,
                ] {
                    let tail = stream.get(stream.len().saturating_sub(PAD)..);
                    let stops = tail.is_some_and(|tail| {
                        tail.len() == PAD && tail.iter().all(|inst| inst.op == Op::Stop)
                    });
                    assert!(stops, "{bytes:02x?}: {stream:?}");
                }
            }
        }
    }

    #[test]
    fn initcode_runs_in_the_careful_copy_alone() {
        // JUMPDEST PUSH1 1 CALLDATASIZE ADD PUSH1 0 JUMP: a loop the fast stream would hold.
        let bytes = [0x5b, 0x60, 0x01, 0x36, 0x01, 0x60, 0x00, 0x56];
        let runtime = Code::new(&bytes, Hardfork::Osaka);
        let runtime = runtime.analysis();
        let fast = runtime.translation(0).map(|tr| tr.fast.len());
        assert!(fast.is_some_and(|len| len > PAD), "{fast:?}");
        let init = Code::initcode(&bytes, Hardfork::Osaka);
        let init = init.analysis();
        assert!(init.translation(0).is_none());
        // Nor when the careful loop runs its jumps.
        assert!(!init.careful_jump(0));
        assert!(init.translation(0).is_none());
        let ops = |code: &Analysis| code.insts.iter().map(|i| (i.op, i.arg)).collect::<Vec<_>>();
        assert_eq!(ops(init), ops(runtime));
    }

    /// `GAS` reads evm2's remaining gas when the stack operations after it at the end of its
    /// section translate into nothing: their gas, given to `GAS`, is charged ahead of it, not
    /// spent before it (EEST `precomps_eip2929_cancun`).
    #[test]
    fn gas_last_in_its_section_does_not_count_the_operations_after_it() {
        // PUSH0 | JUMPDEST GAS SWAP1 POP | JUMPDEST PUSH0 MSTORE PUSH1 32 PUSH0 RETURN: the
        // middle section leaves the height as it found it, so nothing follows `GAS` in it.
        let bytes = [
            0x5f, 0x5b, 0x5a, 0x90, 0x50, 0x5b, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3,
        ];
        let code = Code::new(&bytes, Hardfork::Osaka);
        let section: Vec<Op> = code.analysis().translated_now().fast[2..5]
            .iter()
            .map(|i| i.op)
            .collect();
        assert_eq!(section, [Op::JumpDest, Op::Gas, Op::JumpDest]);
        let Outcome::Halted(Halt::Return(data)) = call(code) else {
            panic!("no return");
        };
        // 1_000_000 less the transaction's 21_000, `PUSH0`'s 2, `JUMPDEST`'s 1 and `GAS`'s 2.
        assert_eq!(U256::from_be_slice(&data), U256::from(978_995));
    }
}
