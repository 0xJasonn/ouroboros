//! The basic blocks of a [`Program`] and the edges between them: the control-flow graph
//! both interpreters share, so that instruction `i` is in the same block in each.
//!
//! A block starts at instruction 0, at each `JUMPDEST` and after each instruction that
//! ends one, and ends at a jump, a branch, a halt, or the instruction before a `JUMPDEST`.
//! The table holds one column per field: block starts, how each block ends, and each
//! instruction's block.
//!
//! The graph doesn't depend on the hardfork: an instruction a fork lacks halts there as
//! invalid, which only removes edges.

use std::ops::Range;

use crate::opcode::Opcode;
use crate::program::Program;

/// Where a jump goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// The block at the `JUMPDEST` its pushed target names.
    Block(u32),
    /// Its pushed target is no `JUMPDEST`: the jump halts.
    Invalid,
    /// Its target is computed.
    Dynamic,
}

/// How a block ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// A `JUMP`.
    Jump(Target),
    /// A `JUMPI`, falling through to `fall`, or off the end of the code (a `STOP`).
    Branch { taken: Target, fall: Option<u32> },
    /// Into the block at the `JUMPDEST` that follows.
    Next(u32),
    /// `STOP`, `RETURN`, `REVERT`, `INVALID`, a byte that is no instruction, or
    /// `SELFDESTRUCT`.
    Halt,
    /// Off the end of the code: a `STOP`.
    OffEnd,
}

#[derive(Clone, Debug)]
pub struct Blocks {
    /// Each block's first instruction, ascending.
    starts: Vec<u32>,
    ends: Vec<End>,
    /// Each instruction's block.
    block_of: Vec<u32>,
    instrs: usize,
}

fn halts(op: &Opcode) -> bool {
    matches!(
        op,
        Opcode::Stop
            | Opcode::Return
            | Opcode::Revert
            | Opcode::Invalid
            | Opcode::Unknown(_)
            | Opcode::SelfDestruct
    )
}

fn index(i: usize) -> u32 {
    // Code is capped far below 4 GiB (EIP-170, and the memory limit for init code).
    u32::try_from(i).unwrap_or(u32::MAX)
}

impl Blocks {
    pub fn new(program: &Program) -> Self {
        let instrs = program.instrs();
        let mut starts = Vec::new();
        let mut block_of = Vec::with_capacity(instrs.len());
        for (i, instr) in instrs.iter().enumerate() {
            let after_end = i
                .checked_sub(1)
                .and_then(|prev| instrs.get(prev))
                .is_some_and(|prev| {
                    halts(&prev.op) || matches!(prev.op, Opcode::Jump | Opcode::JumpI)
                });
            if i == 0 || instr.op == Opcode::JumpDest || after_end {
                starts.push(index(i));
            }
            block_of.push(index(starts.len().saturating_sub(1)));
        }
        let block_at = |i: usize| block_of.get(i).copied();
        let target = |jump: usize| {
            let pushed = jump.checked_sub(1).and_then(|at| instrs.get(at));
            match pushed.map(|instr| &instr.op) {
                Some(Opcode::Push { size: _, value }) => program
                    .jump_dest(*value)
                    .and_then(block_at)
                    .map_or(Target::Invalid, Target::Block),
                Some(_) | None => Target::Dynamic,
            }
        };
        let ends = (0..starts.len())
            .map(|b| {
                let last = starts
                    .get(b + 1)
                    .map_or(instrs.len(), |&next| next as usize)
                    - 1;
                match instrs.get(last).map(|instr| &instr.op) {
                    Some(Opcode::Jump) => End::Jump(target(last)),
                    Some(Opcode::JumpI) => End::Branch {
                        taken: target(last),
                        fall: block_at(last + 1),
                    },
                    Some(op) if halts(op) => End::Halt,
                    Some(_) | None => block_at(last + 1).map_or(End::OffEnd, End::Next),
                }
            })
            .collect();
        Self {
            starts,
            ends,
            block_of,
            instrs: instrs.len(),
        }
    }

    /// How many blocks there are.
    pub fn len(&self) -> usize {
        self.starts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.starts.is_empty()
    }

    /// The instructions of block `b`.
    pub fn instrs(&self, b: u32) -> Range<usize> {
        let b = b as usize;
        let start = self.starts.get(b).map_or(self.instrs, |&s| s as usize);
        let end = self.starts.get(b + 1).map_or(self.instrs, |&s| s as usize);
        start..end
    }

    pub fn end(&self, b: u32) -> Option<End> {
        self.ends.get(b as usize).copied()
    }

    /// The block instruction `i` is in.
    pub fn block_of(&self, i: usize) -> Option<u32> {
        self.block_of.get(i).copied()
    }

    /// The blocks `b` can go to next, statically known; a computed jump goes to any block
    /// at a `JUMPDEST` and isn't listed.
    pub fn successors(&self, b: u32) -> impl Iterator<Item = u32> {
        let block = |target| match target {
            Target::Block(to) => Some(to),
            Target::Invalid | Target::Dynamic => None,
        };
        let (first, second) = match self.end(b) {
            Some(End::Jump(to)) => (block(to), None),
            Some(End::Branch { taken, fall }) => (block(taken), fall),
            Some(End::Next(to)) => (Some(to), None),
            Some(End::Halt | End::OffEnd) | None => (None, None),
        };
        first.into_iter().chain(second)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn blocks(code: &[u8]) -> Blocks {
        Blocks::new(&Program::decode(code))
    }

    #[test]
    fn straight_code_is_one_block_ending_off_the_end() {
        // PUSH1 1 PUSH1 2 ADD
        let b = blocks(&[0x60, 0x01, 0x60, 0x02, 0x01]);
        assert_eq!(b.len(), 1);
        assert_eq!(b.instrs(0), 0..3);
        assert_eq!(b.end(0), Some(End::OffEnd));
        assert_eq!(b.successors(0).count(), 0);
    }

    #[test]
    fn empty_code_has_no_blocks() {
        let b = blocks(&[]);
        assert!(b.is_empty());
        assert_eq!(b.end(0), None);
        assert_eq!(b.block_of(0), None);
    }

    #[test]
    fn a_branch_has_its_pushed_target_and_its_fall_through() {
        // 0: PUSH0  1: PUSH1 6  3: JUMPI | 4: STOP | 5: INVALID | 6: JUMPDEST STOP
        let b = blocks(&[0x5f, 0x60, 0x06, 0x57, 0x00, 0xfe, 0x5b, 0x00]);
        assert_eq!(b.len(), 4);
        assert_eq!(
            b.end(0),
            Some(End::Branch {
                taken: Target::Block(3),
                fall: Some(1),
            })
        );
        assert_eq!(b.successors(0).collect::<Vec<_>>(), [3, 1]);
        assert_eq!(b.end(1), Some(End::Halt));
        assert_eq!(b.end(2), Some(End::Halt));
        assert_eq!(b.instrs(3), 5..7);
        assert_eq!(b.block_of(6), Some(3));
    }

    #[test]
    fn jumps_to_no_jumpdest_or_to_a_computed_target_are_told_apart() {
        // PUSH1 3 JUMP | CALLDATASIZE JUMP | JUMPDEST: the byte at 3 is the CALLDATASIZE.
        let b = blocks(&[0x60, 0x03, 0x56, 0x36, 0x56, 0x5b]);
        assert_eq!(b.end(0), Some(End::Jump(Target::Invalid)));
        assert_eq!(b.end(1), Some(End::Jump(Target::Dynamic)));
        assert_eq!(b.end(2), Some(End::OffEnd));
        // A 0x5b in push data is no JUMPDEST: PUSH1 0x5b PUSH1 1 JUMP.
        let pushed = blocks(&[0x60, 0x5b, 0x60, 0x01, 0x56]);
        assert_eq!(pushed.len(), 1);
        assert_eq!(pushed.end(0), Some(End::Jump(Target::Invalid)));
    }

    #[test]
    fn code_running_into_a_jumpdest_continues_in_its_block() {
        // CALLER JUMPDEST POP JUMPDEST
        let b = blocks(&[0x33, 0x5b, 0x50, 0x5b]);
        assert_eq!(b.len(), 3);
        assert_eq!(b.end(0), Some(End::Next(1)));
        assert_eq!(b.end(1), Some(End::Next(2)));
        assert_eq!(b.successors(1).collect::<Vec<_>>(), [2]);
        assert_eq!(b.end(2), Some(End::OffEnd));
    }

    #[test]
    fn a_branch_at_the_end_falls_off_the_code() {
        // PUSH0 PUSH0 JUMPI
        let b = blocks(&[0x5f, 0x5f, 0x57]);
        assert_eq!(
            b.end(0),
            Some(End::Branch {
                taken: Target::Invalid,
                fall: None,
            })
        );
    }
}
