//! Bytecode decoded once into instructions, so execution matches on [`Opcode`] and
//! never re-reads bytes.

use std::cell::OnceCell;
use std::rc::Rc;

use alloy_primitives::U256;
use ouroboros_expr::ExprId;

use crate::flow::Flow;
use crate::memory::Byte;
use crate::opcode::Opcode;

/// A byte offset into the code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pc(usize);

impl Pc {
    /// The first byte of the code.
    pub const START: Self = Self(0);

    pub fn get(self) -> usize {
        self.0
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instr {
    pub pc: Pc,
    pub op: Opcode,
}

#[derive(Clone, Debug)]
pub struct Program {
    /// The bytes, each symbolic one as 0, as forge's artifacts give an immutable not yet
    /// set.
    code: Vec<u8>,
    /// In ascending `pc` order.
    instrs: Vec<Instr>,
    /// For each byte offset, the index in `instrs` of the `JUMPDEST` there, if one is:
    /// every jump looks its target up, so this is a lookup rather than a search.
    jump_dests: Vec<Option<u32>>,
    /// Code with symbolic bytes, such as initcode with constructor arguments or deployed
    /// code with immutables set from them: all of its bytes.
    partial: Option<Partial>,
    /// What [`Program::nonce_uses`] found, once asked.
    nonce_uses: OnceCell<NonceUses>,
    /// What [`Program::flow`] built, once asked.
    flow: OnceCell<Flow>,
}

/// How code can make an account's nonce matter: a create's address follows from its
/// sender's nonce, and a prank picks that sender.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct NonceUses {
    /// A `CREATE` or `CREATE2`, or a cheat that creates.
    pub(crate) creates: bool,
    /// A cheat that pranks.
    pub(crate) pranks: bool,
    /// A `DELEGATECALL` or `CALLCODE`, which runs another account's code in this one, whose
    /// nonce a create there reads.
    pub(crate) delegates: bool,
    /// An `EXTCODEHASH`, which reads whether an account without code has a nonce.
    pub(crate) hashes: bool,
    /// A cheat that reads any account's nonce, or gives any account code that may.
    pub(crate) reads: bool,
}

/// `code` without the metadata solc puts at its end, which never runs: a CBOR map whose first
/// key is a string, and whose length the last two bytes give. Code without one is given whole.
pub fn without_metadata(code: &[u8]) -> &[u8] {
    let [.., high, low] = code else {
        return code;
    };
    let trailer = usize::from(u16::from_be_bytes([*high, *low])) + 2;
    code.len()
        .checked_sub(trailer)
        .and_then(|end| code.split_at_checked(end))
        .filter(|(_, trailer)| matches!(trailer, [0xa1..=0xa4, 0x61..=0x77, ..]))
        .map_or(code, |(code, _)| code)
}

impl NonceUses {
    /// Code that isn't known may do all of it.
    pub(crate) const ALL: Self = Self {
        creates: true,
        pranks: true,
        delegates: true,
        hashes: true,
        reads: true,
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Partial {
    bytes: Rc<[Byte]>,
    /// The first symbolic byte where an instruction would start, whose instruction isn't
    /// known; `None` if every symbolic byte is push data.
    undetermined: Option<Pc>,
}

/// Programs are equal when their code is: the instructions and jump destinations follow
/// from it.
impl PartialEq for Program {
    fn eq(&self, other: &Self) -> bool {
        self.code == other.code && self.partial == other.partial
    }
}

impl Eq for Program {}

impl Program {
    pub fn decode(code: &[u8]) -> Self {
        let (instrs, _) = decode_until(code, |_| false);
        Self {
            code: code.to_vec(),
            jump_dests: jump_dests(code, &instrs),
            instrs,
            partial: None,
            nonce_uses: OnceCell::new(),
            flow: OnceCell::new(),
        }
    }

    /// Code whose bytes may be symbolic. Whether a byte is push data depends only on the
    /// bytes before it, so the instructions are exact up to the first symbolic byte that
    /// isn't push data, and decoded up to it. A `PUSH` of symbolic data is one of them,
    /// whose value [`Program::symbolic_push`] gives.
    pub fn from_bytes(bytes: &[Byte]) -> Self {
        let code: Vec<u8> = bytes
            .iter()
            .map(|byte| byte.concrete().unwrap_or(0))
            .collect();
        if bytes.iter().all(|byte| byte.concrete().is_some()) {
            return Self::decode(&code);
        }
        let symbolic = |pc: usize| matches!(bytes.get(pc), Some(Byte::Symbolic(_)));
        let (instrs, undetermined) = decode_until(&code, symbolic);
        Self {
            jump_dests: jump_dests(&code, &instrs),
            code,
            instrs,
            partial: Some(Partial {
                bytes: bytes.into(),
                undetermined,
            }),
            nonce_uses: OnceCell::new(),
            flow: OnceCell::new(),
        }
    }

    /// The data of the `PUSH` of `size` bytes at `pc`, if any of it is symbolic; past the
    /// end of the code it is zero, as the EVM reads it.
    // Small and inlined, the rest kept out of line, so that for code with no symbolic byte a
    // `PUSH` costs one check.
    #[inline]
    pub fn symbolic_push(&self, pc: Pc, size: u8) -> Option<Vec<Byte>> {
        let partial = self.partial.as_ref()?;
        Self::partial_push(&partial.bytes, pc, size)
    }

    /// [`Program::symbolic_push`] for code with symbolic bytes.
    fn partial_push(bytes: &[Byte], pc: Pc, size: u8) -> Option<Vec<Byte>> {
        let data: Vec<Byte> = (pc.0 + 1..pc.0 + 1 + usize::from(size))
            .map(|at| bytes.get(at).copied().unwrap_or(Byte::Concrete(0)))
            .collect();
        data.iter()
            .any(|byte| byte.concrete().is_none())
            .then_some(data)
    }

    /// Where the code's stack words go, built the first time it is asked for.
    pub(crate) fn flow(&self) -> &Flow {
        self.flow.get_or_init(|| Flow::new(self))
    }

    /// Whether the code can create, prank, delegate, hash code or read a nonce, `cheat`
    /// telling what a selector pushed as a constant would call: code with an instruction that
    /// isn't known, or a symbolic 4-byte push, may do all of it. The compiler's metadata doesn't
    /// count: its bytes, which follow names and comments, would have the search order follow them.
    pub(crate) fn nonce_uses(&self, cheat: impl Fn([u8; 4]) -> NonceUses) -> NonceUses {
        *self.nonce_uses.get_or_init(|| {
            if self.undetermined().is_some() {
                return NonceUses::ALL;
            }
            let mut uses = NonceUses::default();
            let end = without_metadata(&self.code).len();
            for instr in self.instrs.iter().take_while(|instr| instr.pc.get() < end) {
                let found = if matches!(instr.op, Opcode::Create | Opcode::Create2) {
                    NonceUses {
                        creates: true,
                        ..NonceUses::default()
                    }
                } else if matches!(instr.op, Opcode::DelegateCall | Opcode::CallCode) {
                    NonceUses {
                        delegates: true,
                        ..NonceUses::default()
                    }
                } else if matches!(instr.op, Opcode::ExtCodeHash) {
                    NonceUses {
                        hashes: true,
                        ..NonceUses::default()
                    }
                } else if let Opcode::Push { size: 4, value } = instr.op {
                    if self.symbolic_push(instr.pc, 4).is_some() {
                        NonceUses::ALL
                    } else {
                        cheat(u32::try_from(value).unwrap_or(0).to_be_bytes())
                    }
                } else if let Opcode::Push { size: 32, value } = instr.op {
                    // `abi.encodeWithSignature` has its selector at the top of a whole word.
                    let word: [u8; 32] = value.to_be_bytes();
                    match word {
                        [a, b, c, d, rest @ ..] if rest == [0; 28] => cheat([a, b, c, d]),
                        _ => NonceUses::default(),
                    }
                } else {
                    NonceUses::default()
                };
                uses.creates |= found.creates;
                uses.pranks |= found.pranks;
                uses.delegates |= found.delegates;
                uses.hashes |= found.hashes;
                uses.reads |= found.reads;
            }
            uses
        })
    }

    /// This program with each symbolic byte's expression replaced by `f`'s image of it.
    pub(crate) fn map_exprs(&self, f: &mut impl FnMut(ExprId) -> ExprId) -> Self {
        let Some(partial) = &self.partial else {
            return self.clone();
        };
        let bytes: Rc<[Byte]> = partial
            .bytes
            .iter()
            .map(|&byte| match byte {
                Byte::Concrete(_) => byte,
                Byte::Symbolic(id) => Byte::Symbolic(f(id)),
            })
            .collect();
        Self {
            partial: Some(Partial {
                bytes,
                undetermined: partial.undetermined,
            }),
            ..self.clone()
        }
    }
}

/// The instructions of `code`, until a byte where one would start is `symbolic`: then also
/// that byte's offset.
fn decode_until(code: &[u8], symbolic: impl Fn(usize) -> bool) -> (Vec<Instr>, Option<Pc>) {
    let mut instrs = Vec::new();
    let mut pc = 0;
    while let Some(&byte) = code.get(pc) {
        if symbolic(pc) {
            return (instrs, Some(Pc(pc)));
        }
        let (op, len) = match byte {
            0x5f..=0x7f => {
                let size = byte - 0x5f;
                let width = usize::from(size);
                let data = code.get(pc + 1..).unwrap_or_default();
                let mut word = [0u8; 32];
                for (slot, &data_byte) in word.iter_mut().skip(32 - width).zip(data) {
                    *slot = data_byte;
                }
                let value = U256::from_be_bytes(word);
                (Opcode::Push { size, value }, 1 + width)
            }
            other => (Opcode::from_byte(other), 1),
        };
        instrs.push(Instr { pc: Pc(pc), op });
        pc += len;
    }
    (instrs, None)
}

/// [`Program::jump_dests`]: from the decoded instructions, so that a `0x5b` in push data,
/// or past where decoding stopped, is not one.
fn jump_dests(code: &[u8], instrs: &[Instr]) -> Vec<Option<u32>> {
    const JUMPDEST: u8 = 0x5b;
    let mut dests = vec![None; code.len()];
    for (index, instr) in instrs.iter().enumerate() {
        if code.get(instr.pc.0) == Some(&JUMPDEST)
            && let Some(dest) = dests.get_mut(instr.pc.0)
        {
            *dest = u32::try_from(index).ok();
        }
    }
    dests
}

impl Program {
    /// The bytes, each symbolic one as 0: exact unless [`Program::symbolic_bytes`] has
    /// them.
    pub fn code(&self) -> &[u8] {
        &self.code
    }

    /// All the bytes of code with symbolic ones.
    pub fn symbolic_bytes(&self) -> Option<&[Byte]> {
        self.partial.as_ref().map(|partial| &*partial.bytes)
    }

    /// The code's length in bytes, for `CODESIZE`.
    pub fn size(&self) -> usize {
        self.code.len()
    }

    /// Where the instructions stop being determined, for code with a symbolic byte where
    /// one would start: running into it, or jumping to it or past it, can't be followed.
    pub fn undetermined(&self) -> Option<Pc> {
        self.partial
            .as_ref()
            .and_then(|partial| partial.undetermined)
    }

    pub fn instrs(&self) -> &[Instr] {
        &self.instrs
    }

    /// The index of the `JUMPDEST` at byte offset `target`, if one starts there. A
    /// `0x5b` inside push data is not an instruction, so it is not found.
    pub fn jump_dest(&self, target: U256) -> Option<usize> {
        let index = (*self.jump_dests.get(usize::try_from(target).ok()?)?)?;
        usize::try_from(index).ok()
    }

    /// The offsets of the code's `JUMPDEST`s, ascending.
    pub fn jump_dest_offsets(&self) -> impl Iterator<Item = U256> + '_ {
        self.jump_dests
            .iter()
            .enumerate()
            .filter(|(_, index)| index.is_some())
            .map(|(offset, _)| U256::from(offset))
    }
}

const _: () = assert!(
    size_of::<Instr>() == 48,
    "an instruction is 48 bytes, read at every step"
);
