//! Where the words a run's branches decide on came from (path-coverage-plan.md, part 2): a
//! recorder that shadows each frame's stack, memory, calldata and return data with tags, and
//! records each `JUMPI`'s condition as one. A tag names a calldata word, the caller or another
//! value of the environment, a storage read and its key (a mapping's entry when the key is a
//! hash of a key and a slot), a word a call returned, or a comparison of two of these. It is
//! for rerunning one call: it runs every frame in the careful loop.

use std::collections::BTreeSet;

use alloy_primitives::{Address, B256, U256};
use ouroboros_evm::Opcode;
use rustc_hash::FxHashMap;

use crate::{Executing, Recorder};

/// A node of `Origins::nodes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Tag(u32);

impl Tag {
    pub const UNKNOWN: Self = Self(0);
    pub const CONST: Self = Self(1);

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// Where a word came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    Unknown,
    /// A word the code pushed, or one made from such words alone.
    Const,
    /// The word at this byte offset of the transaction's calldata.
    Calldata(u32),
    Caller,
    /// The transaction's value: a nested call's is the word its caller sent.
    CallValue,
    Origin,
    /// `ADDRESS`.
    This,
    Timestamp,
    Number,
    SelfBalance,
    /// The balance of the account the tagged word names.
    Balance(Tag),
    /// What `SLOAD` read from `address`'s storage at `key`, whose word is tagged `slot`.
    Load {
        address: Address,
        slot: Tag,
        key: U256,
    },
    /// The hash of two words, `key` and then `base`, with their values: a mapping's slot for
    /// `key` when `base` is the mapping's own slot.
    Hash {
        key: Tag,
        base: Tag,
        values: (U256, U256),
    },
    /// The word at byte offset `offset` of what a call to `callee` returned, and where the
    /// callee had it from.
    Returned {
        callee: Address,
        offset: u32,
        inner: Tag,
    },
    /// Arithmetic of the tagged word and constants.
    Derived(Tag),
    /// `ISZERO`.
    Not(Tag),
    /// A comparison, with its operands in stack order: `SUB` among them, since solc branches
    /// on a difference for `!=`.
    Compare {
        op: Cmp,
        a: Tag,
        b: Tag,
        values: (U256, U256),
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    Eq,
    Lt,
    Gt,
    Slt,
    Sgt,
    Sub,
}

/// A `JUMPI` the rerun ran: the code it is in, its pc, whether it jumped, and its condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cond {
    pub code: B256,
    pub pc: u32,
    pub taken: bool,
    pub cond: Tag,
}

/// A frame's shadows. Memory is tagged by the word at each byte offset an instruction wrote
/// a whole word at.
#[derive(Default)]
struct Shadow {
    stack: Vec<Tag>,
    memory: FxHashMap<u32, Tag>,
    /// The calldata's words, by offset; `None` in a transaction's own frame, whose calldata
    /// words are [`Node::Calldata`].
    input: Option<FxHashMap<u32, Tag>>,
    /// The value it was sent; `None` for the transaction's own, [`Node::CallValue`].
    value: Option<Tag>,
    /// The return data of the last call the frame made.
    returned: FxHashMap<u32, Tag>,
    /// The last call it made: the callee, and the memory its return data is copied to.
    call: Option<(Address, u32, u32)>,
}

/// Arithmetic a run did, or a balance it read: its opcode, and its operands in stack order,
/// with their values. One that takes a single operand has a constant zero for its second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operation {
    pub op: u8,
    pub operands: (Tag, Tag),
    pub values: (U256, U256),
}

/// A comparison a run made, or an `ISZERO` of a word that isn't one, whose second operand is
/// then a constant zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seen {
    pub address: Address,
    pub code: B256,
    pub pc: u32,
    pub op: u8,
    pub operands: (Tag, Tag),
    pub values: (U256, U256),
    pub result: Tag,
}

/// The arithmetic and the comparisons of a run, for a caller that solves for an operand.
#[derive(Default)]
struct Formulas {
    /// By the tag of what each made, in order: tags only grow.
    operations: Vec<(Tag, Operation)>,
    seen: Vec<Seen>,
}

pub struct Origins {
    /// Whether the run is only counted ([`Origins::counting`]).
    counting: bool,
    /// The `JUMPI`s a counted run ran.
    counted: usize,
    /// What arithmetic and comparisons were of, for [`Origins::with_formulas`] alone.
    formulas: Option<Formulas>,
    nodes: Vec<Node>,
    frames: Vec<Shadow>,
    /// The calldata tags of the frame a call is about to start, while it hasn't.
    next_input: Option<FxHashMap<u32, Tag>>,
    /// Its value, as [`Shadow::value`].
    next_value: Option<Tag>,
    /// The return data tags of the frame halting.
    returning: FxHashMap<u32, Tag>,
    /// The condition of the `JUMPI` running, until [`Recorder::branch`] says which way it went.
    pending: Option<(B256, u32, Tag)>,
    pub conds: Vec<Cond>,
    /// The transaction's calldata words read so far, by offset: one tag per word, so a
    /// comparison of a word with itself shows as one.
    calldata: FxHashMap<u32, Tag>,
    /// How many steps found a stack of another height than the shadow's, which then starts
    /// over unknown: a gap in what the shadow models.
    pub resyncs: u32,
    /// The accounts whose code the run ran.
    pub entered: BTreeSet<Address>,
}

impl Default for Origins {
    fn default() -> Self {
        Self::new()
    }
}

impl Origins {
    pub fn new() -> Self {
        Self {
            counting: false,
            counted: 0,
            formulas: None,
            nodes: vec![Node::Unknown, Node::Const],
            frames: Vec::new(),
            next_input: None,
            next_value: None,
            returning: FxHashMap::default(),
            pending: None,
            conds: Vec::new(),
            calldata: FxHashMap::default(),
            resyncs: 0,
            entered: BTreeSet::new(),
        }
    }

    /// A recorder that also keeps what each word arithmetic made was of ([`Origins::operation`])
    /// and every comparison ([`Origins::seen`]). A word made of two others that aren't
    /// constants, unknown otherwise, is then a [`Node::Derived`] with an operation.
    pub fn with_formulas() -> Self {
        Self {
            formulas: Some(Formulas::default()),
            ..Self::new()
        }
    }

    /// A recorder that only counts the `JUMPI`s run ([`Origins::branches`]), in the fast loop:
    /// for a caller that first asks whether a run is worth tagging.
    pub fn counting() -> Self {
        Self {
            counting: true,
            ..Self::new()
        }
    }

    /// How many `JUMPI`s the run ran.
    pub fn branches(&self) -> usize {
        if self.counting {
            self.counted
        } else {
            self.conds.len()
        }
    }

    /// The arithmetic that made the word tagged `tag`, if any did.
    pub fn operation(&self, tag: Tag) -> Option<&Operation> {
        let operations = &self.formulas.as_ref()?.operations;
        let at = operations
            .binary_search_by_key(&tag, |&(tag, _)| tag)
            .ok()?;
        operations.get(at).map(|(_, operation)| operation)
    }

    /// The comparisons the run made, in order.
    pub fn seen(&self) -> &[Seen] {
        self.formulas
            .as_ref()
            .map_or(&[], |formulas| &formulas.seen)
    }

    pub fn node(&self, tag: Tag) -> Node {
        self.nodes
            .get(tag.index())
            .copied()
            .unwrap_or(Node::Unknown)
    }

    /// The condition of the first `JUMPI` at `pc` of code whose hash `code` accepts.
    pub fn cond(&self, code: impl Fn(B256) -> bool, pc: u32) -> Option<&Cond> {
        self.conds
            .iter()
            .find(|cond| cond.pc == pc && code(cond.code))
    }

    /// `tag` as text, such as `not(load(0x…, hash(calldata[4], const)))`.
    pub fn describe(&self, tag: Tag) -> String {
        // Deep enough for a nested mapping's entry under a comparison.
        self.text(tag, 8)
    }

    /// `tag`'s nodes alone, in a recorder of their own, and its tag there: what a caller keeps
    /// of a rerun.
    pub fn subtree(&self, tag: Tag) -> (Self, Tag) {
        let mut out = Self::new();
        let root = out.copy(self, tag, &mut FxHashMap::default());
        (out, root)
    }

    /// Copies `tag`'s nodes from `from`, each once: `copied` maps tags there to tags here.
    fn copy(&mut self, from: &Self, tag: Tag, copied: &mut FxHashMap<Tag, Tag>) -> Tag {
        if let Some(&done) = copied.get(&tag) {
            return done;
        }
        let mut sub = |tag| self.copy(from, tag, copied);
        let node = match from.node(tag) {
            Node::Unknown => return Tag::UNKNOWN,
            Node::Const => return Tag::CONST,
            node @ (Node::Calldata(_)
            | Node::Caller
            | Node::CallValue
            | Node::Origin
            | Node::This
            | Node::Timestamp
            | Node::Number
            | Node::SelfBalance) => node,
            Node::Balance(of) => Node::Balance(sub(of)),
            Node::Load { address, slot, key } => Node::Load {
                address,
                slot: sub(slot),
                key,
            },
            Node::Hash { key, base, values } => Node::Hash {
                key: sub(key),
                base: sub(base),
                values,
            },
            Node::Returned {
                callee,
                offset,
                inner,
            } => Node::Returned {
                callee,
                offset,
                inner: sub(inner),
            },
            Node::Derived(of) => Node::Derived(sub(of)),
            Node::Not(of) => Node::Not(sub(of)),
            Node::Compare { op, a, b, values } => Node::Compare {
                op,
                a: sub(a),
                b: sub(b),
                values,
            },
        };
        let new = self.add(node);
        copied.insert(tag, new);
        new
    }

    fn text(&self, tag: Tag, depth: u32) -> String {
        let Some(depth) = depth.checked_sub(1) else {
            return String::from("…");
        };
        let sub = |tag| self.text(tag, depth);
        match self.node(tag) {
            Node::Unknown => String::from("?"),
            Node::Const => String::from("const"),
            Node::Calldata(offset) => format!("calldata[{offset}]"),
            Node::Caller => String::from("caller"),
            Node::CallValue => String::from("callvalue"),
            Node::Origin => String::from("origin"),
            Node::This => String::from("address"),
            Node::Timestamp => String::from("timestamp"),
            Node::Number => String::from("number"),
            Node::SelfBalance => String::from("selfbalance"),
            Node::Balance(of) => format!("balance({})", sub(of)),
            Node::Load { address, slot, key } if slot == Tag::CONST => {
                format!("load({address}, {key:#x})")
            }
            Node::Load { address, slot, .. } => format!("load({address}, {})", sub(slot)),
            Node::Hash { key, base, .. } => format!("hash({}, {})", sub(key), sub(base)),
            Node::Returned {
                callee,
                offset,
                inner,
            } => format!("returned({callee}, {offset}, {})", sub(inner)),
            Node::Derived(of) => format!("derived({})", sub(of)),
            Node::Not(of) => format!("not({})", sub(of)),
            Node::Compare {
                op,
                a,
                b,
                values: (x, y),
            } => format!(
                "{}({} = {x:#x}, {} = {y:#x})",
                match op {
                    Cmp::Eq => "eq",
                    Cmp::Lt => "lt",
                    Cmp::Gt => "gt",
                    Cmp::Slt => "slt",
                    Cmp::Sgt => "sgt",
                    Cmp::Sub => "sub",
                },
                sub(a),
                sub(b),
            ),
        }
    }

    /// Adds `node`, for a caller that builds conditions of its own.
    pub fn add(&mut self, node: Node) -> Tag {
        let tag = Tag(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(node);
        tag
    }

    /// The tag of calldata word `offset` in the running frame.
    fn calldata(&mut self, offset: u32) -> Tag {
        match self.frames.last().map(|frame| frame.input.as_ref()) {
            Some(Some(input)) => input.get(&offset).copied().unwrap_or(Tag::UNKNOWN),
            Some(None) => {
                if let Some(&tag) = self.calldata.get(&offset) {
                    return tag;
                }
                let tag = self.add(Node::Calldata(offset));
                self.calldata.insert(offset, tag);
                tag
            }
            None => Tag::UNKNOWN,
        }
    }

    /// Arithmetic `op` on `a` and `b`, whose words are `values`: constant if both are, else the
    /// other's derivative when one is; `keep` keeps the other's tag itself (`AND` with a mask),
    /// unless formulas are kept and the mask cut its word.
    fn arith(&mut self, op: u8, (a, b): (Tag, Tag), values: (U256, U256), keep: bool) -> Tag {
        let formulas = self.formulas.is_some();
        let (other, word) = match (a == Tag::CONST, b == Tag::CONST) {
            (true, true) => return Tag::CONST,
            (true, false) => (b, values.1),
            (false, true) => (a, values.0),
            (false, false) if formulas => (Tag::UNKNOWN, U256::ZERO),
            (false, false) => return Tag::UNKNOWN,
        };
        let cut = values.0 & values.1 != word;
        let both = a != Tag::CONST && b != Tag::CONST;
        if !both && (other == Tag::UNKNOWN || keep && !(formulas && cut)) {
            return other;
        }
        let tag = self.add(Node::Derived(other));
        self.made(
            tag,
            Operation {
                op,
                operands: (a, b),
                values,
            },
        );
        tag
    }

    /// Keeps the operation that made `tag`, the newest tag, if formulas are kept.
    fn made(&mut self, tag: Tag, operation: Operation) {
        if let Some(formulas) = &mut self.formulas {
            formulas.operations.push((tag, operation));
        }
    }

    /// Keeps a comparison the instruction `at` made, if formulas are kept.
    fn compared(
        &mut self,
        at: &Executing<'_>,
        op: u8,
        (operands, values): ((Tag, Tag), (U256, U256)),
        result: Tag,
    ) {
        if let Some(formulas) = &mut self.formulas {
            formulas.seen.push(Seen {
                address: at.address,
                code: at.hash,
                pc: at.pc,
                op,
                operands,
                values,
                result,
            });
        }
    }

    fn step_frame(&mut self, at: &Executing<'_>) {
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        // A call that started no frame (no code, a precompile or a cheat) returned what the
        // shadow can't see.
        if self.next_input.take().is_some()
            && let Some((_, offset, len)) = frame.call
        {
            frame.returned.clear();
            clear(&mut frame.memory, offset, len);
        }
        let height = at.stack.len() + usize::from(at.fused);
        if frame.stack.len() != height {
            self.resyncs += 1;
            frame.stack = vec![Tag::UNKNOWN; height];
        }
        let pc = at.pc as usize;
        let Some(&byte) = at.code.get(pc) else {
            return;
        };
        // The stack's words, the top first.
        let word = |n: usize| {
            at.stack
                .len()
                .checked_sub(n + 1)
                .and_then(|i| at.stack.get(i))
                .copied()
                .unwrap_or_default()
        };
        let small = |n: usize| u32::try_from(word(n)).ok();
        match byte {
            // PUSH0 to PUSH32.
            0x5f..=0x7f => frame.stack.push(Tag::CONST),
            // DUP1 to DUP16.
            0x80..=0x8f => {
                let n = usize::from(byte - 0x80) + 1;
                let tag = frame
                    .stack
                    .len()
                    .checked_sub(n)
                    .and_then(|i| frame.stack.get(i))
                    .copied()
                    .unwrap_or(Tag::UNKNOWN);
                frame.stack.push(tag);
            }
            // SWAP1 to SWAP16.
            0x90..=0x9f => {
                let n = usize::from(byte - 0x90) + 1;
                let top = frame.stack.len().saturating_sub(1);
                if let Some(other) = top.checked_sub(n) {
                    frame.stack.swap(top, other);
                }
            }
            // SUB, LT, GT, SLT, SGT, EQ.
            0x03 | 0x10..=0x14 => {
                let (a, b) = (pop(&mut frame.stack), pop(&mut frame.stack));
                let op = match byte {
                    0x03 => Cmp::Sub,
                    0x10 => Cmp::Lt,
                    0x11 => Cmp::Gt,
                    0x12 => Cmp::Slt,
                    0x13 => Cmp::Sgt,
                    _ => Cmp::Eq,
                };
                if a == Tag::CONST && b == Tag::CONST {
                    self.push(Tag::CONST);
                    return;
                }
                let values = (word(0), word(1));
                let tag = self.add(Node::Compare { op, a, b, values });
                if op == Cmp::Sub {
                    self.made(
                        tag,
                        Operation {
                            op: byte,
                            operands: (a, b),
                            values,
                        },
                    );
                }
                self.compared(at, byte, ((a, b), values), tag);
                self.push(tag);
            }
            // ISZERO.
            0x15 => {
                let a = pop(&mut frame.stack);
                let tag = if a == Tag::CONST || a == Tag::UNKNOWN {
                    a
                } else {
                    self.add(Node::Not(a))
                };
                // Of a comparison or its negation, the comparison is kept already.
                if !matches!(
                    self.node(a),
                    Node::Not(_) | Node::Compare { .. } | Node::Const
                ) {
                    let operands = (a, Tag::CONST);
                    self.compared(at, byte, (operands, (word(0), U256::ZERO)), tag);
                }
                self.push(tag);
            }
            // AND.
            0x16 => {
                let (a, b) = (pop(&mut frame.stack), pop(&mut frame.stack));
                let tag = self.arith(byte, (a, b), (word(0), word(1)), true);
                self.push(tag);
            }
            // ADD, MUL, DIV, SDIV, MOD, SMOD, EXP, SIGNEXTEND, OR, XOR, BYTE, SHL, SHR, SAR.
            0x01 | 0x02 | 0x04..=0x07 | 0x0a | 0x0b | 0x17 | 0x18 | 0x1a..=0x1d => {
                let (a, b) = (pop(&mut frame.stack), pop(&mut frame.stack));
                let tag = self.arith(byte, (a, b), (word(0), word(1)), false);
                self.push(tag);
            }
            // NOT.
            0x19 => {
                let a = pop(&mut frame.stack);
                let tag = self.arith(byte, (a, Tag::CONST), (word(0), U256::ZERO), false);
                self.push(tag);
            }
            // KECCAK256.
            0x20 => {
                frame.stack.truncate(frame.stack.len().saturating_sub(2));
                let tag = match (small(0), word(1) == U256::from(64)) {
                    (Some(offset), true) => {
                        let key = frame.memory.get(&offset).copied().unwrap_or(Tag::UNKNOWN);
                        let base = frame
                            .memory
                            .get(&offset.saturating_add(32))
                            .copied()
                            .unwrap_or(Tag::UNKNOWN);
                        let at = |offset: u32| {
                            let offset = offset as usize;
                            at.memory
                                .get(offset..offset + 32)
                                .map_or(U256::ZERO, U256::from_be_slice)
                        };
                        let values = (at(offset), at(offset.saturating_add(32)));
                        self.add(Node::Hash { key, base, values })
                    }
                    (Some(_) | None, _) => Tag::UNKNOWN,
                };
                self.push(tag);
            }
            0x30 => self.env(Node::This),
            // BALANCE.
            0x31 => {
                let of = pop(&mut frame.stack);
                let tag = self.add(Node::Balance(of));
                self.made(
                    tag,
                    Operation {
                        op: byte,
                        operands: (of, Tag::CONST),
                        values: (word(0), U256::ZERO),
                    },
                );
                self.push(tag);
            }
            0x32 => self.env(Node::Origin),
            0x33 => self.env(Node::Caller),
            0x34 => match frame.value {
                Some(tag) => frame.stack.push(tag),
                None => self.env(Node::CallValue),
            },
            // CALLDATALOAD.
            0x35 => {
                pop(&mut frame.stack);
                let tag = small(0).map_or(Tag::UNKNOWN, |offset| self.calldata(offset));
                self.push(tag);
            }
            // CALLDATACOPY.
            0x37 => {
                frame.stack.truncate(frame.stack.len().saturating_sub(3));
                if let (Some(to), Some(from), Some(len)) = (small(0), small(1), small(2)) {
                    clear(&mut frame.memory, to, len);
                    // A proxy copies its calldata whole, selector first: its argument words
                    // start four bytes in.
                    let words = (0..len / 32).map(|k| k * 32);
                    let arguments = (0..len.saturating_sub(4) / 32).map(|k| k * 32 + 4);
                    for k in words.chain(arguments) {
                        let tag = self.calldata(from.saturating_add(k));
                        if let Some(frame) = self.frames.last_mut() {
                            frame.memory.insert(to.saturating_add(k), tag);
                        }
                    }
                }
            }
            // RETURNDATACOPY.
            0x3e => {
                frame.stack.truncate(frame.stack.len().saturating_sub(3));
                if let (Some(to), Some(from), Some(len)) = (small(0), small(1), small(2)) {
                    clear(&mut frame.memory, to, len);
                    for k in (0..len / 32).map(|k| k * 32) {
                        if let Some(&tag) = frame.returned.get(&from.saturating_add(k)) {
                            frame.memory.insert(to.saturating_add(k), tag);
                        }
                    }
                }
            }
            0x42 => self.env(Node::Timestamp),
            0x43 => self.env(Node::Number),
            // SELFBALANCE, kept as the balance of its own account.
            0x47 => {
                let tag = self.add(Node::SelfBalance);
                let own = U256::from_be_slice(at.address.as_slice());
                self.made(
                    tag,
                    Operation {
                        op: 0x31,
                        operands: (Tag::CONST, Tag::CONST),
                        values: (own, U256::ZERO),
                    },
                );
                self.push(tag);
            }
            // POP.
            0x50 => {
                pop(&mut frame.stack);
            }
            // MLOAD.
            0x51 => {
                pop(&mut frame.stack);
                let tag = small(0)
                    .and_then(|offset| frame.memory.get(&offset).copied())
                    .unwrap_or(Tag::UNKNOWN);
                frame.stack.push(tag);
            }
            // MSTORE.
            0x52 => {
                pop(&mut frame.stack);
                let tag = pop(&mut frame.stack);
                if let Some(offset) = small(0) {
                    clear(&mut frame.memory, offset, 32);
                    frame.memory.insert(offset, tag);
                }
            }
            // MSTORE8.
            0x53 => {
                frame.stack.truncate(frame.stack.len().saturating_sub(2));
                if let Some(offset) = small(0) {
                    clear(&mut frame.memory, offset, 1);
                }
            }
            // SLOAD.
            0x54 => {
                let slot = pop(&mut frame.stack);
                let tag = self.add(Node::Load {
                    address: at.address,
                    slot,
                    key: word(0),
                });
                self.push(tag);
            }
            // JUMPI.
            0x57 => {
                let cond = frame
                    .stack
                    .len()
                    .checked_sub(2)
                    .map(|i| frame.stack.remove(i));
                frame.stack.truncate(frame.stack.len().saturating_sub(1));
                self.pending = Some((at.hash, at.pc, cond.unwrap_or(Tag::UNKNOWN)));
            }
            // MCOPY.
            0x5e => {
                frame.stack.truncate(frame.stack.len().saturating_sub(3));
                if let (Some(to), Some(from), Some(len)) = (small(0), small(1), small(2)) {
                    let copied: Vec<(u32, Tag)> = frame
                        .memory
                        .iter()
                        .filter(|&(&k, _)| {
                            k >= from && k.saturating_add(32) <= from.saturating_add(len)
                        })
                        .map(|(&k, &tag)| (to.saturating_add(k - from), tag))
                        .collect();
                    clear(&mut frame.memory, to, len);
                    frame.memory.extend(copied);
                }
            }
            // CALL, CALLCODE, DELEGATECALL, STATICCALL.
            0xf1 | 0xf2 | 0xf4 | 0xfa => {
                // The value's word, for the two that take one, comes before the arguments.
                let skip = usize::from(matches!(byte, 0xf1 | 0xf2));
                let callee = Address::from_word(B256::from(word(1).to_be_bytes::<32>()));
                let args = (small(2 + skip), small(3 + skip));
                let ret = (small(4 + skip), small(5 + skip));
                let value = match byte {
                    0xf1 | 0xf2 => Some(
                        (frame.stack.len().checked_sub(3))
                            .and_then(|i| frame.stack.get(i))
                            .copied()
                            .unwrap_or(Tag::UNKNOWN),
                    ),
                    // A delegated call has its caller's, for a proxy the transaction's.
                    0xf4 => frame.value,
                    _ => Some(Tag::CONST),
                };
                frame
                    .stack
                    .truncate(frame.stack.len().saturating_sub(6 + skip));
                frame.stack.push(Tag::UNKNOWN);
                frame.returned.clear();
                let input = match args {
                    (Some(offset), Some(len)) => rebased(&frame.memory, offset, len),
                    (Some(_) | None, _) => FxHashMap::default(),
                };
                frame.call = match ret {
                    (Some(offset), Some(len)) => Some((callee, offset, len)),
                    (Some(_) | None, _) => Some((callee, 0, 0)),
                };
                self.next_input = Some(input);
                self.next_value = value;
            }
            // CREATE, CREATE2.
            0xf0 | 0xf5 => {
                let args = if byte == 0xf0 { 3 } else { 4 };
                self.next_value = Some(frame.stack.last().copied().unwrap_or(Tag::UNKNOWN));
                frame.stack.truncate(frame.stack.len().saturating_sub(args));
                frame.stack.push(Tag::UNKNOWN);
                frame.returned.clear();
                frame.call = Some((Address::ZERO, 0, 0));
                self.next_input = Some(FxHashMap::default());
            }
            // RETURN, REVERT.
            0xf3 | 0xfd => {
                frame.stack.truncate(frame.stack.len().saturating_sub(2));
                self.returning = match (small(0), small(1)) {
                    (Some(offset), Some(len)) => rebased(&frame.memory, offset, len),
                    (Some(_) | None, _) => FxHashMap::default(),
                };
            }
            _ => {
                let (pops, pushes) = Opcode::from_byte(byte).stack_io();
                frame.stack.truncate(frame.stack.len().saturating_sub(pops));
                frame
                    .stack
                    .extend(std::iter::repeat_n(Tag::UNKNOWN, pushes));
                // An instruction that writes memory this doesn't model leaves it unknown.
                if matches!(byte, 0x39 | 0x3c)
                    && let (Some(to), Some(len)) = (small(0), small(2 + usize::from(byte == 0x3c)))
                {
                    clear(&mut frame.memory, to, len);
                }
            }
        }
    }

    fn push(&mut self, tag: Tag) {
        if let Some(frame) = self.frames.last_mut() {
            frame.stack.push(tag);
        }
    }

    fn env(&mut self, node: Node) {
        let tag = self.add(node);
        self.push(tag);
    }

    fn start(&mut self) {
        // A transaction's own frame starts with no frame below it.
        let input = self.next_input.take();
        let value = self.next_value.take();
        let nested = !self.frames.is_empty();
        self.frames.push(Shadow {
            input: nested.then(|| input.unwrap_or_default()),
            value: value.filter(|_| nested),
            ..Shadow::default()
        });
    }
}

fn pop(stack: &mut Vec<Tag>) -> Tag {
    stack.pop().unwrap_or(Tag::UNKNOWN)
}

/// Forgets the words of `memory` that overlap `len` bytes from `offset`.
fn clear(memory: &mut FxHashMap<u32, Tag>, offset: u32, len: u32) {
    if len == 0 {
        return;
    }
    let end = offset.saturating_add(len);
    memory.retain(|&k, _| k.saturating_add(32) <= offset || k >= end);
}

/// The words of `memory` within `len` bytes from `offset`, by their offset from it.
fn rebased(memory: &FxHashMap<u32, Tag>, offset: u32, len: u32) -> FxHashMap<u32, Tag> {
    let end = offset.saturating_add(len);
    memory
        .iter()
        .filter(|&(&k, _)| k >= offset && k.saturating_add(32) <= end)
        .map(|(&k, &tag)| (k - offset, tag))
        .collect()
}

impl Recorder for Origins {
    const ON: bool = true;
    const COMPARE: bool = false;
    const STEP: bool = true;

    fn steps(&self) -> bool {
        !self.counting
    }

    fn branch(&mut self, _: Address, pc: u32, taken: bool) {
        if self.counting {
            self.counted += 1;
            return;
        }
        if let Some((code, at, cond)) = self.pending.take()
            && at == pc
        {
            self.conds.push(Cond {
                code,
                pc,
                taken,
                cond,
            });
        }
    }

    fn storage(&mut self, _: Address, _: U256, _: bool) {}

    fn hash(&mut self, _: Address, _: &[u8], _: U256) {}

    fn enter(&mut self, code_address: Address) {
        if self.counting {
            return;
        }
        self.entered.insert(code_address);
        self.start();
    }

    fn enter_init(&mut self, _: Address) {
        if !self.counting {
            self.start();
        }
    }

    fn exit(&mut self, _: bool) {
        self.frames.pop();
        let returning = std::mem::take(&mut self.returning);
        let Some(frame) = self.frames.last() else {
            return;
        };
        let Some((callee, offset, len)) = frame.call else {
            return;
        };
        let returned: FxHashMap<u32, Tag> = returning
            .into_iter()
            .map(|(at, inner)| {
                let tag = self.add(Node::Returned {
                    callee,
                    offset: at,
                    inner,
                });
                (at, tag)
            })
            .collect();
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        clear(&mut frame.memory, offset, len);
        for (&at, &tag) in &returned {
            if at.saturating_add(32) <= len {
                frame.memory.insert(offset.saturating_add(at), tag);
            }
        }
        frame.returned = returned;
    }

    fn jump(&mut self, _: Address, _: u32, _: u32) {}

    fn sstore(&mut self, _: Address, _: u32, _: U256, _: U256, _: U256) {}

    fn compare(&mut self, _: Option<(Address, u32)>, _: Cmp, _: U256, _: U256) {}

    fn step(&mut self, at: &Executing<'_>) {
        self.step_frame(at);
    }
}
