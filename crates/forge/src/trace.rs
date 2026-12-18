//! The call trace of a replayed sequence, for `-vv`: each call's nested calls, events,
//! storage writes and how each frame ended, read from the concrete interpreter's
//! instruction hook ([`Recorder::step`]) during a rerun, never during a search.
//!
//! Names come from the project's artifacts: a contract by its code, a function by its
//! selector and an event by its first topic, among every ABI the index holds. What none
//! names is shown as an address, a selector or raw topics.

use std::collections::BTreeMap;

use alloy_dyn_abi::{DynSolValue, EventExt, FunctionExt, JsonAbiExt};
use alloy_json_abi::{Event, Function};
use alloy_primitives::{Address, B256, U256};
use ouroboros_concrete::{Cmp, Executing, Recorder};
use ouroboros_evm::abi::show_address;
use ouroboros_evm::forge_env::{CHEATCODES, CONSOLE, SVM};

use crate::abi::real_selector;
use crate::artifacts::Index;

/// The most calldata, return data or event data a trace line shows in hex.
const SHOWN_BYTES: usize = 132;

/// What a frame did, in order, at its nesting depth: 1 for the transaction's own frame.
#[derive(Clone, Debug)]
enum Line {
    Call {
        kind: &'static str,
        to: Address,
        value: Option<U256>,
        input: Vec<u8>,
    },
    Create {
        value: U256,
    },
    Store {
        address: Address,
        key: U256,
        old: U256,
        new: U256,
    },
    Log {
        address: Address,
        topics: Vec<B256>,
        data: Vec<u8>,
    },
    Exit {
        success: bool,
        output: Vec<u8>,
        /// Whether the frame was a creation's, whose output is the code it deployed.
        created: bool,
    },
}

/// Records [`Line`]s for a rerun.
#[derive(Default)]
pub(crate) struct Tracer {
    lines: Vec<(u32, Line)>,
    depth: u32,
    /// Whether each open frame is a creation's.
    creating: Vec<bool>,
    /// What the frame about to halt returns or reverts with.
    output: Vec<u8>,
}

impl Tracer {
    /// The lines since the last take.
    fn take(&mut self) -> Vec<(u32, Line)> {
        std::mem::take(&mut self.lines)
    }
}

/// `size` bytes of `memory` at `offset`, zero past its end, as the instruction would read
/// them once memory grew.
fn read(memory: &[u8], offset: U256, size: U256) -> Vec<u8> {
    let (Ok(offset), Ok(size)) = (usize::try_from(offset), usize::try_from(size)) else {
        return Vec::new();
    };
    let size = size.min(1 << 16);
    (0..size)
        .map(|at| {
            offset
                .checked_add(at)
                .and_then(|at| memory.get(at))
                .copied()
                .unwrap_or(0)
        })
        .collect()
}

impl Recorder for Tracer {
    const ON: bool = true;
    const COMPARE: bool = false;
    const STEP: bool = true;

    fn branch(&mut self, _: Address, _: u32, _: bool) {}

    fn storage(&mut self, _: Address, _: U256, _: bool) {}

    fn hash(&mut self, _: Address, _: &[u8], _: U256) {}

    fn enter(&mut self, _: Address) {
        self.depth += 1;
        self.creating.push(false);
    }

    fn enter_init(&mut self, _: Address) {
        self.depth += 1;
        self.creating.push(true);
    }

    fn exit(&mut self, success: bool) {
        let output = std::mem::take(&mut self.output);
        let created = self.creating.pop().unwrap_or(false);
        self.lines.push((
            self.depth,
            Line::Exit {
                success,
                output,
                created,
            },
        ));
        self.depth = self.depth.saturating_sub(1);
    }

    fn jump(&mut self, _: Address, _: u32, _: u32) {}

    fn sstore(&mut self, address: Address, _: u32, key: U256, old: U256, new: U256) {
        self.lines.push((
            self.depth,
            Line::Store {
                address,
                key,
                old,
                new,
            },
        ));
    }

    fn compare(&mut self, _: Option<(Address, u32)>, _: Cmp, _: U256, _: U256) {}

    fn step(&mut self, executing: &Executing<'_>) {
        if executing.fused {
            return;
        }
        let Some(&opcode) = usize::try_from(executing.pc)
            .ok()
            .and_then(|pc| executing.code.get(pc))
        else {
            return;
        };
        let stack = executing.stack;
        // The `n`th word from the top.
        let top = |n: usize| {
            stack
                .len()
                .checked_sub(n + 1)
                .and_then(|at| stack.get(at))
                .copied()
                .unwrap_or_default()
        };
        let address = |word: U256| Address::from_word(B256::from(word));
        let line = match opcode {
            // CALL and CALLCODE: gas, to, value, args offset, args size.
            0xf1 | 0xf2 => Line::Call {
                kind: if opcode == 0xf1 { "call" } else { "callcode" },
                to: address(top(1)),
                value: Some(top(2)),
                input: read(executing.memory, top(3), top(4)),
            },
            // DELEGATECALL and STATICCALL: gas, to, args offset, args size.
            0xf4 | 0xfa => Line::Call {
                kind: if opcode == 0xf4 {
                    "delegatecall"
                } else {
                    "staticcall"
                },
                to: address(top(1)),
                value: None,
                input: read(executing.memory, top(2), top(3)),
            },
            0xf0 | 0xf5 => Line::Create { value: top(0) },
            // LOG0 to LOG4: offset, size, then the topics.
            0xa0..=0xa4 => Line::Log {
                address: executing.address,
                topics: (0..usize::from(opcode - 0xa0))
                    .map(|n| B256::from(top(2 + n)))
                    .collect(),
                data: read(executing.memory, top(0), top(1)),
            },
            // RETURN and REVERT: what the frame's exit shows.
            0xf3 | 0xfd => {
                self.output = read(executing.memory, top(0), top(1));
                return;
            }
            _ => return,
        };
        self.lines.push((self.depth, line));
    }
}

/// Names for what a trace shows, from every ABI and deployed code `index` holds.
pub(crate) struct Names<'a> {
    index: &'a Index,
    functions: BTreeMap<[u8; 4], &'a Function>,
    events: BTreeMap<B256, &'a Event>,
}

impl<'a> Names<'a> {
    pub(crate) fn new(index: &'a Index) -> Self {
        let mut functions = BTreeMap::new();
        let mut events = BTreeMap::new();
        for artifact in index.artifacts() {
            for function in artifact.abi.functions() {
                functions.entry(real_selector(function)).or_insert(function);
            }
            for event in artifact.abi.events() {
                events.entry(event.selector()).or_insert(event);
            }
        }
        Self {
            index,
            functions,
            events,
        }
    }

    /// The contract at `address`, whose code is `code`: its artifact's name, or the
    /// address.
    fn contract(&self, address: Address, code: Option<&[u8]>) -> String {
        match address {
            CHEATCODES => return String::from("vm"),
            SVM => return String::from("svm"),
            CONSOLE => return String::from("console"),
            _ => {}
        }
        code.filter(|code| !code.is_empty())
            .and_then(|code| self.index.deployed_as(code).next())
            .map_or_else(|| show_address(address), |artifact| artifact.name.clone())
    }

    /// The function a call with `input` calls, if an ABI has its selector.
    fn function(&self, input: &[u8]) -> Option<&'a Function> {
        let (selector, _) = input.split_first_chunk::<4>()?;
        self.functions.get(selector).copied()
    }

    /// A call's input as `name(args)`, or its bytes when no ABI has its selector or they
    /// don't decode.
    fn call(&self, input: &[u8]) -> String {
        let Some((selector, args)) = input.split_first_chunk::<4>() else {
            return if input.is_empty() {
                String::from("receive()")
            } else {
                format!("fallback({})", hex(input))
            };
        };
        match self.functions.get(selector) {
            Some(function) => match function.abi_decode_input(args) {
                Ok(values) => format!("{}({})", function.name, shown(&values)),
                Err(_) => format!("{}({})", function.name, hex(args)),
            },
            None => format!("fallback({})", hex(input)),
        }
    }

    /// An event as `Name(args)`, or its topics and data when no ABI has it.
    fn log(&self, topics: &[B256], data: &[u8]) -> String {
        if let Some(event) = topics.first().and_then(|topic| self.events.get(topic))
            && let Ok(decoded) = event.decode_log_parts(topics.iter().copied(), data)
        {
            let mut values = decoded.indexed;
            values.extend(decoded.body);
            return format!("{}({})", event.name, shown(&values));
        }
        let topics: Vec<String> = topics.iter().map(ToString::to_string).collect();
        format!("log [{}] {}", topics.join(", "), hex(data))
    }
}

fn hex(bytes: &[u8]) -> String {
    match bytes.get(..SHOWN_BYTES) {
        Some(shown) if bytes.len() > SHOWN_BYTES => {
            format!(
                "0x{}… ({} bytes)",
                alloy_primitives::hex::encode(shown),
                bytes.len()
            )
        }
        Some(_) | None => format!("0x{}", alloy_primitives::hex::encode(bytes)),
    }
}

fn shown(values: &[DynSolValue]) -> String {
    values.iter().map(value).collect::<Vec<_>>().join(", ")
}

fn value(value: &DynSolValue) -> String {
    match value {
        DynSolValue::Address(address) => show_address(*address),
        DynSolValue::Bool(bool) => bool.to_string(),
        DynSolValue::Int(int, _) => int.to_string(),
        DynSolValue::Uint(uint, _) => uint.to_string(),
        DynSolValue::FixedBytes(word, size) => hex(word.get(..*size).unwrap_or_default()),
        DynSolValue::Bytes(bytes) => hex(bytes),
        DynSolValue::String(text) => format!("{text:?}"),
        DynSolValue::Function(function) => hex(function.as_slice()),
        DynSolValue::Array(items) | DynSolValue::FixedArray(items) => {
            format!("[{}]", shown(items))
        }
        DynSolValue::Tuple(items) => format!("({})", shown(items)),
    }
}

/// How a frame that ended with `output` shows: what `function` returns decoded by its
/// outputs, `Error(string)` and `Panic(uint256)` decoded, anything else in hex.
fn ended(success: bool, output: &[u8], function: Option<&Function>) -> String {
    if success {
        if output.is_empty() {
            return String::from("← ok");
        }
        return match function.map(|function| function.abi_decode_output(output)) {
            Some(Ok(values)) => format!("← ok {}", shown(&values)),
            Some(Err(_)) | None => format!("← ok {}", hex(output)),
        };
    }
    let reason = match output.split_first_chunk::<4>() {
        Some(([0x08, 0xc3, 0x79, 0xa0], rest)) => alloy_dyn_abi::DynSolType::String
            .abi_decode(rest)
            .ok()
            .and_then(|text| text.as_str().map(|text| format!("Error({text:?})"))),
        Some(([0x4e, 0x48, 0x7b, 0x71], rest)) if rest.len() == 32 => {
            Some(format!("Panic({:#x})", U256::from_be_slice(rest)))
        }
        Some(_) | None => None,
    };
    format!("← revert {}", reason.unwrap_or_else(|| hex(output)))
}

/// `lines`, one call's, as indented text: what the call's own frame did at the first level.
/// `code` gives an account's code as the world held it after the call.
fn render<'c>(
    lines: &[(u32, Line)],
    names: &Names<'_>,
    code: impl Fn(Address) -> Option<&'c [u8]>,
) -> Vec<String> {
    // The function each open frame runs, by depth, for its return values.
    let mut callees: Vec<Option<&Function>> = Vec::new();
    lines
        .iter()
        .map(|(depth, line)| {
            let indent = "  ".repeat(usize::try_from(depth.saturating_sub(1)).unwrap_or(0));
            let text = match line {
                Line::Call {
                    kind,
                    to,
                    value,
                    input,
                } => {
                    let sent = value
                        .filter(|value| !value.is_zero())
                        .map_or_else(String::new, |value| format!(" value={value}"));
                    let callee = usize::try_from(*depth).map_or(0, |depth| depth + 1);
                    callees.resize(callees.len().max(callee + 1), None);
                    if let Some(slot) = callees.get_mut(callee) {
                        *slot = names.function(input);
                    }
                    let kind = if *kind == "call" {
                        String::new()
                    } else {
                        format!("{kind} ")
                    };
                    format!(
                        "→ {kind}{}.{}{sent}",
                        names.contract(*to, code(*to)),
                        names.call(input)
                    )
                }
                Line::Create { value } => {
                    if value.is_zero() {
                        String::from("→ create")
                    } else {
                        format!("→ create value={value}")
                    }
                }
                Line::Store {
                    address,
                    key,
                    old,
                    new,
                } => format!(
                    "sstore {}[{key:#x}]: {old:#x} → {new:#x}",
                    names.contract(*address, code(*address))
                ),
                Line::Log {
                    address,
                    topics,
                    data,
                } => format!(
                    "emit {}.{}",
                    names.contract(*address, code(*address)),
                    names.log(topics, data)
                ),
                Line::Exit {
                    success,
                    output,
                    created,
                } => {
                    let function = usize::try_from(*depth)
                        .ok()
                        .and_then(|depth| callees.get_mut(depth))
                        .and_then(Option::take);
                    if *created && *success {
                        let name = names
                            .index
                            .deployed_as(output)
                            .next()
                            .map_or_else(|| String::from("code"), |artifact| artifact.name.clone());
                        format!("← created {name} ({} bytes)", output.len())
                    } else {
                        ended(*success, output, function)
                    }
                }
            };
            format!("{indent}{text}")
        })
        .collect()
}

/// A replay's traces, as lines of text.
#[derive(Clone, Debug, Default)]
pub(crate) struct Traces {
    /// The deployment of the test contract and its `setUp()`.
    pub(crate) set_up: Vec<String>,
    /// Each call's, in order.
    pub(crate) calls: Vec<Vec<String>>,
}

/// Reruns `calls` on `interp`, set up and deployed with a [`Tracer`], and returns the setUp's
/// trace and each call's.
pub(crate) fn calls(
    interp: &mut ouroboros_concrete::Interp<'_, Tracer>,
    calls: &[crate::replay::Call],
    names: &Names<'_>,
) -> Result<Traces, crate::replay::Disagreement> {
    let lines = interp.rec.take();
    let set_up = rendered(interp, &lines, names);
    let mut traces = Vec::with_capacity(calls.len());
    for call in calls {
        crate::replay::run_call(interp, call)?;
        let lines = interp.rec.take();
        traces.push(rendered(interp, &lines, names));
    }
    Ok(Traces {
        set_up,
        calls: traces,
    })
}

/// [`render`] with the code `interp`'s world holds.
fn rendered(
    interp: &ouroboros_concrete::Interp<'_, Tracer>,
    lines: &[(u32, Line)],
    names: &Names<'_>,
) -> Vec<String> {
    let world = &interp.world;
    render(lines, names, |address| {
        world
            .accounts
            .get(&address)
            .map(|account| account.code.bytes())
    })
}
