//! The ouroboros EVM: bytecode decoding and execution over stack values that are
//! concrete words or symbolic expressions.

pub mod abi;
mod access;
pub mod alias;
mod blocks;
/// forge's `expectRevert`, `expectEmit`, `expectCall` and `assumeNoRevert` messages and
/// markers, which a replay gives too.
pub mod expect {
    pub use crate::interp::expect::{
        ANONYMOUS, ASSUME, ASSUME_AGAIN, CHEATCODE_ERROR, COUNTED_AGAIN, COUNTED_OVERWRITTEN,
        EMIT_FAILED, ERROR, LOG_MISMATCH, LOWER_DEPTH, NOT_EMITTED, NOT_REVERTED, OTHER_REVERTER,
        abi_string, call_unmet_message, create_unmet_message, emitter_mismatch, expect_again,
        log_mismatch, mismatch, unmet, unwrapped,
    };
}
mod calldata;
mod dependence;
mod difference;
mod entries;
mod env;
mod flow;
pub mod forge_env;
mod graph;
mod hardfork;
mod intern;
mod interp;
mod layout;
mod memory;
mod opcode;
mod paths;
mod program;
pub mod progress;
mod quotient;
mod relevance;
mod storage;
mod trail;
mod word;

pub use access::{Access, Branch, Comparison, Relation, Slot, Wrap, Wraps};
pub use blocks::{Blocks, End, Target};
pub use dependence::{Class, Dependence, Vertex};
pub use entries::{Dispatch, Entry, EntryKind, JumpTable, Stuck as DispatchStuck, dispatch};
pub use env::{Account, Calldata, Env, Input};
pub use graph::{Graph, Leaf, MAX_CONTEXTS, MAX_DEPTH, Stats as GraphStats, Succ};
pub use hardfork::Hardfork;
pub use interp::{
    Branches, CalldataChoice, CalldataTarget, Clock, ConcreteAccount, Config, Created, EnvOr,
    EnvType, Exploration, Fork, GAS_PREFIX, HISTORY, HISTORY_CODE, Halt, Host, Inconclusive, Log,
    NoArtifacts, Outcome, Path, Solved, State, Stuck, StuckReason, To, TxInput, cheat_args_overrun,
    cheat_signature, cheats, explore, explore_tx, explore_tx_until, precompiles,
};
pub use layout::OVERRUN;
pub use memory::{Byte, MemSize, ReturnData, View};
pub use opcode::{Depth, Opcode};
pub use paths::{Edges, MAX_PATHS, NumberedPath, Numbering, PathEnd, Step};
pub use program::{Instr, Pc, Program, without_metadata};
pub use relevance::{Relevance, is_target};
pub use storage::{
    InitialStorage, MAX_BASE_ENTRIES, SlotLimit, Storage, fork_slots, fork_slots_account,
};
pub use trail::{Segment, Trail};
pub use word::Word;
pub use word::{block_hash_preimage, in_block_hash_window};
