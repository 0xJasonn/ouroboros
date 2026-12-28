//! The EVM instruction set as of Osaka.

use alloy_primitives::U256;

use crate::Hardfork;

/// How deep into the stack a `DUP` or `SWAP` reaches: 1 to 16.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Depth(u8);

impl Depth {
    pub fn get(self) -> usize {
        usize::from(self.0)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Opcode {
    Stop,
    Add,
    Mul,
    Sub,
    Div,
    SDiv,
    Mod,
    SMod,
    AddMod,
    MulMod,
    Exp,
    SignExtend,
    Lt,
    Gt,
    Slt,
    Sgt,
    Eq,
    IsZero,
    And,
    Or,
    Xor,
    Not,
    Byte,
    Shl,
    Shr,
    Sar,
    Clz,
    Keccak256,
    Address,
    Balance,
    Origin,
    Caller,
    CallValue,
    CallDataLoad,
    CallDataSize,
    CallDataCopy,
    CodeSize,
    CodeCopy,
    GasPrice,
    ExtCodeSize,
    ExtCodeCopy,
    ReturnDataSize,
    ReturnDataCopy,
    ExtCodeHash,
    BlockHash,
    Coinbase,
    Timestamp,
    Number,
    PrevRandao,
    GasLimit,
    ChainId,
    SelfBalance,
    BaseFee,
    BlobHash,
    BlobBaseFee,
    Pop,
    MLoad,
    MStore,
    MStore8,
    SLoad,
    SStore,
    Jump,
    JumpI,
    Pc,
    MSize,
    Gas,
    JumpDest,
    TLoad,
    TStore,
    MCopy,
    /// `PUSH0` to `PUSH32`. Push data cut off by the end of the code reads as zeros.
    Push {
        size: u8,
        value: U256,
    },
    Dup(Depth),
    Swap(Depth),
    Log {
        topics: u8,
    },
    Create,
    Call,
    CallCode,
    Return,
    DelegateCall,
    Create2,
    StaticCall,
    Revert,
    /// `0xfe`, the designated invalid instruction.
    Invalid,
    SelfDestruct,
    /// A byte that is no instruction. Executing it halts like `INVALID`.
    Unknown(u8),
}

impl Opcode {
    /// The instruction `byte` starts, except `PUSH`, whose data the decoder reads.
    pub fn from_byte(byte: u8) -> Self {
        match byte {
            0x00 => Self::Stop,
            0x01 => Self::Add,
            0x02 => Self::Mul,
            0x03 => Self::Sub,
            0x04 => Self::Div,
            0x05 => Self::SDiv,
            0x06 => Self::Mod,
            0x07 => Self::SMod,
            0x08 => Self::AddMod,
            0x09 => Self::MulMod,
            0x0a => Self::Exp,
            0x0b => Self::SignExtend,
            0x10 => Self::Lt,
            0x11 => Self::Gt,
            0x12 => Self::Slt,
            0x13 => Self::Sgt,
            0x14 => Self::Eq,
            0x15 => Self::IsZero,
            0x16 => Self::And,
            0x17 => Self::Or,
            0x18 => Self::Xor,
            0x19 => Self::Not,
            0x1a => Self::Byte,
            0x1b => Self::Shl,
            0x1c => Self::Shr,
            0x1d => Self::Sar,
            0x1e => Self::Clz,
            0x20 => Self::Keccak256,
            0x30 => Self::Address,
            0x31 => Self::Balance,
            0x32 => Self::Origin,
            0x33 => Self::Caller,
            0x34 => Self::CallValue,
            0x35 => Self::CallDataLoad,
            0x36 => Self::CallDataSize,
            0x37 => Self::CallDataCopy,
            0x38 => Self::CodeSize,
            0x39 => Self::CodeCopy,
            0x3a => Self::GasPrice,
            0x3b => Self::ExtCodeSize,
            0x3c => Self::ExtCodeCopy,
            0x3d => Self::ReturnDataSize,
            0x3e => Self::ReturnDataCopy,
            0x3f => Self::ExtCodeHash,
            0x40 => Self::BlockHash,
            0x41 => Self::Coinbase,
            0x42 => Self::Timestamp,
            0x43 => Self::Number,
            0x44 => Self::PrevRandao,
            0x45 => Self::GasLimit,
            0x46 => Self::ChainId,
            0x47 => Self::SelfBalance,
            0x48 => Self::BaseFee,
            0x49 => Self::BlobHash,
            0x4a => Self::BlobBaseFee,
            0x50 => Self::Pop,
            0x51 => Self::MLoad,
            0x52 => Self::MStore,
            0x53 => Self::MStore8,
            0x54 => Self::SLoad,
            0x55 => Self::SStore,
            0x56 => Self::Jump,
            0x57 => Self::JumpI,
            0x58 => Self::Pc,
            0x59 => Self::MSize,
            0x5a => Self::Gas,
            0x5b => Self::JumpDest,
            0x5c => Self::TLoad,
            0x5d => Self::TStore,
            0x5e => Self::MCopy,
            0x80..=0x8f => Self::Dup(Depth(byte - 0x7f)),
            0x90..=0x9f => Self::Swap(Depth(byte - 0x8f)),
            0xa0..=0xa4 => Self::Log {
                topics: byte - 0xa0,
            },
            0xf0 => Self::Create,
            0xf1 => Self::Call,
            0xf2 => Self::CallCode,
            0xf3 => Self::Return,
            0xf4 => Self::DelegateCall,
            0xf5 => Self::Create2,
            0xfa => Self::StaticCall,
            0xfd => Self::Revert,
            0xfe => Self::Invalid,
            0xff => Self::SelfDestruct,
            other => Self::Unknown(other),
        }
    }

    /// How many items the instruction pops, then pushes. A byte that is no instruction
    /// halts before touching the stack: (0, 0).
    pub fn stack_io(&self) -> (usize, usize) {
        match self {
            Self::Stop | Self::JumpDest | Self::Invalid | Self::Unknown(_) => (0, 0),
            Self::Add
            | Self::Mul
            | Self::Sub
            | Self::Div
            | Self::SDiv
            | Self::Mod
            | Self::SMod
            | Self::Exp
            | Self::SignExtend
            | Self::Lt
            | Self::Gt
            | Self::Slt
            | Self::Sgt
            | Self::Eq
            | Self::And
            | Self::Or
            | Self::Xor
            | Self::Byte
            | Self::Shl
            | Self::Shr
            | Self::Sar
            | Self::Keccak256 => (2, 1),
            Self::IsZero
            | Self::Not
            | Self::Clz
            | Self::Balance
            | Self::CallDataLoad
            | Self::ExtCodeSize
            | Self::ExtCodeHash
            | Self::BlockHash
            | Self::BlobHash
            | Self::MLoad
            | Self::SLoad
            | Self::TLoad => (1, 1),
            Self::Address
            | Self::Origin
            | Self::Caller
            | Self::CallValue
            | Self::CallDataSize
            | Self::CodeSize
            | Self::GasPrice
            | Self::ReturnDataSize
            | Self::Coinbase
            | Self::Timestamp
            | Self::Number
            | Self::PrevRandao
            | Self::GasLimit
            | Self::ChainId
            | Self::SelfBalance
            | Self::BaseFee
            | Self::BlobBaseFee
            | Self::Pc
            | Self::MSize
            | Self::Gas
            | Self::Push { size: _, value: _ } => (0, 1),
            Self::CallDataCopy | Self::CodeCopy | Self::ReturnDataCopy | Self::MCopy => (3, 0),
            Self::ExtCodeCopy => (4, 0),
            Self::Pop | Self::Jump | Self::SelfDestruct => (1, 0),
            Self::MStore
            | Self::MStore8
            | Self::SStore
            | Self::TStore
            | Self::JumpI
            | Self::Return
            | Self::Revert => (2, 0),
            Self::Dup(depth) => (depth.get(), depth.get() + 1),
            Self::Swap(depth) => (depth.get() + 1, depth.get() + 1),
            Self::Log { topics } => (2 + usize::from(*topics), 0),
            Self::AddMod | Self::MulMod | Self::Create => (3, 1),
            Self::Create2 => (4, 1),
            Self::Call | Self::CallCode => (7, 1),
            Self::DelegateCall | Self::StaticCall => (6, 1),
        }
    }

    /// The newest fork that [`Opcode::added`] names: from it on, every instruction is in.
    pub const NEWEST_ADDED: Hardfork = Hardfork::Osaka;

    /// The fork that added this instruction and its byte, for those added after Frontier:
    /// before that fork it halts as `INVALID` does.
    pub fn added(&self) -> Option<(Hardfork, u8)> {
        match self {
            Self::DelegateCall => Some((Hardfork::Homestead, 0xf4)),
            Self::ReturnDataSize => Some((Hardfork::Byzantium, 0x3d)),
            Self::ReturnDataCopy => Some((Hardfork::Byzantium, 0x3e)),
            Self::StaticCall => Some((Hardfork::Byzantium, 0xfa)),
            Self::Revert => Some((Hardfork::Byzantium, 0xfd)),
            Self::Shl => Some((Hardfork::Petersburg, 0x1b)),
            Self::Shr => Some((Hardfork::Petersburg, 0x1c)),
            Self::Sar => Some((Hardfork::Petersburg, 0x1d)),
            Self::ExtCodeHash => Some((Hardfork::Petersburg, 0x3f)),
            Self::Create2 => Some((Hardfork::Petersburg, 0xf5)),
            Self::ChainId => Some((Hardfork::Istanbul, 0x46)),
            Self::SelfBalance => Some((Hardfork::Istanbul, 0x47)),
            Self::BaseFee => Some((Hardfork::London, 0x48)),
            Self::Push { size: 0, value: _ } => Some((Hardfork::Shanghai, 0x5f)),
            Self::BlobHash => Some((Hardfork::Cancun, 0x49)),
            Self::BlobBaseFee => Some((Hardfork::Cancun, 0x4a)),
            Self::TLoad => Some((Hardfork::Cancun, 0x5c)),
            Self::TStore => Some((Hardfork::Cancun, 0x5d)),
            Self::MCopy => Some((Hardfork::Cancun, 0x5e)),
            Self::Clz => Some((Hardfork::Osaka, 0x1e)),
            Self::Stop
            | Self::Add
            | Self::Mul
            | Self::Sub
            | Self::Div
            | Self::SDiv
            | Self::Mod
            | Self::SMod
            | Self::AddMod
            | Self::MulMod
            | Self::Exp
            | Self::SignExtend
            | Self::Lt
            | Self::Gt
            | Self::Slt
            | Self::Sgt
            | Self::Eq
            | Self::IsZero
            | Self::And
            | Self::Or
            | Self::Xor
            | Self::Not
            | Self::Byte
            | Self::Keccak256
            | Self::Address
            | Self::Balance
            | Self::Origin
            | Self::Caller
            | Self::CallValue
            | Self::CallDataLoad
            | Self::CallDataSize
            | Self::CallDataCopy
            | Self::CodeSize
            | Self::CodeCopy
            | Self::GasPrice
            | Self::ExtCodeSize
            | Self::ExtCodeCopy
            | Self::BlockHash
            | Self::Coinbase
            | Self::Timestamp
            | Self::Number
            | Self::PrevRandao
            | Self::GasLimit
            | Self::Pop
            | Self::MLoad
            | Self::MStore
            | Self::MStore8
            | Self::SLoad
            | Self::SStore
            | Self::Jump
            | Self::JumpI
            | Self::Pc
            | Self::MSize
            | Self::Gas
            | Self::JumpDest
            | Self::Push { size: _, value: _ }
            | Self::Dup(_)
            | Self::Swap(_)
            | Self::Log { topics: _ }
            | Self::Create
            | Self::Call
            | Self::CallCode
            | Self::Return
            | Self::Invalid
            | Self::SelfDestruct
            | Self::Unknown(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Program;

    #[test]
    fn no_instruction_is_newer_than_the_newest_fork_named() {
        for byte in 0..=u8::MAX {
            let program = Program::decode(&[byte]);
            let op = &program.instrs()[0].op;
            if let Some((fork, added)) = op.added() {
                assert!(fork <= Opcode::NEWEST_ADDED, "{op:?} is added in {fork:?}");
                assert_eq!(added, byte);
            }
        }
    }

    #[test]
    fn stack_effects_match_evm2() {
        for byte in 0..=u8::MAX {
            let program = Program::decode(&[byte]);
            let op = &program.instrs()[0].op;
            // evm2 may know instructions of forks after ours; only ours are compared.
            if matches!(op, Opcode::Unknown(_)) {
                continue;
            }
            let theirs = evm2::interpreter::opcode::OpCode::new(byte)
                .unwrap_or_else(|| panic!("{op:?} is no evm2 opcode"));
            let (pops, pushes) = theirs.input_output();
            assert_eq!(
                op.stack_io(),
                (usize::from(pops), usize::from(pushes)),
                "{op:?}"
            );
        }
    }
}
