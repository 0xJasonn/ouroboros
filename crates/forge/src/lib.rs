//! A Foundry test runner on the ouroboros engine: builds the project with forge, then runs
//! each test contract's `check`/`prove` functions with symbolic arguments and searches its
//! invariants, or fuzzes the invariants on the concrete interpreter ([`fuzz`]).

pub mod abi;
pub mod artifacts;
pub mod bytecode;
pub mod chimera;
pub mod diagnose;
pub mod env;
pub mod etherscan;
pub mod fuzz;
pub mod harness;
pub mod layout;
pub mod memory;
pub mod missed;
pub mod natspec;
pub mod progress;
pub mod reach;
pub mod replay;
pub mod repro;
pub mod runner;
pub mod settings;
mod shadow;
pub mod sources;
mod trace;
