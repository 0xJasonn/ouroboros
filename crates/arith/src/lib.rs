//! Exact linear arithmetic for the in-house branch checker: a rational type with inline,
//! fixed-width and unbounded tiers, a backtrackable simplex, an independent checker for the
//! Farkas certificates it reports, and a DPLL(T) solver that runs the simplex as a theory of the
//! platsat CDCL search.

mod delta;
mod diophantine;
pub mod farkas;
mod poly;
mod rat;
mod simplex;
mod solver;

pub use delta::Delta;
pub use farkas::{Constraint, Rel, Side, gcd_refutes, refutes};
pub use platsat::{Lit, Var as BoolVar};
pub use rat::Rat;
pub use rat::work as rat_work;
pub use simplex::{Asserted, Conflict, Implied, Simplex, Tag, Var};
pub use solver::{Answer, Limits, Solver, Work};
