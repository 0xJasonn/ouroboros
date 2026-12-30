//! Symbolic expressions for the ouroboros EVM engine: a hash-consed arena of Boolean,
//! bitvector and array terms whose constructors fold constants with EVM semantics.
//!
//! ```
//! use alloy_primitives::U256;
//! use ouroboros_expr::{BinOp, ExprPool, Model, Node, Sort, Value, Width, eval};
//!
//! let mut pool = ExprPool::new();
//! let x = pool.var("x", Sort::BitVec(Width::WORD))?;
//! let one = pool.word(U256::from(1));
//! let sum = pool.bin(BinOp::Add, x, one)?;
//! let five = pool.word(U256::from(5));
//! let cond = pool.eq(sum, five)?;
//!
//! let &Node::Var(var) = pool.node(x) else { unreachable!("var builds a variable") };
//! let mut model = Model::new();
//! model.assign(&pool, var, Value::word(U256::from(4)))?;
//! assert_eq!(eval(&pool, &model, cond), Value::Bool(true));
//! # Ok::<(), ouroboros_expr::SortError>(())
//! ```

pub mod crypto;
mod eval;
pub mod evm;
mod idioms;
mod node;
mod normal;
mod pool;
pub mod precompile;
mod slots;
pub mod snapshot;
mod sort;
mod substitute;

pub use eval::{ArrayValue, Evaluator, Model, Value, Values, eval, evaluated};
pub use node::{Args, BinOp, ConstId, ExprId, FunId, Node, VarId};
pub use pool::{
    ACCOUNT_ID_PREFIX, ExprPool, FunDecl, HASH_FLOOR, Interpretation, PoolId, Positions, Signing,
    SortError,
};
pub use slots::{selector_key, slot_inputs};
pub use sort::{Sort, Width};
