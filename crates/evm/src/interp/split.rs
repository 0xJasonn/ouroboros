//! Calls whose outcome depends on whether their arguments are valid: `ecrecover` and the
//! other precompiles, the cheats taking a private key, `randomUint(min, max)`, `fee` and `chainId`, which take
//! 64 bits, and `roll`, which fills the history contract only when it moves forward. When
//! the path doesn't decide it, the call splits before it pops its operands, so each side
//! runs it again with the outcome known.

use alloy_primitives::{Address, U256, keccak256};
use ouroboros_expr::{ExprId, ExprPool};

use super::block::too_large;
use super::cheat::arg;
use super::crypto::{ECRECOVER, Signer, invalid_key, recovered};
use super::precompile;
use super::random::reversed_range;
use super::{CHEATCODES, Config, Exit, Machine, StuckReason};
use crate::word::well_sorted;

impl Machine {
    /// Whether `cond` holds, if it is constant or the path already assumed it or its
    /// negation.
    pub(super) fn decided(&self, pool: &ExprPool, cond: ExprId) -> Option<bool> {
        pool.bool_value(cond)
            .or_else(|| crate::alias::decided(pool, &self.constraints, cond))
    }

    /// Before a call to `to` pops its operands: a condition its outcome depends on that
    /// the path doesn't decide, if it is one of these calls. `to` is the callee the address
    /// resolved to, `None` for a fresh account. `pays` is whether the call takes a value,
    /// which shifts its operands. Reading the input expands memory as the call itself will.
    pub(super) fn validity_split(
        &mut self,
        pool: &mut ExprPool,
        config: &Config,
        to: Option<Address>,
        pays: bool,
    ) -> Result<Option<ExprId>, Exit> {
        let stack = &self.frame.stack;
        let peek = |depth: usize| {
            stack
                .len()
                .checked_sub(depth + 1)
                .and_then(|index| stack.get(index))
                .copied()
        };
        let operands = if pays { 3 } else { 2 };
        // Too few items: the call underflows, as evm2 checks the stack before the input.
        if stack.len() < operands + 4 {
            return Ok(None);
        }
        let (Some(to), Some(in_offset), Some(in_size)) = (to, peek(operands), peek(operands + 1))
        else {
            return Ok(None);
        };
        let precompile = precompile::modelled(to, config.hardfork);
        if to != ECRECOVER && to != CHEATCODES && precompile.is_none() {
            return Ok(None);
        }
        let input = self.read_region(
            pool,
            in_offset,
            in_size,
            config,
            StuckReason::SymbolicCallSize,
        )?;
        let conditions = if let Some(index) = precompile {
            match Self::precompile_condition(pool, index, &input, config.hardfork)? {
                Some(success) => vec![success],
                None => return Ok(None),
            }
        } else if to == ECRECOVER {
            let recovered = recovered(pool, &input);
            let zero = pool.word(U256::ZERO);
            let invalid = well_sorted(pool.eq(recovered, zero));
            vec![invalid]
        } else {
            let selector: Option<[u8; 4]> = input
                .get(..4)
                .and_then(|bytes| {
                    bytes
                        .iter()
                        .map(|byte| byte.concrete())
                        .collect::<Option<Vec<_>>>()
                })
                .and_then(|bytes| bytes.try_into().ok());
            let Some(selector) = selector else {
                return Ok(None);
            };
            let args = input.get(4..).unwrap_or_default();
            if Signer::by_selector(selector).is_some() {
                let key = arg(pool, args, 0).expr(pool);
                invalid_key(pool, key).map(|(cond, _)| cond).to_vec()
            } else if keccak256("randomUint(uint256,uint256)").get(..4) == Some(selector.as_slice())
            {
                vec![reversed_range(pool, args)]
            } else if ["fee(uint256)", "chainId(uint256)"]
                .iter()
                .any(|signature| keccak256(signature).get(..4) == Some(selector.as_slice()))
            {
                vec![too_large(pool, args)]
            } else if keccak256("roll(uint256)").get(..4) == Some(selector.as_slice()) {
                let number = arg(pool, args, 0);
                let Some(later) = self.rolls_forward(pool, number) else {
                    return Ok(None);
                };
                vec![later]
            } else {
                return Ok(None);
            }
        };
        for cond in conditions {
            match self.decided(pool, cond) {
                Some(true) => break,
                Some(false) => {}
                None => return Ok(Some(cond)),
            }
        }
        Ok(None)
    }
}
