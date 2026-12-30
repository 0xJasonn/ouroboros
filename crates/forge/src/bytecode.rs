//! Recovering a callable ABI from a contract's deployed bytecode with evmole, for a
//! `--target` run against an unverified contract, where Etherscan has no source, or for a
//! contract a test names as a target whose code no artifact matches.
//!
//! evmole knows each function's 4-byte selector and argument types from the dispatcher, but
//! not its name. A recovered function is named `fn@<selector>`, whose canonical signature
//! does not hash to that selector, so the real selector is read back from the name by
//! [`crate::abi::real_selector`] wherever the engine builds calldata. `@` can't occur in a
//! Solidity identifier, so a verified function's name is never mistaken for a recovered one.

use alloy_dyn_abi::DynSolType;
use alloy_json_abi::{Function, JsonAbi, StateMutability};
use alloy_primitives::{Address, U256};

/// The prefix of a recovered function's name, before its selector's hex. See the module docs.
pub const RECOVERED: &str = "fn@";

/// The functions evmole recovers from `code` as a [`JsonAbi`]. Each is named `fn@<selector>`
/// (see the module docs) with the argument types evmole recovered, or none when it couldn't.
/// View and pure functions are kept with their mutability, so the search excludes them as
/// targets just as it does a verified ABI's getters. Empty when evmole finds no functions.
pub fn recover(code: &[u8]) -> JsonAbi {
    let args = evmole::ContractInfoArgs::new(code)
        .with_selectors()
        .with_arguments()
        .with_state_mutability();
    let mut abi = JsonAbi::new();
    for recovered in evmole::contract_info(args).functions.into_iter().flatten() {
        let function = function(&recovered);
        abi.functions
            .entry(function.name.clone())
            .or_default()
            .push(function);
    }
    abi
}

/// Each function's selector and the byte offset where its dispatcher jumps to it, as evmole
/// finds them in `code`: the entry a call of that selector runs.
pub fn entries(code: &[u8]) -> Vec<([u8; 4], usize)> {
    let args = evmole::ContractInfoArgs::new(code).with_selectors();
    evmole::contract_info(args)
        .functions
        .into_iter()
        .flatten()
        .map(|function| (function.selector, function.bytecode_offset))
        .collect()
}

/// A recovered evmole function as an [`alloy_json_abi::Function`]: its arguments parsed into
/// typed parameters, named `fn@<selector>`, with evmole's state mutability.
fn function(recovered: &evmole::Function) -> Function {
    let types: Vec<String> = recovered
        .arguments
        .iter()
        .flatten()
        .map(DynSolType::sol_type_name)
        .map(|name| name.into_owned())
        .collect();
    // Parse under a placeholder name so the parser fills tuple components, then rename to the
    // selector: `@` is not a legal identifier, so `Function::parse` would reject it directly.
    let name = format!(
        "{RECOVERED}{}",
        alloy_primitives::hex::encode(recovered.selector)
    );
    let mut function = Function::parse(&format!("f({})", types.join(","))).unwrap_or_else(|_| {
        // A type evmole recovered that the parser rejects: fall back to a selector-only call.
        Function {
            name: String::from("f"),
            inputs: Vec::new(),
            outputs: Vec::new(),
            state_mutability: StateMutability::NonPayable,
        }
    });
    function.name = name;
    function.state_mutability = mutability(recovered.state_mutability);
    function
}

/// evmole's state mutability as alloy's, defaulting to non-payable when evmole has none.
fn mutability(recovered: Option<evmole::StateMutability>) -> StateMutability {
    match recovered {
        Some(evmole::StateMutability::Pure) => StateMutability::Pure,
        Some(evmole::StateMutability::View) => StateMutability::View,
        Some(evmole::StateMutability::Payable) => StateMutability::Payable,
        Some(evmole::StateMutability::NonPayable) | None => StateMutability::NonPayable,
    }
}

/// Where a proxy finds the implementation its calls run, as far as storage alone settles it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Implementation {
    /// A fixed address in the code: a minimal clone's, or an EIP-7702 delegation's.
    At(Address),
    /// `size` bytes of the proxy's storage slot `slot`, `offset` bytes from the word's low
    /// end: EIP-1967's slot and the like.
    InSlot { slot: U256, offset: u8, size: u8 },
}

/// The implementations evmole infers the proxy whose runtime code is `code` delegates to, in
/// its order. A beacon or registry (the address another contract returns) and selector routing
/// (a diamond's facets) need a call run to resolve, so they are left out; code that is no
/// proxy gives none.
pub fn implementations(code: &[u8]) -> Vec<Implementation> {
    let args = evmole::ContractInfoArgs::new(code).with_proxy();
    evmole::contract_info(args)
        .proxy
        .into_iter()
        .flatten()
        .filter_map(|source| match source {
            evmole::ProxySource::Address(at) | evmole::ProxySource::Eip7702(at) => {
                Some(Implementation::At(Address::from(at)))
            }
            evmole::ProxySource::Storage(at) => Some(Implementation::InSlot {
                slot: U256::from_be_bytes(at.slot),
                offset: at.offset,
                size: at.size,
            }),
            evmole::ProxySource::Call { .. } | evmole::ProxySource::PerSelector => None,
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::abi::real_selector;

    #[test]
    fn empty_code_recovers_nothing() {
        assert_eq!(recover(&[]).functions().count(), 0);
    }

    #[test]
    fn a_recovered_name_round_trips_to_its_selector() {
        // A recovered function is named by its selector; `real_selector` reads it back even
        // though the synthetic signature does not hash to it. The full `recover` path over
        // real bytecode is covered by the `--target` fork tests.
        let selector = [0xa9, 0x05, 0x9c, 0xbb];
        let name = format!("{RECOVERED}{}", alloy_primitives::hex::encode(selector));
        let mut function = Function::parse("f(address,uint256)").unwrap();
        function.name = name;
        assert_eq!(function.signature(), "fn@a9059cbb(address,uint256)");
        assert_ne!(function.selector().0, selector);
        assert_eq!(real_selector(&function), selector);
    }
}
