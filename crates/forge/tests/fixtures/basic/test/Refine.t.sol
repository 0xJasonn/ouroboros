// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Failures that depend on the real values of Keccak-256, which the final query leaves
/// uninterpreted: the first model gives the hashes values evm2 doesn't, and only pinning
/// them to the real ones leads to a counterexample evm2 confirms.
contract RefineTest is Cheats {
    mapping(uint256 => uint256[]) lists;

    function setUp() public {
        svm.enableSymbolicStorage(address(this));
    }

    /// Fails where the new element's slot, the list's data plus its old length, is the
    /// list's length slot: that length is a difference of two real hashes.
    function check_push_grows_the_list(uint256 k, uint256 v) public {
        uint256 size = lists[k].length;
        lists[k].push(v);
        assert(lists[k].length == size + 1);
    }

    /// Fails at any key whose real hash is 4 modulo 5, which neither the source's literals
    /// and their neighbours nor repair's standard values have, so the solver picks the key.
    /// Where it picks one whose real hash isn't, holding that key rules every model out,
    /// and refinement has to let the key move. One key in five fails, so it gets more
    /// rounds than the default.
    /// @custom:halmos --refinements 30
    function check_some_hash_is_4_mod_5(uint256 k) public pure {
        assert(uint256(keccak256(abi.encode(k))) % 5 != 4);
    }
}

/// The same test, given no refinement: its first model gets the hashes wrong.
/// @custom:halmos --refinements 0
contract UnrefinedRefineTest is RefineTest {}
