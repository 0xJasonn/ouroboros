// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// After an allocation of symbolic size the free memory pointer is symbolic, so a cheat's
/// arguments are written and read at symbolic offsets. Checked against forge 1.8 with
/// `test_` copies of these functions for each `n`.
contract SymbolicAllocTest is Cheats {
    /// PASS
    function check_a_cheat_after_a_symbolic_allocation(uint256 n) public pure {
        vm.assume(n <= 3);
        uint256[] memory a = new uint256[](n);
        vm.assertEq(uint256(1), uint256(1));
        assert(a.length == n);
    }

    /// FAIL for n = 2, which the replay reproduces.
    function check_a_symbolic_allocation_misses_two(uint256 n) public pure {
        vm.assume(n <= 3);
        uint256[] memory a = new uint256[](n);
        vm.assertEq(a.length, n);
        assert(a.length != 2);
    }
}
