// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// A symbolic callee may be the test contract, as in forge (Kontrol's probe
/// for KEVM issue 2862). Checked against forge 1.8 with `test_` copies of these functions.
contract SelfCalleeTest is Cheats {
    /// FAIL for a = the test contract and x > 0: the value comes back to it.
    function check_value_sent_leaves(address a, uint256 x) public {
        vm.deal(address(this), 100 ether);
        vm.assume(x <= 100 ether);
        vm.assume(a != address(vm));
        (bool ok,) = a.call{value: x}("");
        if (ok) assert(address(this).balance == 100 ether - x);
    }

    /// PASS: the test contract is ruled out.
    function check_value_sent_to_another_leaves(address a, uint256 x) public {
        vm.deal(address(this), 100 ether);
        vm.assume(x <= 100 ether);
        vm.assume(a != address(vm));
        vm.assume(a != address(this));
        (bool ok,) = a.call{value: x}("");
        if (ok) assert(address(this).balance == 100 ether - x);
    }

    receive() external payable {}
}
