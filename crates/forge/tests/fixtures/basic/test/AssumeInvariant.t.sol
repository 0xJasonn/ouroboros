// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Store {
    uint256 public stored;

    function set(uint256 x) external {
        stored = x;
    }
}

/// set(7) reaches a state where stored == 7, which `assumed` and `required` don't check: the
/// first assumes it away, the second reverts on it, and each line says so.
/// @custom:halmos --invariant-depth 1
contract InvAssumeTest is Cheats {
    Store internal target;

    function setUp() public {
        target = new Store();
    }

    /// FAIL at set(7).
    function invariant_plain() public view {
        assert(target.stored() != 7);
    }

    /// BOUNDED, assumed away on 1 of 2 states.
    function invariant_assumed() public view {
        vm.assume(target.stored() != 7);
        assert(target.stored() != 7);
    }

    /// BOUNDED, reverted on 1 of 2 states.
    function invariant_required() public view {
        require(target.stored() != 7);
        assert(target.stored() != 7);
    }

    /// VACUOUS: every state is assumed away.
    function invariant_nothing() public view {
        vm.assume(target.stored() == 1 && target.stored() == 2);
    }
}
