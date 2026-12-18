// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Tests that can't pass for reasons other than a failing input.
contract VerdictsTest is Cheats {
    /// Reverts on every path, so no input passes either.
    function check_revert_all(uint256 n) public pure {
        require(n != n, "never");
    }

    /// The runner doesn't make function pointers symbolic.
    function check_unsupported(function(uint256) external f) public pure {
        assert(f.selector != 0);
    }

    /// Fails on both sides; on one, the engine picks gas left that the replay doesn't have, so
    /// the other confirms the failure whichever the engine reports first.
    function check_one_side_replays(bool b) public view {
        if (b) {
            require(gasleft() == 12345);
        }
        assert(false);
    }

    /// Fails only for negative values, which the counterexample shows with a sign.
    function check_signed(int8 x) public pure {
        assert(x > -100);
    }
}

/// Every test of a contract whose setUp reverts is an error.
contract BrokenSetUpTest {
    function setUp() public pure {
        revert("broken");
    }

    function check_never_runs() public pure {}
}
