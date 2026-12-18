// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Ledger, Registry} from "../src/Ledger.sol";

/// With `ouroboros fuzz --coverage`: `Registry.register`, which only setUp calls, is covered,
/// as are `deposit`, the `fee` it calls and the `Book` library it
/// calls are covered, `drain`'s
/// check only by calls that revert, and `balance`, an external view, is outside standardized
/// scope, as this file is. invariant_total_is_finite never fails.
contract FuzzCoverageTest {
    Ledger internal ledger;

    function setUp() public {
        ledger = new Ledger();
        new Registry().register();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(ledger);
    }

    function invariant_total_is_finite() public view {
        assert(ledger.total() < type(uint256).max);
    }
}
