// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

import {Fees} from "fees/Fees.sol";

uint256 constant CAP = 0xC0FFEE;
uint256 constant MASK = (1 << 40) - 1;
bytes32 constant SLOT = keccak256("reach.slot");
uint256 constant UNUSED = 6151;

abstract contract Base {
    /// Never reached from `Reach`: it overrides it, and calls of it dispatch there.
    function limit() internal pure virtual returns (uint256) {
        return 1009;
    }

    /// Never reached from `Reach`, though public: it overrides it.
    function rate() public pure virtual returns (uint256) {
        return 1013;
    }

    /// Reached through `super`.
    function floor() internal pure virtual returns (uint256) {
        return 3001;
    }

    modifier capped(uint256 x, uint256 cap) {
        require(x < cap + limit() + 13, "cap");
        _;
    }
}

contract Reach is Base {
    uint256 public total = 7;

    function limit() internal pure override returns (uint256) {
        return 2003;
    }

    function rate() public pure override returns (uint256) {
        return 2011;
    }

    function floor() internal pure override returns (uint256) {
        return super.floor() + 11;
    }

    function deposit(uint256 x, int256 y) external capped(x, 5003) returns (bytes4) {
        total += Fees.fee(x) + floor();
        bytes32 slot = SLOT;
        require(x != CAP && x & MASK != 0 && slot != 0 && x <= type(uint64).max && y != -5, "magic");
        return this.deposit.selector;
    }

    /// Never called.
    function unused() internal pure returns (uint256) {
        return 8191 + UNUSED;
    }
}

/// Never deployed by the fuzzer: what only it mentions stays out of `Reach`'s constants.
contract ReachTest {
    function test_it() external pure returns (uint256) {
        return 4093;
    }
}
