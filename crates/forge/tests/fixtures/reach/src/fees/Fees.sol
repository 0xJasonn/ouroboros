// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

library Fees {
    /// Reached: `Reach.deposit` calls it.
    function fee(uint256 x) internal pure returns (uint256) {
        return x * 7919 / 10_000;
    }

    /// Never called.
    function rebate(uint256 x) internal pure returns (uint256) {
        return x + 6143;
    }
}
