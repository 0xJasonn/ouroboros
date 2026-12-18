// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// A target function whose own assertion compares a running total with a word five calls
/// can't reach: a chain adds at most 5 × 255. The total's value bucket stays "between" all the
/// way, so only states kept for coming closer to the assertion's word carry it there.
contract CloserTester {
    /// The fuzzers fund the tester as they deploy it (`balanceContract`).
    constructor() payable {}

    uint256 public total;

    /// FAILS once the amounts added sum to 3000.
    function add(uint8 amount) public {
        total += amount;
        assert(total != 3000);
    }
}
