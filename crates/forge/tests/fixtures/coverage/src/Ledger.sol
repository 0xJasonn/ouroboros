// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// An external function runs as the library's own deployed code, whose first instruction
/// holds the library's address, written in when it is deployed.
library Book {
    function credit(mapping(uint256 => uint256) storage entries, uint256 amount) external {
        entries[0] += amount; // credited
    }
}

/// Called only by the test's setUp: no fuzzed call enters it.
contract Registry {
    uint256 public entries;

    function register() external {
        entries += 1; // registered
    }
}

/// The code under test for the fuzzer's coverage report (`test/FuzzCoverage.t.sol`).
contract Ledger {
    uint256 public total;
    mapping(uint256 => uint256) internal entries;

    function deposit(uint256 amount) external {
        total += fee(amount); // deposited
        Book.credit(entries, amount);
    }

    /// Deposits add at most 999 each, so no call gets past the check.
    function drain() external {
        require(total > 1 << 200, "locked"); // reverts
        total = 0;
    }

    function balance() external view returns (uint256) {
        return total; // read only
    }

    function fee(uint256 amount) internal pure returns (uint256) {
        return amount % 1000; // fee
    }
}
