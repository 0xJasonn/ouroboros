// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

contract OncePerTransaction {
    uint256 public count;

    function hit() external {
        uint256 seen;
        assembly {
            seen := tload(0)
            tstore(0, 1)
        }
        if (seen == 0) count++;
    }
}

/// Fails after two calls, each a transaction. Without forge's `isolate` a test's calls are
/// one, so no repro of it fails.
contract ReproTransientTest {
    OncePerTransaction once;

    function setUp() public {
        once = new OncePerTransaction();
    }

    function targetContracts() external view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(once);
    }

    function invariant_once() external view {
        assert(once.count() < 2);
    }
}
