// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Lives only on the fork a test builds, at `0x…Dec0D`, with `limit` set there: `poke` loads the
/// account without reading `limit`, so a request after it finds `limit` unfetched.
contract ForkLimit {
    uint256 internal pokes;
    uint256 internal limit;
    uint256 internal taken;

    function poke() external {
        pokes += 1;
    }

    function take(uint256 x) external {
        require(x <= limit);
        taken = x;
    }
}

/// Fuzzes the fork's `ForkLimit`.
contract ForkLimitTest {
    function targetContracts() public pure returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = 0x00000000000000000000000000000000000dec0d;
    }
}
