// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `set` has two paths, and both leave `s` at 1: the same state.
contract Twins {
    uint256 public s;

    function set(uint256 x) external {
        if (x < 10) s = 2;
        s = 1;
    }
}

/// With sibling merging too, the second path is settled by the first, held to be
/// merged, so only one reach is decided.
contract SettledSiblingsTest {
    Twins internal twins;

    function setUp() public {
        twins = new Twins();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(twins);
    }

    function invariant_at_most_one() public view {
        assert(twins.s() < 2);
    }
}
