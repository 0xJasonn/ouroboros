// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `set`'s paths: three end in reverts (a call with value, calldata too short for its
/// argument, and `x == 0`), one exit `require` rules out, and two exits on either side of 10.
contract Funnel {
    uint256 internal stored;

    function set(uint256 x) external {
        require(x != 0, "zero");
        if (x == 0) {
            stored = 3;
            return;
        }
        if (x > 10) {
            stored = 1;
        } else {
            stored = 2;
        }
    }

    function last() external view returns (uint256) {
        return stored;
    }
}

/// The fuzzer's path funnel over `Funnel.set` (`fuzz.rs`).
contract PathFunnelTest {
    Funnel internal funnel;

    function setUp() public {
        funnel = new Funnel();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(funnel);
    }

    function invariant_never_three() public view {
        assert(funnel.last() != 3);
    }
}
