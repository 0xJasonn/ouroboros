// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Stores its argument as it is deployed.
contract NewEachBox {
    uint256 public value;

    constructor(uint256 v) {
        value = v;
    }
}

/// Deploys a box on every call, at a new address each time.
contract NewEachFactory {
    function make() external {
        new NewEachBox(7);
    }
}

/// invariant_holds holds. Each make() runs the same code and writes the same slot of a box
/// at a new address: one call adds coverage, the rest add none, so the fuzzer keeps setUp's
/// state and the first make()'s.
contract NewEachCallTest {
    NewEachFactory internal factory;

    function setUp() public {
        factory = new NewEachFactory();
    }

    function invariant_holds() public view {
        assert(address(factory) != address(0));
    }
}
