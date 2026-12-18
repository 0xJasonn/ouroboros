// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract StoreBox {
    uint256 public x;
}

/// `vm.store` at a symbolic address: the accounts it may be, or a new one.
contract StoreSymbolicTest is Cheats {
    StoreBox internal box;

    function setUp() public {
        box = new StoreBox();
    }

    /// PASS: what was stored loads back, whichever account it is.
    function check_a_store_loads_back(address a) public {
        vm.store(a, bytes32(0), bytes32(uint256(7)));
        assert(vm.load(a, bytes32(0)) == bytes32(uint256(7)));
    }

    /// FAIL with `a` the box: the store reaches its slot.
    function check_a_store_may_reach_the_box(address a) public {
        vm.store(a, bytes32(0), bytes32(uint256(7)));
        assert(box.x() != 7);
    }
}
