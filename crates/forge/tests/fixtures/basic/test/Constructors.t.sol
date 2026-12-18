// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Keeps its constructor argument.
contract Stored {
    uint256 public x;

    constructor(uint256 value) {
        x = value;
    }
}

/// Sets a flag only for large arguments.
contract Branchy {
    bool public large;

    constructor(uint256 value) {
        if (value > 10) {
            large = true;
        }
    }
}

/// Warps to its argument.
contract Warper is Cheats {
    constructor(uint256 time) {
        vm.warp(time);
    }
}

/// Starts a prank of its argument, which only its own calls see.
contract Pranker is Cheats {
    constructor(address sender) {
        vm.startPrank(sender);
    }
}

/// Records who calls it.
contract Seen {
    address public caller;

    function record() external {
        caller = msg.sender;
    }
}

/// Keeps its argument in its code, as an immutable.
contract Immutable {
    uint256 public immutable x;

    constructor(uint256 value) {
        x = value;
    }
}

contract ConstructorsTest is Cheats {
    // FAIL: x = 7
    function check_an_argument_is_stored(uint256 x) public {
        assert(new Stored(x).x() != 7);
    }

    // PASS
    function check_a_constructor_branches_on_its_argument(uint256 x) public {
        assert(new Branchy(x).large() == (x > 10));
    }

    // PASS
    function check_a_warp_in_a_constructor(uint256 time) public {
        new Warper(time);
        assert(block.timestamp == time);
    }

    // PASS: the prank belongs to the constructor's frame, which has returned
    function check_a_prank_in_a_constructor(address sender) public {
        Seen seen = new Seen();
        new Pranker(sender);
        seen.record();
        assert(seen.caller() == address(this));
    }

    // FAIL: x = 8
    function check_deploy_code_with_an_argument(uint256 x) public {
        address made = vm.deployCode("test/Constructors.t.sol:Stored", abi.encode(x));
        assert(Stored(made).x() != 8);
    }

    // PASS
    function check_deploy_code_warps(uint256 time) public {
        vm.deployCode("test/Constructors.t.sol:Warper", abi.encode(time));
        assert(block.timestamp == time);
    }

    // FAIL: x = 9, the immutable read back from the deployed code
    function check_an_immutable_from_an_argument(uint256 x) public {
        Immutable made = new Immutable(x);
        assert(made.x() != 9);
    }

    // PASS: an immutable's bytes are in the code, so different values hash differently
    function check_an_immutable_is_in_the_code_hash(uint256 x, uint256 y) public {
        vm.assume(x != y);
        Immutable a = new Immutable(x);
        Immutable b = new Immutable(y);
        assert(address(a).codehash != address(b).codehash);
        assert(address(a).code.length == address(b).code.length);
    }

    // PASS: the copied code holds the immutable's bytes, so it hashes to the code hash
    function check_an_immutable_is_in_the_copied_code(uint256 x) public {
        Immutable made = new Immutable(x);
        assert(keccak256(address(made).code) == address(made).codehash);
    }

    // PASS: the address is symbolic, from the initcode
    function check_create2_with_an_argument(uint256 x) public {
        new Stored{salt: bytes32(0)}(x);
    }

    // PASS: the address is symbolic, from the salt
    function check_create2_with_a_symbolic_salt(bytes32 salt) public {
        new Stored{salt: salt}(1);
    }
}
