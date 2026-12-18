// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// States a target call leaves that no input reaches. Equal hashes mean equal inputs, which
// the branch checker doesn't use, so it explores both sides of `open`'s test and the call
// passes on a path no input takes.

contract HashLock {
    bool public opened;

    function open(uint256 x) external {
        if (keccak256(abi.encode(x)) == keccak256(abi.encode(uint256(7))) && x != 7) {
            opened = true;
        }
    }
}

contract HashKey {
    bool public opened;

    function open(uint256 x) external {
        if (keccak256(abi.encode(x)) == keccak256(abi.encode(uint256(7)))) {
            opened = true;
        }
    }
}

/// invariant_closed PASSes: no input opens the lock, so the search keeps no state at depth 1.
/// @custom:halmos --invariant-depth 1
contract UnreachableStateTest {
    HashLock internal lock;

    function setUp() public {
        lock = new HashLock();
    }

    function invariant_closed() public view {
        assert(!lock.opened());
    }
}

/// invariant_closed FAILs after open(7).
/// @custom:halmos --invariant-depth 1
contract ReachableStateTest {
    HashKey internal key;

    function setUp() public {
        key = new HashKey();
    }

    function invariant_closed() public view {
        assert(!key.opened());
    }
}
