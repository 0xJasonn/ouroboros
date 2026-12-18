// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A key that only exists as a hash: settle() marks the hash of the current round, and
// check(id) asserts the id it is given isn't marked. A fuzzer finds the failure only if
// the hash is in its dictionary; here the solver has to give `id` the hash's value.

contract Ledger {
    uint256 public round = 3;
    uint256 public checks;
    mapping(bytes32 => bool) internal settled;

    function settle() external {
        settled[keccak256(abi.encode(round))] = true;
        round += 1;
    }

    // Not `view`, so that the invariant run targets it, as forge does.
    function check(bytes32 id) external {
        assert(!settled[id]);
        checks += 1;
    }
}

/// FAILs in check, called with keccak256(abi.encode(3)) after settle().
/// @custom:halmos --invariant-depth 2
contract HashedKeyTest {
    Ledger internal ledger;

    function setUp() public {
        ledger = new Ledger();
    }

    function invariant_true() public pure {}
}
