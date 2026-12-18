// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A property that needs an address argument equal to a contract a handler deployed during
// the campaign: no slot, literal, return value or event holds the address, and the check
// compares code hashes, not the address, so a fuzzer finds it only by adding the contracts
// its calls create to the addresses it draws.

contract Spawned {
    function ping() external pure returns (bool) {
        return true;
    }
}

contract Spawner {
    bytes32 internal immutable spawnedHash = keccak256(type(Spawned).runtimeCode);
    bool public found;

    function spawn() external {
        new Spawned();
    }

    function poke(address who) external {
        if (who.code.length > 0 && who.codehash == spawnedHash) found = true;
    }
}

/// FAILs at depth 2: spawn, then poke the contract it deployed.
/// @custom:halmos --invariant-depth 2
contract DeployedAddressTest {
    Spawner internal spawner;

    function setUp() public {
        spawner = new Spawner();
    }

    function invariant_not_found() public view {
        assert(!spawner.found());
    }
}
