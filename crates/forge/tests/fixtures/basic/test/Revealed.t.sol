// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Properties that need an address argument equal to one worked out at run time: no slot or
// literal holds it, and the check compares hashes, so no comparison gives it either. A
// fuzzer finds it only by keeping the addresses calls return or events carry.

contract ReturnedKey {
    bool public found;
    uint256 public told;

    // Not a view: forge targets no view or pure function.
    function reveal() external returns (address) {
        told += 1;
        return secret();
    }

    function guess(address who) external {
        if (keccak256(abi.encode(who)) == keccak256(abi.encode(secret()))) found = true;
    }

    function secret() internal view returns (address) {
        return address(uint160(uint256(keccak256(abi.encode(address(this), "returned")))));
    }
}

contract EmittedKey {
    event Revealed(address indexed who);

    bool public found;

    function ping() external {
        emit Revealed(secret());
    }

    function guess(address who) external {
        if (keccak256(abi.encode(who)) == keccak256(abi.encode(secret()))) found = true;
    }

    function secret() internal view returns (address) {
        return address(uint160(uint256(keccak256(abi.encode(address(this), "emitted")))));
    }
}

/// FAILs at depth 1: guess the address reveal() returns, once a call has returned it.
/// @custom:halmos --invariant-depth 1
contract ReturnedAddressTest {
    ReturnedKey internal key;

    function setUp() public {
        key = new ReturnedKey();
    }

    function invariant_not_found() public view {
        assert(!key.found());
    }
}

/// FAILs at depth 1: guess the address ping() emits as an indexed topic, once a call has emitted it.
/// @custom:halmos --invariant-depth 1
contract EmittedAddressTest {
    EmittedKey internal key;

    function setUp() public {
        key = new EmittedKey();
    }

    function invariant_not_found() public view {
        assert(!key.found());
    }
}
