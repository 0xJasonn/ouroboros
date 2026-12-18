// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// The product guard as a `require`: every call the fuzzer draws reverts, so it keeps no state
// but setUp's, and the symbolic worker's only start is setUp's state.
contract Required {
    bool public hit;

    function poke(uint64 a, uint64 b) external {
        unchecked {
            require(a > 2 && b > 2 && a < 2 ** 63 - 1 && b < 2 ** 63 - 1 && a * b == 0x1234567890abcdef);
        }
        hit = true;
    }
}

/// FAILs at depth 1: poke(a, b) with a, b in (2, 2^63 - 1) and a * b = 0x1234567890abcdef mod 2^64.
/// @custom:halmos --invariant-depth 1
contract WorkerRequiredTest {
    Required internal required;

    function setUp() public {
        required = new Required();
    }

    function invariant_never_hit() public view {
        assert(!required.hit());
    }
}
