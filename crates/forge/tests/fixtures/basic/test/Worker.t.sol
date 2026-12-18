// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A guard on the square of an argument, modulo 2^64: the branch checker and the search, which
// move one variable through inverses of linear steps, find no root; the engine's whole search
// asks Bitwuzla, which does.

contract Square {
    bool public hit;

    function poke(uint64 a) external {
        unchecked {
            if (a * a == 0xa6475f09a2f2a521) hit = true;
        }
    }
}

/// FAILs at depth 1: poke(a) with a * a = 0xa6475f09a2f2a521 mod 2^64.
/// @custom:halmos --invariant-depth 1
contract WorkerSquareTest {
    Square internal square;

    function setUp() public {
        square = new Square();
    }

    function invariant_never_hit() public view {
        assert(!square.hit());
    }
}
