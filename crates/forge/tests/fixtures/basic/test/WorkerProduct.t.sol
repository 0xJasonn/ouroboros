// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A guard on a product of two arguments, modulo 2^64. The fuzzer's origins see a word
// derived from both arguments, which no single argument equals, and its dictionary's
// constant needs the other factor to be 1, or its negation 2^64 - 1, which the guard's
// bounds exclude, as they exclude 2^63 - 1, its own inverse, whose partner the dictionary's
// words make; random arguments hit it once in 2^64. The symbolic worker's search solves it
// for one factor.

contract Product {
    bool public hit;

    function poke(uint64 a, uint64 b) external {
        unchecked {
            if (a > 2 && b > 2 && a < 2 ** 63 - 1 && b < 2 ** 63 - 1 && a * b == 0x1234567890abcdef) {
                hit = true;
            }
        }
    }
}

/// FAILs at depth 1: poke(a, b) with a, b in (2, 2^63 - 1) and a * b = 0x1234567890abcdef mod 2^64.
/// @custom:halmos --invariant-depth 1
contract WorkerProductTest {
    Product internal product;

    function setUp() public {
        product = new Product();
    }

    function invariant_never_hit() public view {
        assert(!product.hit());
    }
}
