// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Covered {
    uint256 public hits;

    function poke(uint256 x) external {
        if (x == 42) {
            hits += 1; // covered
        }
        unchecked {
            // An odd square is 1 mod 8, so no uint8 squares to 3: explored, never reached.
            uint8 y = uint8(x) * uint8(x);
            if (y == 3) {
                hits += 100; // unreachable
            }
        }
    }

    function never() external {
        hits = 7; // never called
    }
}

/// With --coverage: poke's lines are covered but the one no input reaches, and `never`
/// isn't.
contract CoverageTest {
    Covered internal covered;

    function setUp() public {
        covered = new Covered();
    }

    function check_poke(uint256 x) public {
        covered.poke(x);
    }
}
