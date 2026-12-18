// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Echidna's constraint discovery RFC (crytic/echidna #1409, reworked as #1649, head 1e659d6),
// ported: its fixture `tests/solidity/symbolic/constraint-discovery.sol`, the three bound
// cases of `src/test/Tests/ConstraintDiscovery.hs` (both PRs have the same fixture and tests),
// and the guards of our own end-to-end run of #1649, whose wrapped and
// negative values #1649 lost. `tests/fuzz.rs` checks our domains against the bounds the RFC's
// tests expect, and each domain's ends on the concrete interpreter.

contract ConstraintLimitStore {
    uint256 public limit = 0x888;

    function lower() external {
        limit = 0x123;
    }
}

/// #1649's `ConstraintDiscoveryTest`, its Echidna property left out.
contract ConstraintDiscovery {
    ConstraintLimitStore internal limits;

    constructor() {
        limits = new ConstraintLimitStore();
    }

    function lowerLimit() external {
        limits.lower();
    }

    function constrained(uint256 x1, uint256, uint256 x3, uint256 x4) external {
        require(x3 >= 0x99);
        require(x4 <= limits.limit());
        require(x1 + 1 >= 0x20);
    }
}

/// The bound cases of #1649's `ConstraintDiscovery.hs`, and the guards of our end-to-end run
/// of #1649, each with its true passing set.
contract Ranges {
    uint256 public hits;

    /// "intersects constraints within a successful path": arg1 in [10, 19], arg2 at most 99.
    function intersected(uint256 a, uint256 b) external {
        require(a >= 10 && a < 20);
        require(b + 1 <= 100);
        hits++;
    }

    /// "widens ordinary branches across successful paths": [10, 19] on one path and
    /// [20, 2^256 - 1] on the other, which #1649 joins into one bound, [10, 2^256 - 1].
    function widened(uint256 a) external {
        if (a >= 20) {
            hits++;
            return;
        }
        require(a >= 10);
        hits++;
    }

    /// "drops constraints absent from another successful path": a at most 20 on one path
    /// and b at most 30 on the other, where #1649 keeps no bound at all.
    function dropped(bool first, uint256 a, uint256 b) external {
        if (first) {
            require(a <= 20);
        } else {
            require(b <= 30);
        }
        hits++;
    }

    /// [0, 52] and, by wrapping, [2^256 - 100, 2^256 - 1]; #1649 logged [0, 52].
    function wraps(uint256 x) external {
        unchecked {
            require(x + 100 < 0x99);
        }
        hits++;
    }

    /// [-100, 100]; #1649 logged no bound.
    function signedRange(int256 x) external {
        require(x >= -100 && x <= 100);
        hits++;
    }

    /// [-100, -10]; #1649 logged no bound.
    function negative(int256 x) external {
        require(x >= -100 && x <= -10);
        hits++;
    }

    /// [1, 9].
    function nonzero(uint256 x) external {
        require(x != 0 && x < 10);
        hits++;
    }

    /// Exactly 1005.
    function offset(uint256 x) external {
        require(x - 1000 == 5);
        hits++;
    }
}

/// No verdict of its own: the targets of the RFC's domain checks.
contract EchidnaRfcTest {
    ConstraintDiscovery internal discovery;
    Ranges internal ranges;

    function setUp() public {
        discovery = new ConstraintDiscovery();
        ranges = new Ranges();
    }

    function invariant_true() public pure {}
}
