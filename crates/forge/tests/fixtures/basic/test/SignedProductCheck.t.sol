// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// Overflow checks of a signed product in the shapes solmate's `wadMul` and Solar's checked
/// `int256` multiplication compile to: one divides the product by `x`, the other by `y`, so a
/// solver must see both as one condition on the product.
contract SignedProductCheckTest {
    /// solmate before its fix: `x == 0 || sdiv(x * y, x) == y`, which lets `-1 * MIN` through.
    function solmate(int256 x, int256 y) internal pure returns (bool ok) {
        assembly {
            ok := or(iszero(x), eq(sdiv(mul(x, y), x), y))
        }
    }

    /// solmate after its fix: `-1 * MIN` rejected too.
    function guarded(int256 x, int256 y) internal pure returns (bool ok) {
        assembly {
            ok := and(or(iszero(x), eq(sdiv(mul(x, y), x), y)), or(lt(x, not(0)), sgt(y, shl(255, 1))))
        }
    }

    /// Solar: divides by `y`, and rejects `MIN` times any negative factor.
    function solar(int256 x, int256 y) internal pure returns (bool ok) {
        assembly {
            ok := and(or(iszero(y), eq(sdiv(mul(x, y), y), x)), iszero(and(eq(x, shl(255, 1)), slt(y, 0))))
        }
    }

    function check_solar_matches_the_guarded_check(int256 x, int256 y) public pure {
        assert(solar(x, y) == guarded(x, y));
    }

    /// Fails at `x = -1, y = MIN`.
    function check_solar_matches_the_unguarded_check_fails(int256 x, int256 y) public pure {
        assert(solar(x, y) == solmate(x, y));
    }
}
