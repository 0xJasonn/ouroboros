// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The library that `rounding…` tests measure: fixed-point arithmetic with 18 decimals,
/// rounding down and up the ways DeFi code writes it.
library Fixed {
    uint256 internal constant ONE = 1e18;

    function mulDown(uint256 a, uint256 b) internal pure returns (uint256) {
        return a * b / ONE;
    }

    /// `(x + d - 1) / d`.
    function mulUp(uint256 a, uint256 b) internal pure returns (uint256) {
        return (a * b + ONE - 1) / ONE;
    }

    /// Balancer's `divUp`: `(x - 1) / d + 1`, or 0 for x = 0.
    function divUp(uint256 a, uint256 b) internal pure returns (uint256) {
        uint256 scaled = a * ONE;
        return scaled == 0 ? 0 : (scaled - 1) / b + 1;
    }

    /// Solady's `mulDivUp`: the quotient plus whether a remainder was left.
    function mulDivUp(uint256 x, uint256 y, uint256 d) internal pure returns (uint256 z) {
        assembly {
            z := mul(x, y)
            z := add(iszero(iszero(mod(z, d))), div(z, d))
        }
    }

    /// Kyber's `mulDivCeiling`: the floor, plus 1 through a branch if a remainder is left.
    function fullMulDivUp(uint256 a, uint256 b, uint256 d) internal pure returns (uint256 result) {
        result = fullMulDiv(a, b, d);
        if (mulmod(a, b, d) > 0) {
            result++;
        }
    }

    /// `floor(a * b / d)` over the full 512-bit product, by Remco Bloemen's method: the
    /// quotient comes from a modular inverse, the remainder from `mulmod(a, b, d)`.
    function fullMulDiv(uint256 a, uint256 b, uint256 d) internal pure returns (uint256 result) {
        unchecked {
            uint256 prod0;
            uint256 prod1;
            assembly {
                let mm := mulmod(a, b, not(0))
                prod0 := mul(a, b)
                prod1 := sub(sub(mm, prod0), lt(mm, prod0))
            }
            if (prod1 == 0) {
                require(d > 0);
                return prod0 / d;
            }
            require(d > prod1);
            uint256 remainder;
            assembly {
                remainder := mulmod(a, b, d)
                prod1 := sub(prod1, gt(remainder, prod0))
                prod0 := sub(prod0, remainder)
            }
            uint256 twos = d & (~d + 1);
            assembly {
                d := div(d, twos)
                prod0 := div(prod0, twos)
                twos := add(div(sub(0, twos), twos), 1)
            }
            prod0 |= prod1 * twos;
            uint256 inv = (3 * d) ^ 2;
            inv *= 2 - d * inv;
            inv *= 2 - d * inv;
            inv *= 2 - d * inv;
            inv *= 2 - d * inv;
            inv *= 2 - d * inv;
            inv *= 2 - d * inv;
            result = prod0 * inv;
        }
    }
}

/// `rounding…` tests: each returns what the code computed, which the run compares with the
/// exact value of the same arithmetic.
contract RoundingTest {
    /// Below by less than 1: a floor.
    function rounding_mul_down(uint128 a, uint128 b) public pure returns (uint256) {
        return Fixed.mulDown(a, b);
    }

    /// Above by less than 1, never below: `(x + d - 1) / d` rounds up.
    function rounding_mul_up(uint128 a, uint128 b) public pure returns (uint256) {
        return Fixed.mulUp(a, b);
    }

    /// Above by less than 1, never below.
    function rounding_div_up(uint96 a, uint96 b) public pure returns (uint256) {
        require(b > 0);
        return Fixed.divUp(a, b);
    }

    /// Above by less than 1, never below.
    function rounding_mul_div_up(uint96 x, uint96 y, uint96 d) public pure returns (uint256) {
        require(d > 0);
        return Fixed.mulDivUp(x, y, d);
    }

    /// Below by up to nearly 1e18: dividing first floors, and the multiply scales the loss.
    function rounding_divide_first(uint128 a, uint128 b) public pure returns (uint256) {
        require(b > 0);
        return a / b * 1e18;
    }

    /// Below by less than 1: a 512-bit `mulDiv` floors.
    function rounding_full_mul_div(uint256 a, uint256 b, uint256 d) public pure returns (uint256) {
        return Fixed.fullMulDiv(a, b, d);
    }

    /// Below by up to about 2^99: `a / 3` floors by up to 2/3, and the `mulDiv` scales that
    /// by 2^200 / (2^100 + 7) over a product too wide for 256 bits.
    function rounding_full_mul_div_of_floor(uint128 a) public pure returns (uint256) {
        return Fixed.fullMulDiv(a / 3, 2 ** 200, 2 ** 100 + 7);
    }

    /// Above by less than 1, never below, past 256 bits too.
    /// A denominator of `2^256 - 1` is left out: it is the modulus every `mulDiv` takes its
    /// product's high word with, which the shadow can't tell from a quotient's.
    function rounding_full_mul_div_up(uint256 a, uint256 b, uint256 d) public pure returns (uint256) {
        require(d < type(uint256).max);
        return Fixed.fullMulDivUp(a, b, d);
    }

    /// Below by 0.1: every input a literal, the result masked to 160 bits.
    function rounding_pinned(uint8) public pure returns (uint256) {
        return uint160(Fixed.mulDown(7, 3e17));
    }

    /// Above by less than 1, never below: Solady's `mulDivUp` with the flag added last.
    function rounding_flag_last(uint96 x, uint96 y, uint96 d) public pure returns (uint256 z) {
        require(d > 0);
        assembly {
            z := mul(x, y)
            z := add(div(z, d), iszero(iszero(mod(z, d))))
        }
    }

    /// Above by less than 1, never below: `d - 1` added in two constants.
    function rounding_added_twice(uint128 x) public pure returns (uint256 z) {
        assembly {
            z := div(add(add(x, 500000000000000000), 499999999999999999), 1000000000000000000)
        }
    }

    /// Exact: a `mulDiv`'s quotient is 32, and long after it, the argument is returned; when
    /// it is 32 too, it is still exact.
    function rounding_late_equal(uint8 n) public pure returns (uint256 out) {
        Fixed.fullMulDiv(2 ** 200, 2 ** 60 + 1, 2 ** 255 + 1);
        uint256 acc;
        for (uint256 i; i < 40; i++) {
            acc += i;
        }
        assembly {
            out := add(n, iszero(calldatasize()))
        }
    }

    /// Not a measurement: a rounding test returns one number.
    function rounding_two_values(uint8 a) public pure returns (uint256, uint256) {
        return (a, a);
    }

    /// No draw returns.
    function rounding_reverts(uint8) public pure returns (uint256) {
        revert("never");
    }

    /// Exact: no error either way.
    function rounding_exact(uint128 a, uint128 b) public pure returns (uint256) {
        return uint256(a) * 3 + b;
    }
}
