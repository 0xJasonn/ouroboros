// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `--unchecked-wraps`: each PASSes without the flag, having no property.
contract WrapsTest {
    /// FAIL under either kind: an unchecked product wraps.
    function check_unchecked_mul(uint256 a, uint256 b) public pure returns (uint256 c) {
        unchecked {
            c = a * b;
        }
    }

    /// PASS under either kind: a wrap reverts, and the guard rules out the unsigned one, so
    /// signed words aren't these.
    function check_checked_mul(uint256 a, uint256 b) public pure returns (uint256) {
        return a * b;
    }

    /// PASS under either kind: the branch rules the wrap out.
    function check_guarded_sub(uint256 a, uint256 b) public pure returns (uint256 c) {
        if (a < b) return 0;
        unchecked {
            c = a - b;
        }
    }

    /// FAIL unsigned only: two int128s multiply within the signed range, and a negative
    /// one wraps as an unsigned word.
    function check_small_signed_mul(int128 a, int128 b) public pure returns (int256 c) {
        unchecked {
            c = int256(a) * int256(b);
        }
    }

    /// PASS under either kind: `x - 5` as the optimizer writes it, `x + not(4)`, behind
    /// the guard that keeps the subtraction from wrapping.
    function check_guarded_negated_add(uint256 x) public pure returns (uint256 c) {
        if (x < 5) return 0;
        assembly {
            c := add(x, not(4))
        }
    }

    /// PASS under either kind: a difference only tested for zero, as solc compiles `a != b`
    /// in a branch, is no arithmetic.
    function check_compared_difference(uint256 a, uint256 b) public pure returns (uint256 c) {
        assembly {
            if sub(a, b) { c := 1 }
        }
    }

    /// PASS under either kind: the product, on one side of a diamond the engine merges, can
    /// wrap only where the other side runs.
    function check_merged_side(uint256 x) public pure returns (uint256 c) {
        unchecked {
            c = x < 2 ? x * 2 ** 254 : 0;
        }
    }

    /// PASS under either kind: the engine tries to merge the diamond, records the product on
    /// its side, and gives up past its step limit; the path that skips the side never
    /// multiplied.
    function check_abandoned_merge(uint256 x) public pure returns (uint256 p) {
        assembly {
            switch lt(x, 2)
            case 1 {
                p := mul(x, shl(254, 1))
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
                p := add(p, 1)
            }
        }
    }

    /// Wraps, then reverts unless `a` is 0, when it can't have wrapped.
    function wrapThenRevert(uint256 a) external pure returns (uint256 c) {
        unchecked {
            c = a * 3;
        }
        if (a != 0) revert();
    }

    /// PASS under either kind: the call that wrapped reverted, so the path kept nothing of it.
    function check_caught_revert(uint256 a) public view {
        try this.wrapThenRevert(a) {} catch {}
    }

    /// PASS under either kind: after Solady's `FixedPointMathLib.sqrt` (MIT). Each Newton
    /// step's sum is ruled out alone, and the solvers answer the other wraps one at a time,
    /// where all together keep them past their time limit.
    function check_newton_sqrt(uint128 i, uint128 n) public pure returns (uint256 z) {
        uint256 x = uint256(i) * i + n;
        assembly {
            let r := shl(7, lt(0xffffffffffffffffffffffffffffffff, x))
            r := or(r, shl(6, lt(0xffffffffffffffffff, shr(r, x))))
            r := or(r, shl(5, lt(0xffffffffff, shr(r, x))))
            r := or(r, shl(4, lt(0xffffff, shr(r, x))))
            z := shl(shr(1, r), 181)
            z := shr(18, mul(z, add(shr(r, x), 65536)))
            z := shr(1, add(z, div(x, z)))
            z := shr(1, add(z, div(x, z)))
            z := shr(1, add(z, div(x, z)))
            z := shr(1, add(z, div(x, z)))
            z := shr(1, add(z, div(x, z)))
            z := shr(1, add(z, div(x, z)))
            z := shr(1, add(z, div(x, z)))
            z := sub(z, lt(div(x, z), z))
        }
        // The returning path knows the root is right: with that, the wraps asked together
        // are what time out.
        require(z == i);
    }

    /// In storage, so the compiler can't fold the subtraction.
    uint256 internal one = 1;

    /// FAIL unsigned, with no input to search.
    function check_concrete_sub() public view returns (uint256 c) {
        unchecked {
            c = one - 2;
        }
    }
}
