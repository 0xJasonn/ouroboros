// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `optimize…` tests: the largest `int256` each returns.
contract OptimizeTest {
    /// MAX 6, proven: 3x/7 rounded down is at most 6/7 below the exact quotient.
    function optimize_floor_error(uint64 x) public pure returns (int256) {
        uint256 down = uint256(x) * 3 / 7;
        return int256(uint256(x) * 3 - down * 7);
    }

    /// MAX -5, proven: every value is negative, the largest at x = 0.
    function optimize_negative(uint8 x) public pure returns (int256) {
        return -int256(uint256(x)) - 5;
    }

    /// MAX 100, proven, for the one x that only the solver finds: x * 7 is a constant the
    /// code holds, but x isn't, so no draw takes it.
    function optimize_needle(uint256 x) public pure returns (int256) {
        unchecked {
            if (x * 7 == 0x0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad) {
                return 100;
            }
        }
        return 0;
    }

    /// MAX 1000002, proven, on the test's only path, which no draw reaches: a path that ends
    /// with none left to follow is judged like any other.
    function optimize_one_path(uint32 x) public pure returns (int256) {
        unchecked {
            return int256((uint256(x) * 3 + 12345) % 1000003);
        }
    }

    /// MAX 43453, proven: the path that returns it is the last to end, and
    /// only the solver finds its key.
    function optimize_last_path(uint256 key, uint16 x) public pure returns (int256) {
        unchecked {
            if (key * 7 != 0x0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad) {
                return 0;
            }
        }
        return x > 43453 ? int256(0) : int256(uint256(x));
    }

    /// MAX 255, not proven: the loop bound cuts the symbolic run at n = 2, and a draw of
    /// the largest uint8 finds the rest.
    function optimize_loop(uint8 n) public pure returns (int256 total) {
        for (uint256 i = 0; i < n; i++) {
            total += 1;
        }
    }

    /// ERROR: the value to make largest is an int256.
    function optimize_unsigned(uint8 x) public pure returns (uint256) {
        return x;
    }

    /// REVERT_ALL: no input returns.
    function optimize_reverts(uint8 x) public pure returns (int256) {
        revert(x > 0 ? "positive" : "zero");
    }
}

contract PeakTest {
    /// The most is 0, at a number that no constant gives away, only the slope toward it.
    function optimize_peak(uint256 x) public view returns (int256) {
        require(x < 1e31);
        int256 off = int256(x) - int256(uint256(uint160(address(this))) / 7 % 1e30);
        return -off * off;
    }
}
