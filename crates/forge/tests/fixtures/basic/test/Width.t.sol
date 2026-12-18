// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Independent branches, whose paths `--width` (halmos's name) caps. As in halmos there is
/// no cap by default.
contract WidthTest {
    function count(uint256 a, uint256 b, uint256 c) internal pure returns (uint256 n) {
        if (a == 1) n++;
        if (b == 2) n++;
        if (c == 3) n++;
    }

    /// PASS: with no width given, all 16,384 paths are followed, past the old default of 10,000.
    function check_every_path_without_a_width(uint256 x) public pure {
        // Written out, not looped, so the loop bound doesn't cut it first.
        uint256 n;
        if (x & 0x1 != 0) n++;
        if (x & 0x2 != 0) n++;
        if (x & 0x4 != 0) n++;
        if (x & 0x8 != 0) n++;
        if (x & 0x10 != 0) n++;
        if (x & 0x20 != 0) n++;
        if (x & 0x40 != 0) n++;
        if (x & 0x80 != 0) n++;
        if (x & 0x100 != 0) n++;
        if (x & 0x200 != 0) n++;
        if (x & 0x400 != 0) n++;
        if (x & 0x800 != 0) n++;
        if (x & 0x1000 != 0) n++;
        if (x & 0x2000 != 0) n++;
        assert(n <= 14);
    }

    /// PASS: halmos's `--width 0` is no cap.
    /// @custom:halmos --width 0
    function check_eight_paths_with_width_zero(uint256 a, uint256 b, uint256 c) public pure {
        assert(count(a, b, c) <= 3);
    }

    /// STUCK: the tag's width leaves forks past the second path unexplored.
    /// @custom:halmos --width 2
    function check_eight_paths_past_a_tagged_width(uint256 a, uint256 b, uint256 c) public pure {
        assert(count(a, b, c) <= 3);
    }
}
