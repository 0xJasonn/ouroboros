// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A balance assumed within 1e12 of a known one, as Curve's `get_y` rungs assume it: the
/// assert fails only at the known balance, a constant of the assumption. A square has no
/// inverse for repair to work back through, and the window is too wide to enumerate.
contract ConstantSweepTest {
    function check_square_at_the_window_center(uint256 x) external pure {
        require(x + 10 ** 12 >= 8 * 10 ** 18 && x <= 8 * 10 ** 18 + 10 ** 12);
        unchecked {
            assert(x * x != 64 * 10 ** 36);
        }
    }
}
