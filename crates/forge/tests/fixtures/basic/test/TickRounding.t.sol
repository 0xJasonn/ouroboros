// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// Uniswap V3 tick arithmetic: `int24` quotients multiplied back by their divisor.
contract TickRoundingTest {
    /// `compress` rounds toward negative infinity.
    function compress(int24 tick, int24 spacing) internal pure returns (int24 compressed) {
        compressed = tick / spacing;
        if (tick < 0 && tick % spacing != 0) compressed--;
    }

    function check_compress_rounds_down(int24 tick, int24 spacing) public pure {
        require(spacing > 0);
        assert(int256(compress(tick, spacing)) * spacing <= tick);
    }

    function check_compress_is_within_one_spacing(int24 tick, int24 spacing) public pure {
        require(spacing > 0);
        assert((int256(compress(tick, spacing)) + 1) * spacing > tick);
    }

    /// Fails at a negative tick off the spacing: `/` rounds toward zero.
    function check_division_rounds_down_fails(int24 tick, int24 spacing) public pure {
        require(spacing > 0);
        assert(int256(tick / spacing) * spacing <= tick);
    }
}
