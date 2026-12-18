// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A stability pool's ratios, as Liquity's computes them: debt per unit of deposits against
/// `1e18`, and a depositor's collateral gain. A ratio bounds the order of its terms and a
/// depositor's share bounds the gain by what was seized; without the deposit's bound on the
/// total, the gain can exceed it.
contract RatioOrderTest {
    function check_a_ratio_below_one_orders_its_terms(uint80 debt, uint80 deposits) public pure {
        require(deposits > 0);
        uint256 ratio = uint256(debt) * 1e18 / deposits;
        require(ratio + 1 <= 1e18);
        assert(debt < deposits);
    }

    function check_a_window_below_one_orders_its_terms(uint80 debt, uint80 deposits) public pure {
        require(deposits > 0);
        uint256 ratio = uint256(debt) * 1e18 / deposits;
        unchecked {
            require(1e18 - 1 - ratio < 1e9);
        }
        assert(debt < deposits);
    }

    function check_a_gain_is_at_most_the_seized_collateral(uint80 seized, uint80 total, uint80 deposit)
        public
        pure
    {
        require(total > 0 && deposit <= total);
        uint256 perUnit = 1e18 * uint256(seized) / total;
        uint256 gain = perUnit * deposit / 1e18;
        assert(gain <= seized);
    }

    function check_a_gain_beyond_the_total_deposit_fails(uint80 seized, uint80 total, uint80 deposit)
        public
        pure
    {
        require(total > 0);
        uint256 perUnit = 1e18 * uint256(seized) / total;
        uint256 gain = perUnit * deposit / 1e18;
        assert(gain <= seized);
    }
}
