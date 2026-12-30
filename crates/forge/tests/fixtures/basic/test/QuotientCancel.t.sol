// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Quotients of checked products that cancel, as forge `--symbolic` cancels them: a product
/// divided by one of its factors, and an amount rounded up to a multiple of `1e18` and
/// divided back by a rate of at least `1e18`. Without the checks, or with a rate below the
/// rounding error, they don't cancel.
contract QuotientCancelTest {
    function check_a_product_by_a_constant_cancels(uint256 x) public pure {
        assert(x * 1e18 / 1e18 == x);
    }

    function check_a_product_by_a_factor_cancels(uint256 x, uint256 d) public pure {
        require(d > 0);
        assert(x * d / d == x);
    }

    function check_a_rounded_up_product_divides_back(uint256 balance, uint256 rate) public pure {
        require(rate >= 1e18);
        uint256 credits = (balance * rate + 1e18 - 1) / 1e18;
        assert(credits * 1e18 / rate == balance);
    }

    function check_an_unchecked_product_wraps_fails(uint256 x) public pure {
        unchecked {
            assert(x * 1e18 / 1e18 == x);
        }
    }

    function check_a_rate_below_the_rounding_error_fails(uint256 balance, uint256 rate) public pure {
        require(rate > 0);
        uint256 credits = (balance * rate + 1e18 - 1) / 1e18;
        assert(credits * 1e18 / rate == balance);
    }

    /// A total converted to 18 decimals as `amount * 1e18 / 1e6` on one side and as
    /// `amount * 1e12` on the other, as PSM3 converts USDC.
    function check_a_rescaled_divisor_cancels(uint256 value, uint256 usds, uint256 usdc) public pure {
        uint256 shares = usds + usdc * 1e12 + 1e30;
        uint256 assets = usds + usdc * 1e18 / 1e6 + 1e30;
        assert(value * shares / assets == value);
    }

    /// The same total converted down: `amount * 1e6 / 1e18` on one side, `amount / 1e12` on
    /// the other.
    function check_a_rescaled_down_divisor_cancels(uint256 value, uint256 usds, uint256 usdc) public pure {
        uint256 shares = usds + usdc / 1e12 + 1e30;
        uint256 assets = usds + usdc * 1e6 / 1e18 + 1e30;
        assert(value * shares / assets == value);
    }

    function check_a_product_scaled_down_divides(uint256 x) public pure {
        assert(x * 1e6 / 1e18 == x / 1e12);
    }

    function check_an_unchecked_rescaled_product_wraps_fails(uint256 x) public pure {
        unchecked {
            assert(x * 1e18 / 1e6 == x * 1e12);
        }
    }
}

interface QuotientVm {
    function assume(bool condition) external pure;
    function prank(address sender) external;
    function setArbitraryStorage(address target, bool overwrite) external;
}

contract RoundedLedger {
    uint256 public rate;
    mapping(address => uint256) public credits;
    mapping(address => uint256) public fixedRate;

    function balanceOf(address account) public view returns (uint256) {
        uint256 fixed_ = fixedRate[account];
        return credits[account] * 1e18 / (fixed_ == 0 ? rate : fixed_);
    }

    function optIn() external {
        uint256 balance = balanceOf(msg.sender);
        credits[msg.sender] = (balance * rate + 1e18 - 1) / 1e18;
        fixedRate[msg.sender] = 0;
    }
}

/// The rounded-up round trip through a contract's storage, as forge `--symbolic` proves it:
/// the credits come back from storage that may alias another account's, and the account
/// may be one whose slots the test already knows.
contract QuotientStorageTest {
    QuotientVm constant vm = QuotientVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    RoundedLedger ledger;

    function setUp() public {
        ledger = new RoundedLedger();
        vm.setArbitraryStorage(address(ledger), true);
    }

    function check_a_rounded_balance_stored_back_cancels(address account) external {
        vm.assume(ledger.rate() >= 1e18);
        uint256 fixed_ = ledger.fixedRate(account);
        vm.assume(fixed_ == 0 || fixed_ == 1e18);
        uint256 balance = ledger.balanceOf(account);
        vm.prank(account);
        ledger.optIn();
        assert(ledger.balanceOf(account) == balance);
    }
}
