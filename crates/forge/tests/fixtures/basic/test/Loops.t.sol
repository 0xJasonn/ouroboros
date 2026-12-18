// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Branchy {
    function pick(uint256 x) external pure returns (uint256) {
        return x > 5 ? 1 : 0;
    }
}

/// The runner's default loop bound is 2.
contract LoopsTest {
    Branchy internal branchy = new Branchy();

    /// BOUNDED: no input up to 2 iterations fails, but more weren't checked.
    function check_symbolic_loop(uint256 n) public pure {
        uint256 sum;
        for (uint256 i = 0; i < n; i++) {
            sum += 1;
        }
        assert(sum <= n);
    }

    /// FAIL: one iteration is within the bound.
    function check_fails_within_the_bound(uint256 n) public pure {
        uint256 sum;
        for (uint256 i = 0; i < n; i++) {
            sum += 1;
        }
        assert(sum != 1);
    }

    /// BOUNDED: the loop's condition is concrete, but the branch in its body is symbolic
    /// and runs 4 times. PASS with a bound of 4.
    function check_concrete_loop_symbolic_body(uint256 a) public pure {
        uint256 s;
        for (uint256 i = 0; i < 4; i++) {
            if (a > i) s++;
        }
        assert(s <= 4);
    }

    /// PASS: a loop with a concrete condition never forks, so it isn't bounded.
    function check_concrete_loop() public pure {
        uint256 sum;
        for (uint256 i = 0; i < 10; i++) {
            sum += i;
        }
        assert(sum == 45);
    }

    function small(uint256 x) internal pure returns (uint256) {
        return x > 5 ? 1 : 0;
    }

    /// PASS: three calls of one internal function from three places are three loop heads.
    function check_internal_calls(uint256 a, uint256 b, uint256 c) public pure {
        assert(small(a) + small(b) + small(c) <= 3);
    }

    /// PASS: each external call is a new frame, which starts counting again.
    function check_external_calls(uint256 a, uint256 b, uint256 c) public view {
        assert(branchy.pick(a) + branchy.pick(b) + branchy.pick(c) <= 3);
    }
}
