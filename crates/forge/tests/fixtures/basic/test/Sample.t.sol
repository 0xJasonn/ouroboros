// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// `--sample`: a draw of the arguments on the concrete interpreter before the symbolic run.
contract SampleTest {
    /// BOUNDED without `--sample`: n = 7 takes seven iterations, past the loop bound of 2.
    /// FAIL with it, for n = 7.
    function check_count(uint8 n) public pure {
        uint256 total;
        for (uint256 i = 0; i < n; i++) {
            total += 1;
        }
        assert(total != 7);
    }

    /// FAIL for n = 9 with or without `--sample`: its own tag samples it.
    /// @custom:halmos --sample 1000
    function check_tagged(uint8 n) public pure {
        uint256 total;
        for (uint256 i = 0; i < n; i++) {
            total += 1;
        }
        assert(total != 9);
    }

    /// BOUNDED without `--sample`: counting the amounts from 1 to 1e9 runs past the loop
    /// bound. FAIL with it, once a draw gives all eight such amounts: as a pool's deposits,
    /// they share a scale.
    function check_scaled(uint256[8] memory amounts) public pure {
        uint256 within;
        for (uint256 i = 0; i < 8; i++) {
            if (amounts[i] >= 1 && amounts[i] <= 1e9) {
                within += 1;
            }
        }
        uint256 counted;
        for (uint256 i = 0; i < within; i++) {
            counted += 1;
        }
        assert(counted != 8);
    }

    /// PASS either way: no draw fails it, so the symbolic run judges it.
    function check_holds(uint256 x) public pure {
        assert(x | 1 != 0);
    }
}

/// `--sample` with a setUp() the concrete interpreter can't run alone: its svm value comes
/// from a path. The symbolic run judges the test, BOUNDED as without the flag.
contract SampleSymbolicSetUpTest is Cheats {
    uint256 internal limit;

    function setUp() public {
        limit = svm.createUint256("limit");
    }

    function check_count(uint8 n) public view {
        uint256 total;
        for (uint256 i = 0; i < n; i++) {
            total += 1;
        }
        assert(total != 7 || limit == limit);
    }
}
