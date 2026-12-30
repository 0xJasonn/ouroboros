// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";
import {AnyCaller} from "./HarnessReentry.t.sol";

interface Ffi {
    function ffi(string[] calldata command) external returns (bytes memory);
}

/// Tests no explored path of which returns, each within a limit that an input past it may
/// not share: only `bytes` of 7 bytes pass, a length the run doesn't take.
contract NothingFoundTest is Cheats {
    uint256 internal count;

    /// REVERT_ALL, naming the lengths.
    function check_lengths_revert(bytes calldata data) public pure {
        require(data.length == 7);
    }

    /// VACUOUS, naming the lengths.
    function check_lengths_assumed_away(bytes calldata data) public pure {
        vm.assume(data.length == 7);
    }

    /// REVERT_ALL, naming the lengths: a draw takes 7 bytes too, but never the ones that pass.
    function optimize_lengths(bytes calldata data) public pure returns (int256) {
        require(data.length == 7 && keccak256(data) == bytes32(uint256(1)));
        return 1;
    }

    /// VACUOUS, naming the lengths.
    function optimize_assumed_away(bytes calldata data) public pure returns (int256) {
        vm.assume(data.length == 7 && keccak256(data) == bytes32(uint256(1)));
        return 1;
    }

    /// UNKNOWN: it returns after 300 iterations, past the loop bound, for an input no draw
    /// takes.
    function optimize_past_the_loop_bound(uint256 n) public pure returns (int256) {
        uint256 i;
        while (i < n && i < 300) i++;
        unchecked {
            require(i == 300 && n * 7 == 0x0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad0bad);
        }
        return 1;
    }

    /// STUCK: whether it returns past the cheatcode isn't known.
    function optimize_unsupported(uint256 n) public returns (int256) {
        Ffi(address(vm)).ffi(new string[](1));
        return int256(n);
    }

    /// UNKNOWN: it returns once `count` is up, which only a call before it could do.
    function optimize_after_calls() public view returns (int256) {
        require(count != 0);
        return int256(count);
    }
}

/// Helpers that share the prefixes but return nothing to measure aren't tests.
contract PrefixedHelpersTest {
    uint256 internal route;

    function optimizeRoute(uint256 to) public {
        route = to;
    }

    function roundingParts(uint256 a, uint256 b) public pure returns (uint256, uint256) {
        return (a / b, a % b);
    }

    function roundingTable(uint256 a) public pure returns (uint256[1] memory) {
        return [a];
    }

    function check_nothing() public pure {}

    /// MAX 3: without the underscore, one that returns an int256 is a test.
    function optimizeThree() public pure returns (int256) {
        return 3;
    }

    function roundingThird(uint8 a) public pure returns (uint256) {
        return uint256(a) / 3;
    }
}

contract Gate {
    uint256 public sum;

    function put(bytes calldata data) external {
        sum += data.length;
    }
}

/// Invariants that only a call with 7 bytes, a length the run doesn't take, would let pass.
contract NothingFoundInvariantTest is Cheats {
    Gate internal gate = new Gate();

    /// REVERT_ALL, naming the lengths and the depth.
    function invariant_reverts() public view {
        require(gate.sum() == 7);
    }

    /// VACUOUS, naming the lengths and the depth.
    function invariant_assumed_away() public view {
        vm.assume(gate.sum() == 7);
    }
}

/// BOUNDED with no path passing: the target may call the test's own test, where it is cut.
contract NothingFoundReentryInvariantTest {
    AnyCaller internal caller = new AnyCaller();

    function test_fails() public pure {
        assert(false);
    }

    function invariant_reverts() public pure {
        revert();
    }
}
