// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// assertEq and assertNotEq on bytes, strings and arrays.
contract DynamicAssertsTest is Cheats {
    /// BOUNDED: equal contents, at each length tried.
    function check_bytes_equal_to_themselves(bytes memory b) public pure {
        vm.assertEq(b, b);
        vm.assertEq(string(b), string(abi.encodePacked(b)), "same text");
    }

    /// FAIL with b = 0x07.
    /// @custom:halmos --array-lengths b={0,1,2}
    function check_bytes_differ(bytes memory b) public pure {
        vm.assertNotEq(b, hex"07");
    }

    /// FAIL with a = [1, 2].
    function check_arrays_differ(uint256[] memory a) public pure {
        uint256[] memory expected = new uint256[](2);
        expected[0] = 1;
        expected[1] = 2;
        vm.assertNotEq(abi.encode(a), abi.encode(expected));
        vm.assertEq(a, a);
    }

    /// FAIL: arrays of different lengths are never equal.
    function check_lengths_differ(uint256 x) public pure {
        uint256[] memory one = new uint256[](1);
        uint256[] memory two = new uint256[](2);
        one[0] = x;
        vm.assertEq(one, two);
    }

    /// PASS: an address array is not equal to a longer one.
    function check_address_arrays(address a) public pure {
        address[] memory one = new address[](1);
        address[] memory two = new address[](2);
        one[0] = a;
        vm.assertNotEq(one, two);
    }
}

/// Equal hashes of encodings imply equal arrays, under the hash axioms.
contract HashedArraysTest is Cheats {
    /// BOUNDED: the hashes of the two encodings are equal only if the arrays are.
    /// @custom:halmos --array-lengths x={0,1},y={0,1}
    function check_equal_hashes(uint256[] memory x, uint256[] memory y) public pure {
        vm.assume(keccak256(abi.encode(x)) == keccak256(abi.encode(y)));
        vm.assertEq(x, y);
    }

    /// VACUOUS: a 160-byte encoding hashes to a concrete array's hash only if it is that
    /// array, which has another length.
    /// @custom:halmos --array-lengths x={3}
    function check_long_concrete_hash(uint256[] memory x) public pure {
        uint256[] memory c = new uint256[](4);
        vm.assume(keccak256(abi.encode(x)) == keccak256(abi.encode(c)));
        assert(false);
    }
}
