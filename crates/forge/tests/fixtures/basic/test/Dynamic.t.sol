// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Dynamic arguments: each combination of candidate lengths gets an exact, canonical
/// encoding.
contract DynamicTest {
    struct Inner {
        bool y;
        uint8[] z;
    }

    struct Outer {
        uint256 x;
        Inner inner;
    }

    /// BOUNDED: the calldata is exactly the selector, the offset, the length and the data
    /// padded to words, with nothing after it.
    function check_exact_size(bytes calldata b) public pure {
        assert(msg.data.length == 4 + 32 + 32 + ((b.length + 31) / 32) * 32);
    }

    /// BOUNDED: the padding after the data is zeros.
    function check_padding_is_zero(bytes calldata b) public pure {
        if (b.length % 32 != 0) {
            bytes32 last;
            assembly {
                last := calldataload(sub(calldatasize(), 32))
            }
            uint256 padding = 32 - b.length % 32;
            assert(uint256(last) & ((1 << (8 * padding)) - 1) == 0);
        }
    }

    /// FAIL with 65 bytes whose last is 0x42.
    function check_bytes_fail(bytes memory b) public pure {
        assert(b.length != 65 || b[64] != 0x42);
    }

    /// FAIL with a 65-byte string starting "hi".
    function check_string_fail(string memory s) public pure {
        bytes memory b = bytes(s);
        assert(b.length != 65 || b[0] != "h" || b[1] != "i");
    }

    /// FAIL with two elements, the second 7 more than the first.
    function check_array_fail(uint256[] memory a) public pure {
        assert(a.length != 2 || a[0] > type(uint256).max - 7 || a[1] != a[0] + 7);
    }

    /// FAIL with x = 3, y true and z = [9].
    function check_tuple_fail(Outer memory p) public pure {
        assert(!(p.x == 3 && p.inner.y && p.inner.z.length == 1 && p.inner.z[0] == 9));
    }

    /// BOUNDED: only for the lengths 0, 1 and 2.
    function check_array_pass(uint256[] memory a) public pure {
        assert(a.length <= 2);
    }

    /// BOUNDED: only for the length the tag names.
    /// @custom:halmos --array-lengths a=5
    function check_named_length(uint256[] memory a) public pure {
        assert(a.length == 5);
    }

    /// ERROR: the tag names no argument of this test.
    /// @custom:halmos --array-lengths aa=1
    function check_misnamed_length(uint256[] memory a) public pure {}
}

/// ERROR for every test: the contract's tag names no argument of any of its tests.
/// @custom:halmos --array-lengths missing=1
contract MisnamedLengthsTest {
    function check_one(uint256[] memory a) public pure {
        assert(a.length < 3);
    }

    function check_two(uint256 x) public pure {
        assert(x == x);
    }
}

/// PASS: the contract's tag names an argument of one of its tests.
/// @custom:halmos --array-lengths a=4
contract ContractLengthsTest {
    function check_named(uint256[] memory a) public pure {
        assert(a.length == 4);
    }

    function check_other(bytes memory b) public pure {
        assert(b.length != 3);
    }
}
