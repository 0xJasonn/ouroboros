// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Cheat calls whose arguments don't decode, as forge 1.8.6 runs them: its decoder fails
/// when a word or the bytes the types lead it to lie past the end, and the call reverts
/// with `CheatcodeError("ABI decoding failed: buffer overrun while deserializing")`;
/// unpadded bytes and trailing bytes decode. Checked against concrete forge with `test_`
/// copies: every test passes but `_fails` (for `complete` false).
contract CheatOverrunTest {
    address internal constant VM = 0x7109709ECfa91a80626fF3989D68f67F5b1DD12D;
    bytes4 internal constant ASSERT_EQ_UINTS = bytes4(keccak256("assertEq(uint256[],uint256[])"));
    bytes4 internal constant ASSERT_EQ_BYTES = bytes4(keccak256("assertEq(bytes,bytes)"));
    bytes4 internal constant ASSERT_TRUE = bytes4(keccak256("assertTrue(bool)"));

    function overruns(bytes memory input) internal returns (bool) {
        (bool ok, bytes memory out) = VM.call(input);
        bytes memory expected = abi.encodeWithSignature(
            "CheatcodeError(string)", "ABI decoding failed: buffer overrun while deserializing"
        );
        return !ok && keccak256(out) == keccak256(expected);
    }

    function decodes(bytes memory input) internal returns (bool ok) {
        (ok,) = VM.call(input);
    }

    function check_a_bare_selector_overruns() public {
        assert(overruns(abi.encodePacked(ASSERT_EQ_UINTS)));
    }

    function check_a_missing_static_word_overruns() public {
        assert(overruns(abi.encodePacked(ASSERT_TRUE)));
    }

    function check_an_offset_past_the_end_overruns() public {
        assert(overruns(abi.encodePacked(ASSERT_EQ_UINTS, uint256(0x40), uint256(0x1000))));
    }

    function check_an_array_longer_than_its_words_overruns() public {
        assert(overruns(abi.encodePacked(ASSERT_EQ_UINTS, uint256(0x40), uint256(0x40), uint256(5), uint256(1))));
    }

    function check_bytes_past_the_end_overrun() public {
        assert(overruns(abi.encodePacked(ASSERT_EQ_BYTES, uint256(0x40), uint256(0x40), uint256(4), bytes3(0x010203))));
    }

    function check_unpadded_bytes_decode() public {
        assert(decodes(abi.encodePacked(ASSERT_EQ_BYTES, uint256(0x40), uint256(0x40), uint256(3), bytes3(0x010203))));
    }

    function check_trailing_bytes_decode() public {
        assert(decodes(abi.encodePacked(ASSERT_TRUE, uint256(1), uint8(7))));
    }

    /// The port's case: only a complete call succeeds.
    function check_an_incomplete_call_fails(bool complete) public {
        bytes memory input = complete
            ? abi.encodePacked(ASSERT_EQ_UINTS, uint256(0x40), uint256(0x40), uint256(0))
            : abi.encodePacked(ASSERT_EQ_UINTS);
        assert(decodes(input));
    }
}
