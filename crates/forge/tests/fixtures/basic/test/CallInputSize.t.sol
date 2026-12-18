// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A call whose input size is symbolic, with more values than the engine splits it into:
/// the callee sees the size, and bytes past it read as zero (Mythril #528).
contract CallInputSizeTest {
    /// Init code returning the runtime after it, then the runtime: PUSH0 CALLDATALOAD PUSH0
    /// MSTORE CALLDATASIZE PUSH1 32 MSTORE PUSH1 64 PUSH0 RETURN, the first calldata word
    /// and the calldata's size.
    function deploy() internal returns (address a) {
        bytes memory init = abi.encodePacked(hex"61000c", hex"80600a5f395ff3", hex"5f355f52366020526040" hex"5ff3");
        assembly {
            a := create(0, add(init, 32), mload(init))
        }
    }

    function call(uint256 size) internal returns (uint256 word, uint256 seen) {
        address a = deploy();
        assembly {
            mstore(0x80, not(0))
            mstore(0xa0, not(0))
            if iszero(call(gas(), a, 0, 0x80, size, 0, 64)) { revert(0, 0) }
            word := mload(0)
            seen := mload(32)
        }
    }

    // PASS
    function check_a_call_input_of_symbolic_size(uint8 size) public {
        (uint256 word, uint256 seen) = call(size);
        assert(seen == size);
        if (size >= 32) {
            assert(word == type(uint256).max);
        } else {
            assert(word == ~(type(uint256).max >> (8 * uint256(size))));
        }
    }

    // FAIL: at size 200
    function check_a_call_input_of_symbolic_size_twin(uint8 size) public {
        (, uint256 seen) = call(size);
        assert(seen != 200);
    }

    // PASS: too large to copy, so the callee reads the caller's memory in place
    function check_a_call_input_too_large_to_copy(uint16 size) public {
        (uint256 word, uint256 seen) = call(size);
        assert(seen == size);
        if (size >= 32) {
            assert(word == type(uint256).max);
        } else {
            assert(word == ~(type(uint256).max >> (8 * uint256(size))));
        }
    }
}
