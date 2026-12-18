// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// halmos #596: a zero-length RETURNDATACOPY past the end of the return data halts. The
/// offset comes from calldata, so whether it is past the end is the path's to decide.
contract ReturnDataCopyTest {
    /// Init code that returns the runtime after it: PUSH2 9 DUP1 PUSH1 10 PUSH0 CODECOPY
    /// PUSH0 RETURN. Runtime: PUSH1 0 (size) PUSH1 0 CALLDATALOAD (offset) PUSH1 0 (dest)
    /// RETURNDATACOPY STOP.
    function deploy() internal returns (address a) {
        bytes memory init = abi.encodePacked(hex"610009", hex"80600a5f395ff3", hex"600060003560003e00");
        assembly {
            a := create(0, add(init, 32), mload(init))
        }
    }

    // PASS
    function check_a_copy_at_a_symbolic_offset(uint256 off) public {
        (bool ok,) = deploy().call(abi.encode(off));
        assert(ok == (off == 0));
    }

    // FAIL: at any offset but 0
    function check_a_copy_at_a_symbolic_offset_twin(uint256 off) public {
        (bool ok,) = deploy().call(abi.encode(off));
        assert(ok);
    }
}
