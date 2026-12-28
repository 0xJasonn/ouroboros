// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface Svm {
    function createBytes(uint256 size, string calldata name) external returns (bytes memory);
}

interface Vm {
    function assume(bool condition) external pure;
}

/// Copies of `bytes` whose length is symbolic. Built for a fork without `MCOPY`.
contract CopyLoopTest {
    Svm constant svm = Svm(address(uint160(uint256(keccak256("svm cheat code")))));
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function data(uint256 len) internal returns (bytes memory raw) {
        raw = svm.createBytes(160, "raw");
        vm.assume(len <= 160);
        assembly {
            mstore(raw, len)
        }
    }

    /// PASS, and in few paths: the length isn't followed word by word.
    function check_the_copy_has_every_byte(uint256 len, uint256 at) public {
        bytes memory raw = data(len);
        vm.assume(at < len);
        bytes memory copy = bytes.concat(raw);
        assert(copy.length == len && copy[at] == raw[at]);
    }

    /// PASS: what comes after the copy is as it was.
    function check_nothing_past_the_copy_is_written(uint256 len) public {
        bytes memory raw = data(len);
        uint256 marker;
        assembly {
            marker := add(mload(0x40), 0x140)
            mstore(marker, 77)
        }
        bytes memory copy = bytes.concat(raw);
        uint256 left;
        assembly {
            left := mload(marker)
        }
        assert(left == 77 && copy.length == len);
    }

    /// FAIL: a length past the loop bound's.
    function check_a_byte_of_one_length(uint256 len) public {
        bytes memory copy = bytes.concat(data(len));
        assert(len != 145 || copy[144] != 0x42);
    }
}
