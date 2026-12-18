// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Run with UINT=5, NAME=ouroboros, and nothing else set.
contract EnvTest is Cheats {
    /// PASS: the variables' values.
    function check_values() public view {
        assert(vm.envUint("UINT") == 5);
        assert(keccak256(bytes(vm.envString("NAME"))) == keccak256("ouroboros"));
        assert(vm.envExists("UINT") && !vm.envExists("NOPE"));
    }

    /// PASS: the default only when unset.
    function check_defaults() public view {
        assert(vm.envOr("NOPE", uint256(3)) == 3);
        assert(vm.envOr("UINT", uint256(3)) == 5);
    }

    /// PASS: an unset variable reverts with forge's exact error.
    function check_missing_reverts_as_forge_does() public view {
        (bool ok, bytes memory data) =
            address(vm).staticcall(abi.encodeWithSignature("envUint(string)", "NOPE"));
        assert(!ok);
        bytes memory expected = abi.encodeWithSignature(
            "CheatcodeError(string)", "vm.envUint: environment variable \"NOPE\" not found"
        );
        assert(keccak256(data) == keccak256(expected));
    }

    /// FAIL: replayed through evm2, which reads the same value.
    function check_value_fails(uint256 x) public view {
        assert(x != vm.envUint("UINT"));
    }

    /// FAIL: the revert, replayed.
    function check_missing_fails() public view {
        (bool ok,) = address(vm).staticcall(abi.encodeWithSignature("envUint(string)", "NOPE"));
        assert(ok);
    }

    /// PASS: arguments that don't decode revert with forge's decoding error, which names no cheat.
    function check_decoding_errors_are_forges() public view {
        bytes4 envUint = bytes4(keccak256("envUint(string)"));
        (bool ok, bytes memory data) = address(vm).staticcall(abi.encodePacked(envUint, uint256(0x20), uint256(100)));
        assert(!ok);
        assert(keccak256(data) == keccak256(overrun()));
        (ok, data) = address(vm).staticcall(abi.encodePacked(envUint, uint256(0x20), uint256(1 << 255)));
        assert(!ok);
        bytes memory expected = abi.encodeWithSignature(
            "CheatcodeError(string)",
            "type check failed for \"offset (usize)\" with data: 8000000000000000000000000000000000000000000000000000000000000000"
        );
        assert(keccak256(data) == keccak256(expected));
    }

    /// FAIL: the same revert, replayed.
    function check_decoding_error_fails() public view {
        bytes4 envUint = bytes4(keccak256("envUint(string)"));
        (, bytes memory data) = address(vm).staticcall(abi.encodePacked(envUint, uint256(0x20), uint256(100)));
        assert(keccak256(data) != keccak256(overrun()));
    }

    function overrun() internal pure returns (bytes memory) {
        return abi.encodeWithSignature("CheatcodeError(string)", "ABI decoding failed: buffer overrun while deserializing");
    }

    /// STUCK: the name must be concrete.
    function check_symbolic_name() public view {
        vm.envUint(string(abi.encodePacked(svm.createUint256("n"))));
    }
}
