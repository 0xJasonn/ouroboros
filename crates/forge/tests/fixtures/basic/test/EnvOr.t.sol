// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Run with UINT=5, EMPTY set to "", BAD=xyz, and nothing else set. Each default is symbolic.
contract EnvOrTest is Cheats {
    /// PASS: an unset variable gives the default.
    function check_bool_default(bool x) public view {
        assert(vm.envOr("NOPE", x) == x);
        assert(vm.envOr("NOPE", true));
        assert(!vm.envOr("NOPE", false));
    }

    /// FAIL: x = true.
    function check_bool_default_fails(bool x) public view {
        assert(!vm.envOr("NOPE", x));
    }

    /// FAIL: a = 0x1234.
    function check_address_default_fails(address a) public view {
        assert(vm.envOr("NOPE", a) != address(0x1234));
    }

    /// FAIL: x = 7.
    function check_uint_default_fails(uint256 x) public view {
        assert(vm.envOr("NOPE", x) != 7);
    }

    /// FAIL: x = -7.
    function check_int_default_fails(int256 x) public view {
        assert(vm.envOr("NOPE", x) != -7);
    }

    /// FAIL: x = 0x77.
    function check_bytes32_default_fails(bytes32 x) public view {
        assert(vm.envOr("NOPE", x) != bytes32(uint256(0x77)));
    }

    /// PASS: a set variable's value, whatever the default.
    function check_set_wins(uint256 x) public view {
        assert(vm.envOr("UINT", x) == 5);
    }

    /// FAIL: x = 9; an empty variable gives the default.
    function check_empty_gives_the_default(uint256 x) public view {
        assert(vm.envOr("EMPTY", x) != 9);
    }

    /// PASS: a value that doesn't parse reverts as it does with any default.
    function check_garbage_reverts(uint256 x) public view {
        (bool ok, bytes memory data) =
            address(vm).staticcall(abi.encodeWithSignature("envOr(string,uint256)", "BAD", x));
        (bool zeroOk, bytes memory zeroData) =
            address(vm).staticcall(abi.encodeWithSignature("envOr(string,uint256)", "BAD", uint256(0)));
        assert(!ok && !zeroOk);
        assert(keccak256(data) == keccak256(zeroData));
    }

    /// PASS: arguments that don't decode revert as they do with any default.
    function check_overrun_reverts(uint256 x) public view {
        bytes4 envOrUint = bytes4(keccak256("envOr(string,uint256)"));
        (bool ok, bytes memory data) =
            address(vm).staticcall(abi.encodePacked(envOrUint, uint256(0x40), x, uint256(100)));
        (bool zeroOk, bytes memory zeroData) =
            address(vm).staticcall(abi.encodePacked(envOrUint, uint256(0x40), uint256(0), uint256(100)));
        assert(!ok && !zeroOk);
        assert(keccak256(data) == keccak256(zeroData));
        bytes memory expected = abi.encodeWithSignature(
            "CheatcodeError(string)", "ABI decoding failed: buffer overrun while deserializing"
        );
        assert(keccak256(data) == keccak256(expected));
    }

    /// FAIL: x = 4; a name that isn't UTF-8 names no variable.
    function check_invalid_name_gives_the_default(uint256 x) public view {
        (, bytes memory data) =
            address(vm).staticcall(abi.encodeWithSignature("envOr(string,uint256)", hex"ff", x));
        assert(abi.decode(data, (uint256)) != 4);
    }

    /// PASS: a dirty bool word decodes as nonzero, and a dirty address word as its low 160 bits.
    function check_dirty_words(uint256 w) public view {
        (, bytes memory flag) = address(vm).staticcall(abi.encodeWithSignature("envOr(string,bool)", "NOPE", w));
        assert(abi.decode(flag, (uint256)) == (w != 0 ? 1 : 0));
        (, bytes memory account) =
            address(vm).staticcall(abi.encodeWithSignature("envOr(string,address)", "NOPE", w));
        assert(abi.decode(account, (uint256)) == w & type(uint160).max);
    }

    /// PASS: the same, with concrete words.
    function check_dirty_concrete_words() public view {
        (, bytes memory flag) =
            address(vm).staticcall(abi.encodeWithSignature("envOr(string,bool)", "NOPE", uint256(2)));
        assert(abi.decode(flag, (uint256)) == 1);
        (, bytes memory account) = address(vm).staticcall(
            abi.encodeWithSignature("envOr(string,address)", "NOPE", type(uint256).max)
        );
        assert(abi.decode(account, (uint256)) == type(uint160).max);
    }

    /// FAIL: some w of 2 or more; the replay sees forge's decoding.
    function check_dirty_bool_fails(uint256 w) public view {
        (, bytes memory flag) = address(vm).staticcall(abi.encodeWithSignature("envOr(string,bool)", "NOPE", w));
        assert(w < 2 || abi.decode(flag, (uint256)) != 1);
    }

    /// STUCK: only a static default can be symbolic.
    function check_symbolic_string_default() public view {
        vm.envOr("NOPE", string(abi.encodePacked(svm.createUint256("s"))));
    }

    /// STUCK: the same for an array.
    function check_symbolic_array_default() public view {
        uint256[] memory values = new uint256[](1);
        values[0] = svm.createUint256("v");
        vm.envOr("NOPE", ",", values);
    }

    /// STUCK: the name must be concrete.
    function check_symbolic_name(uint256 x) public view {
        vm.envOr(string(abi.encodePacked(svm.createUint256("n"))), x);
    }
}
