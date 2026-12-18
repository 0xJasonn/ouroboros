// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// forge's `vm.random*` cheats: each value is symbolic, so a test passes only if every value
/// the generator could draw passes it.
contract RandomTest is Cheats {
    function check_uint_bits_fit() public view {
        uint256 small = vm.randomUint(8);
        uint256 address_sized = vm.randomUint(160);
        assert(small <= type(uint8).max);
        assert(address_sized <= type(uint160).max);
    }

    function check_uint_bits_reach_the_top() public view {
        // A real FAIL: some draw is 255.
        assert(vm.randomUint(8) != 255);
    }

    function check_zero_bits_give_zero() public view {
        assert(vm.randomUint(0) == 0);
        assert(vm.randomInt(0) == 0);
    }

    function check_int_bits_are_sign_extended() public view {
        int256 small = vm.randomInt(8);
        assert(small >= type(int8).min && small <= type(int8).max);
    }

    function check_int_bits_reach_the_bottom() public view {
        assert(vm.randomInt(8) != type(int8).min);
    }

    function check_too_many_bits_revert() public {
        (bool ok, bytes memory data) =
            address(vm).call(abi.encodeWithSignature("randomUint(uint256)", 257));
        assert(!ok);
        assert(keccak256(data) == keccak256(cheatcodeError("vm.randomUint: number of bits cannot exceed 256")));
        (ok, data) = address(vm).call(abi.encodeWithSignature("randomInt(uint256)", 257));
        assert(!ok);
        assert(keccak256(data) == keccak256(cheatcodeError("vm.randomInt: number of bits cannot exceed 256")));
    }

    function check_range_holds(uint256 min, uint256 max) public view {
        vm.assume(min <= max);
        uint256 value = vm.randomUint(min, max);
        assert(min <= value && value <= max);
    }

    function check_range_reaches_its_ends() public view {
        // A real FAIL: some draw is 1000.
        assert(vm.randomUint(10, 1000) < 1000);
    }

    function check_a_single_value_range() public view {
        assert(vm.randomUint(7, 7) == 7);
    }

    function check_reversed_range_reverts(uint256 min, uint256 max) public view {
        try vm.randomUint(min, max) returns (uint256 value) {
            assert(min <= max);
            assert(min <= value && value <= max);
        } catch (bytes memory data) {
            assert(min > max);
            assert(keccak256(data) == keccak256(cheatcodeError("vm.randomUint: min must be less than or equal to max")));
        }
    }

    function check_reversed_range_fails(uint256 min, uint256 max) public view {
        // A real FAIL, for min > max, with forge's message.
        try vm.randomUint(min, max) returns (uint256) {}
        catch (bytes memory data) {
            assert(keccak256(data) != keccak256(cheatcodeError("vm.randomUint: min must be less than or equal to max")));
        }
    }

    function check_too_many_bits_fail() public view {
        // A real FAIL, with forge's message.
        try vm.randomInt(300) returns (int256) {}
        catch (bytes memory data) {
            assert(keccak256(data) != keccak256(cheatcodeError("vm.randomInt: number of bits cannot exceed 256")));
        }
    }

    function check_256_bits_take_any_value() public view {
        assert(vm.randomUint(256) != type(uint256).max || vm.randomInt(256) != type(int256).min);
    }

    function check_zero_bits_draw_nothing() public view {
        // A real FAIL: the zero-bit draw is no value of its own.
        vm.randomUint(0);
        assert(vm.randomUint(8) != 7);
    }

    function check_word_cheats_take_any_value() public view {
        // A real FAIL: two draws can be equal.
        assert(vm.randomUint() != vm.randomUint());
    }

    function check_int_takes_negative_values() public view {
        assert(vm.randomInt() >= 0);
    }

    function check_small_types_fit() public view {
        address a = vm.randomAddress();
        bool b = vm.randomBool();
        bytes4 four = vm.randomBytes4();
        bytes8 eight = vm.randomBytes8();
        uint256 aw;
        uint256 bw;
        uint256 fw;
        uint256 ew;
        assembly {
            aw := a
            bw := b
            fw := four
            ew := eight
        }
        assert(aw >> 160 == 0);
        assert(bw <= 1);
        assert(fw << 32 == 0);
        assert(ew << 64 == 0);
    }

    /// The clock in milliseconds, as forge reads it: any value below 2^128.
    function check_unix_time_fits() public view {
        assert(vm.unixTime() >> 128 == 0);
    }

    function check_unix_time_finds_a_value() public view {
        // A real FAIL: the counterexample names the time.
        assert(vm.unixTime() != 1_700_000_000_000);
    }

    function check_bytes4_finds_a_value() public view {
        // A real FAIL: the counterexample names the draw.
        assert(vm.randomBytes4() != bytes4(0xdeadbeef));
    }

    function check_random_bytes_have_their_length() public view {
        bytes memory data = vm.randomBytes(3);
        assert(data.length == 3);
        assert(vm.randomBytes(0).length == 0);
    }

    function check_random_bytes_find_a_value() public view {
        bytes memory data = vm.randomBytes(2);
        assert(!(data[0] == 0x12 && data[1] == 0x34));
    }

    function check_set_seed_is_not_supported() public {
        vm.setSeed(1);
    }

    function cheatcodeError(string memory message) internal pure returns (bytes memory) {
        return abi.encodeWithSignature("CheatcodeError(string)", message);
    }
}
