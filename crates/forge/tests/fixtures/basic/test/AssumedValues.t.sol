// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Values `vm.assume` pins or bounds where the engine needs them concrete: an offset, a
/// cheat's argument and a call's input size. Checked against forge 1.8 with `test_` copies
/// of these functions for the values the assumptions allow.
contract AssumedValuesTest is Cheats {
    /// PASS: the init code's offset is the one value the path allows.
    function check_an_assumed_offset(uint16 offset) public {
        vm.assume(offset == 0x80);
        address created;
        uint256 size;
        assembly {
            mstore(0x80, 0x6001600c60003960016000f30000000000000000000000000000000000000000)
            created := create(0, offset, 13)
            size := extcodesize(created)
        }
        assert(created != address(0));
        assert(size == 1);
    }

    /// PASS: `vm.etch` takes the one address the path allows.
    function check_an_assumed_cheat_argument(address who) public {
        vm.assume(who == address(0xBEEF));
        vm.etch(who, hex"00");
        assert(address(0xBEEF).code.length == 1);
    }

    /// PASS: each of the 25 sizes the path allows, all above the first 32, is a path of
    /// its own, and every one of them is decided. As in forge, a false condition makes the
    /// call fail rather than rejecting the inputs.
    function check_a_size_bounded_below(uint256 size, bool condition) public {
        vm.assume(size >= 36);
        vm.assume(size <= 60);
        bytes memory data = abi.encodeWithSelector(bytes4(keccak256("assume(bool)")), condition);
        address cheatcode = address(vm);
        bool ok;
        assembly {
            ok := call(gas(), cheatcode, 0, add(data, 32), size, 0, 0)
        }
        assert(ok == condition);
    }
}
