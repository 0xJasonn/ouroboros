// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface KontrolCheats {
    function freshUInt(uint8) external returns (uint256);
    function freshUInt(uint8, string calldata) external returns (uint256);
    function freshBool() external returns (uint256);
    function freshBytes(uint256) external returns (bytes memory);
    function freshAddress() external returns (address);
    function symbolicStorage(address) external;
}

interface Vm {
    function load(address, bytes32) external view returns (bytes32);
    function store(address, bytes32, bytes32) external;
}

/// Kontrol's `kevm` cheats, at the cheatcode address, as its cheatcode docs give them:
/// `freshUInt(n)` is below 2^(8n) for `0 < n <= 32`, `freshAddress()` is neither the test
/// contract's address nor the cheatcode address, and `symbolicStorage` makes an account's
/// storage unknown.
contract KevmCheatsTest {
    KontrolCheats internal constant kevm = KontrolCheats(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    Vm internal constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    address internal constant TARGET = address(0xBEEF);

    function check_a_fresh_uint_fits_its_bytes() public {
        assert(kevm.freshUInt(2) < 2 ** 16);
    }

    function check_a_fresh_uint_can_fill_its_bytes_fails() public {
        assert(kevm.freshUInt(2) < 2 ** 8);
    }

    function check_a_named_fresh_uint_fits_its_bytes() public {
        assert(kevm.freshUInt(1, "x") < 2 ** 8);
    }

    function check_a_fresh_uint_of_symbolic_bytes_fits(uint8 n) public {
        uint256 value = kevm.freshUInt(n);
        assert(0 < n && n <= 32);
        if (n < 32) assert(value < 2 ** (8 * uint256(n)));
    }

    function check_a_fresh_uint_of_symbolic_bytes_can_fill_them_fails(uint8 n) public {
        uint256 value = kevm.freshUInt(n);
        assert(value < 2 ** 8);
    }

    function check_a_fresh_uint_of_no_bytes_stuck() public {
        kevm.freshUInt(0);
    }

    function check_a_fresh_bool_is_a_bit() public {
        assert(kevm.freshBool() <= 1);
    }

    function check_a_fresh_bool_can_be_one_fails() public {
        assert(kevm.freshBool() == 0);
    }

    function check_a_fresh_address_is_neither_the_test_nor_the_cheats() public {
        address fresh = kevm.freshAddress();
        assert(fresh != address(this));
        assert(fresh != address(vm));
    }

    function check_a_fresh_address_can_be_another_fails() public {
        assert(kevm.freshAddress() != address(0x1234));
    }

    function check_fresh_bytes_have_their_size() public {
        assert(kevm.freshBytes(3).length == 3);
    }

    function check_fresh_bytes_can_hold_anything_fails() public {
        assert(kevm.freshBytes(3)[1] != 0x42);
    }

    function check_symbolic_storage_forgets_a_store_fails() public {
        vm.store(TARGET, bytes32(0), bytes32(uint256(7)));
        kevm.symbolicStorage(TARGET);
        assert(vm.load(TARGET, bytes32(0)) == bytes32(uint256(7)));
    }

    function check_symbolic_storage_again_starts_afresh_fails() public {
        kevm.symbolicStorage(TARGET);
        bytes32 before = vm.load(TARGET, bytes32(0));
        kevm.symbolicStorage(TARGET);
        assert(vm.load(TARGET, bytes32(0)) == before);
    }

    function check_symbolic_storage_reads_consistently() public {
        kevm.symbolicStorage(TARGET);
        assert(vm.load(TARGET, bytes32(0)) == vm.load(TARGET, bytes32(0)));
    }
}
