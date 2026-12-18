// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface EtchSymbolicVm {
    function etch(address target, bytes calldata code) external;
    function store(address target, bytes32 slot, bytes32 value) external;
    function load(address target, bytes32 slot) external view returns (bytes32);
}

/// `vm.etch` with symbolic code or a symbolic address, as concrete forge 1.8.6 runs each value.
contract EtchSymbolicTest {
    EtchSymbolicVm internal constant vm =
        EtchSymbolicVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function check_symbolic_code_hashes_as_its_bytes(bytes32 a, bytes32 b) public {
        bytes memory code = abi.encodePacked(a, b);
        vm.etch(address(0x1337), code);
        assert(address(0x1337).codehash == keccak256(code));
        assert(address(0x1337).code.length == 64);
    }

    // FAIL when `b` is 5: the code is copied as it is.
    function check_symbolic_code_is_copied(bytes32 a, bytes32 b) public {
        vm.etch(address(0x1337), abi.encodePacked(a, b));
        bytes memory code = address(0x1337).code;
        bytes32 second;
        assembly {
            second := mload(add(code, 64))
        }
        assert(second != bytes32(uint256(5)));
    }

    // Only a version of zero is accepted: forge refuses the rest.
    function check_a_symbolic_delegation_version_is_checked(bytes1 version) public {
        vm.etch(address(0xD00D), abi.encodePacked(hex"ef01", version, address(0)));
        assert(version == 0);
    }

    // FAIL when `version` is 0.
    function check_a_zero_version_is_accepted(bytes1 version) public {
        vm.etch(address(0xD00D), abi.encodePacked(hex"ef01", version, address(0)));
        assert(version != 0);
    }

    // REVERT on every path: a delegation must be 23 bytes.
    function check_a_long_symbolic_delegation_is_refused(bytes1 tag) public {
        vm.etch(address(0xD00D), abi.encodePacked(hex"ef01", tag, address(0), hex"00"));
    }

    function check_a_symbolic_address_gets_the_code(address who) public {
        vm.etch(who, hex"6001");
        assert(who.code.length == 2);
    }

    // FAIL when `who` is 0x1234.
    function check_a_symbolic_address_may_be_any(address who) public {
        vm.etch(who, hex"6001");
        assert(address(0x1234).code.length == 0);
    }

    // FAIL when `who` is 0x1234: a later concrete address may be the same account.
    function check_a_stored_symbolic_address_may_be_any(address who) public {
        vm.store(who, 0, bytes32(uint256(1)));
        assert(vm.load(address(0x1234), 0) == 0);
    }
}
