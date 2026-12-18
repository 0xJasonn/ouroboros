// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// What `vm.etch` refuses: a precompile of the fork as its target, and code that starts as
/// an EIP-7702 delegation but isn't one. Checked against forge 1.8 with `test_` copies of
/// these functions.
contract EtchTest is Cheats {
    address internal constant BOB = address(0xB0B);

    function etch(address target, bytes memory code) internal returns (bool ok, bytes memory data) {
        (ok, data) = address(vm).call(abi.encodeWithSignature("etch(address,bytes)", target, code));
    }

    function refused(address target, bytes memory code, string memory message) internal {
        (bool ok, bytes memory data) = etch(target, code);
        assert(!ok);
        assert(keccak256(data) == keccak256(abi.encodeWithSignature("CheatcodeError(string)", message)));
    }

    /// PASS
    function check_etch_refuses_what_forge_refuses() public {
        refused(
            address(1), hex"00", "vm.etch: cannot use precompile 0x0000000000000000000000000000000000000001 as an argument"
        );
        refused(
            address(0x0a),
            hex"00",
            "vm.etch: cannot use precompile 0x000000000000000000000000000000000000000A as an argument"
        );
        refused(
            address(0x100),
            hex"00",
            "vm.etch: cannot use precompile 0x0000000000000000000000000000000000000100 as an argument"
        );
        refused(BOB, hex"ef01", "vm.etch: failed to create bytecode: Eip7702 is not 23 bytes long");
        refused(
            BOB,
            abi.encodePacked(hex"ef0100", address(1), hex"00"),
            "vm.etch: failed to create bytecode: Eip7702 is not 23 bytes long"
        );
        refused(
            BOB,
            abi.encodePacked(hex"ef0101", address(1)),
            "vm.etch: failed to create bytecode: Unsupported Eip7702 version."
        );
        (bool ok,) = etch(BOB, hex"ef00");
        assert(ok);
        (ok,) = etch(address(0x12), abi.encodePacked(hex"ef0100", address(1)));
        assert(ok);
    }

    /// PASS: `vm.store` refuses a precompile too, with the same message (forge 1.9.0, with a
    /// `test_` copy).
    function check_store_refuses_a_precompile() public {
        (bool ok, bytes memory data) = address(vm).call(
            abi.encodeWithSignature("store(address,bytes32,bytes32)", address(1), bytes32(0), bytes32(uint256(1)))
        );
        assert(!ok);
        assert(
            keccak256(data)
                == keccak256(
                    abi.encodeWithSignature(
                        "CheatcodeError(string)",
                        "vm.store: cannot use precompile 0x0000000000000000000000000000000000000001 as an argument"
                    )
                )
        );
    }

    /// FAIL for newer = true, which the replay reproduces only if it refuses that code too.
    function check_a_delegation_of_any_version_is_etched(bool newer) public {
        bytes memory code = newer ? abi.encodePacked(hex"ef0101", address(1)) : abi.encodePacked(hex"ef0100", address(1));
        (bool ok,) = etch(BOB, code);
        assert(ok);
    }
}
