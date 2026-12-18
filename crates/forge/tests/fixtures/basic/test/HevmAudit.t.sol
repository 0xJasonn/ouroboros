// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Two mappings read at one key.
contract TwoMaps {
    mapping(uint256 => uint256) internal m;
    mapping(uint256 => uint256) internal n;

    function f(uint256 x) external view {
        assert(!(m[x] == 3 && n[x] == 4));
    }
}

contract Ledger {
    mapping(address => uint256) public balanceOf;
}

/// Bugs reported against hevm (argotorg/hevm), each as a test of the same shape.
contract HevmAuditTest is Cheats {
    TwoMaps internal maps;
    Ledger internal ledger;

    function setUp() public {
        maps = new TwoMaps();
        ledger = new Ledger();
    }

    // PASS (#1188): a hash reads its length's bytes only, so what lies past them can't change it
    function check_a_hash_ignores_the_bytes_past_its_length(bytes32 x, bytes32 y, bytes32 z)
        public
        pure
    {
        bytes32 first;
        bytes32 second;
        assembly {
            let p := mload(0x40)
            mstore(p, x)
            mstore(add(p, 0x20), y)
            mstore(add(p, 0x40), x)
            mstore(add(p, 0x60), z)
            first := keccak256(p, 0x20)
            second := keccak256(add(p, 0x40), 0x20)
        }
        assert(first == second);
    }

    // PASS (#1188): a symbolic length equal to 32 hashes as 32 does
    function check_a_symbolic_length_hashes_as_its_value(bytes32 x, bytes32 y, uint256 length)
        public
        pure
    {
        if (length != 32) return;
        bytes32 first;
        bytes32 second;
        assembly {
            let p := mload(0x40)
            mstore(p, x)
            mstore(add(p, 0x20), y)
            first := keccak256(p, length)
            second := keccak256(p, 0x20)
        }
        assert(first == second);
    }

    // PASS (#1160): a copy from within 32 bytes of 2^256 reads zeros, not the buffer's start
    function check_a_calldatacopy_near_2_256_reads_zeros(uint256 offset) public pure {
        uint256 word;
        assembly {
            calldatacopy(0, offset, 32)
            word := mload(0)
        }
        assert(offset <= type(uint256).max - 32 || word == 0);
    }

    // PASS (#1160)
    function check_a_codecopy_near_2_256_reads_zeros(uint256 offset) public pure {
        uint256 word;
        assembly {
            codecopy(0, offset, 32)
            word := mload(0)
        }
        assert(offset <= type(uint256).max - 32 || word == 0);
    }

    // PASS (#1160)
    function check_an_extcodecopy_near_2_256_reads_zeros(uint256 offset) public view {
        uint256 word;
        assembly {
            extcodecopy(address(), 0, offset, 32)
            word := mload(0)
        }
        assert(offset <= type(uint256).max - 32 || word == 0);
    }

    // FAIL (#1125): signed(max(1, x) - 1) is negative for x > 2^255
    function check_a_signed_compare_of_an_unsigned_max(uint256 x) public pure {
        uint256 larger = x > 1 ? x : 1;
        bool negative;
        assembly {
            negative := slt(sub(larger, 1), 0)
        }
        assert(!negative);
    }

    // PASS (#1177): no code lives at a precompile, 0x0a to 0x11 and 0x100 among them
    function check_code_is_never_at_a_precompile(address a) public view {
        if (a.code.length == 0) return;
        assert(uint160(a) > 0x11 && uint160(a) != 0x100);
    }

    // FAIL (#1183): the counterexample holds the second argument as the calldata does
    /// @custom:halmos --array-lengths a=1,b=2
    function check_two_byte_strings(bytes calldata a, bytes calldata b) public pure {
        assert(!(a.length == 1 && b.length == 2 && b[0] == 0x11 && b[1] == 0x22));
    }

    // FAIL (#1184): the counterexample's storage holds both maps' values
    function check_two_maps_at_one_key(uint256 x) public {
        svm.enableSymbolicStorage(address(maps));
        maps.f(x);
    }

    // PASS (#1152): seven calls to one contract are no loop
    function check_seven_calls_to_one_contract(uint256 wad) public view {
        if (wad >= 10) return;
        address holder = address(0xdead);
        uint256 sum = wad;
        sum += ledger.balanceOf(holder);
        sum += ledger.balanceOf(holder);
        sum += ledger.balanceOf(holder);
        sum += ledger.balanceOf(holder);
        sum += ledger.balanceOf(holder);
        sum += ledger.balanceOf(holder);
        sum += ledger.balanceOf(holder);
        assert(sum >= wad);
    }

    // PASS (#1280): initcode that ends inside a PUSH over symbolic bytes deploys empty code
    function check_initcode_ending_in_a_push_deploys(bytes16 x) public {
        bytes memory init = abi.encodePacked(hex"7f", x);
        address made;
        assembly {
            made := create(0, add(init, 32), mload(init))
        }
        assert(made != address(0) && made.code.length == 0);
    }
}
