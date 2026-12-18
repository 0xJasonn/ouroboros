// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Raw storage writes whose slots alias, or don't, as real Keccak-256 decides.
contract AliasedSlots {
    uint256 public owner = 0xdead;
    mapping(uint256 => uint256) public m;

    function read(uint256 slot) external view returns (uint256 v) {
        assembly {
            v := sload(slot)
        }
    }

    /// `keccak256(1) + i`, as an old dynamic array whose length underflowed.
    function writeArray(uint256 i, uint256 v) external {
        assembly {
            mstore(0x00, 1)
            sstore(add(keccak256(0x00, 0x20), i), v)
        }
    }

    /// `keccak256(p) + i`.
    function writeArrayAt(uint256 p, uint256 i, uint256 v) external {
        assembly {
            mstore(0x00, p)
            sstore(add(keccak256(0x00, 0x20), i), v)
        }
    }

    /// Solady ERC721's ownership slot: the hash of `id` with its low four bytes replaced by
    /// the seed's, plus `2 * id`.
    function soladySlot(uint256 id) public pure returns (uint256 s) {
        assembly {
            mstore(0x00, id)
            mstore(0x1c, shl(192, 0x7d8825530a5a2e7a))
            s := add(id, add(id, keccak256(0x00, 0x20)))
        }
    }

    function writeSolady(uint256 id, uint256 v) external {
        uint256 s = soladySlot(id);
        assembly {
            sstore(s, v)
        }
    }

    function writeRaw(uint256 z, uint256 v) external {
        assembly {
            sstore(z, v)
        }
    }
}

contract StorageAliasTest is Cheats {
    AliasedSlots s;

    function setUp() public {
        s = new AliasedSlots();
        s.writeSolady(1, 0xbeef);
    }

    /// Fails: `i = -keccak256(1)` writes slot 0.
    function check_an_array_index_reaches_slot_zero(uint256 i, uint256 v) public {
        vm.assume(v != 0xdead);
        s.writeArray(i, v);
        assert(s.owner() == 0xdead);
    }

    /// Fails for every `p`: `i = -keccak256(p)`.
    function check_an_array_at_any_base_reaches_slot_zero(uint256 p, uint256 i, uint256 v) public {
        vm.assume(v != 0xdead);
        s.writeArrayAt(p, i, v);
        assert(s.owner() == 0xdead);
    }

    /// Fails: `z` can be `m[7]`'s slot, which anyone computes.
    function check_a_raw_slot_reaches_a_mapping_entry(uint256 z, uint256 v) public {
        vm.assume(v != 0);
        s.writeRaw(z, v);
        assert(s.m(7) == 0);
    }

    /// Passes: no other id has token 1's slot, short of a Keccak-256 preimage.
    function check_solady_ids_never_share_a_slot(uint256 id, uint256 v) public {
        vm.assume(id != 1);
        s.writeSolady(id, v);
        assert(s.read(s.soladySlot(1)) == 0xbeef);
    }
}
