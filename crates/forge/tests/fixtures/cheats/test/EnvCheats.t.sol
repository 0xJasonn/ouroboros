// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

interface EnvVm {
    struct AccessListItem {
        address target;
        bytes32[] storageKeys;
    }

    function accessList(AccessListItem[] calldata) external;
    function noAccessList() external;
    function blobhashes(bytes32[] calldata) external;
    function getBlobhashes() external view returns (bytes32[] memory);
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
}

/// Two slots, and other accounts' balances, to read cold or warm.
contract Slots {
    uint256 a = 1;
    uint256 b = 2;

    function sum() external view returns (uint256) {
        return a + b;
    }

    function balanceOf(address who) external view returns (uint256) {
        return who.balance;
    }
}

/// `BLOBHASH` from a callee.
contract Blobs {
    function at(uint256 index) external view returns (bytes32 hash) {
        assembly {
            hash := blobhash(index)
        }
    }
}

/// The access list and blob hash cheats, checked against forge 1.10.1's results and gas: no
/// call the test makes sees an access list, isolated or not, so the listed account and slot
/// are read cold. In their own file so that `CheatParityTest`'s gas stays as forge reports it.
contract EnvCheatsTest {
    EnvVm internal constant vm = EnvVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 internal constant SET_UP_HASH = bytes32(uint256(0xb10b));
    Slots internal slots;
    Blobs internal blobs;

    function setUp() public {
        slots = new Slots();
        blobs = new Blobs();
        bytes32[] memory hashes = new bytes32[](1);
        hashes[0] = SET_UP_HASH;
        vm.blobhashes(hashes);
    }

    function access_lists() internal {
        require(slots.sum() == 3, "no list");
        EnvVm.AccessListItem[] memory list = new EnvVm.AccessListItem[](3);
        bytes32[] memory keys = new bytes32[](1);
        list[0] = EnvVm.AccessListItem(address(slots), keys);
        // An account with no keys, and slots of an address that has no account.
        list[1] = EnvVm.AccessListItem(address(blobs), new bytes32[](0));
        bytes32[] memory nowhere = new bytes32[](2);
        nowhere[1] = bytes32(uint256(7));
        list[2] = EnvVm.AccessListItem(address(0xdead), nowhere);
        vm.accessList(list);
        require(slots.sum() == 3, "listed");
        require(slots.balanceOf(address(0xdead)) == 0, "listed account");
        require(blobs.at(0) == SET_UP_HASH, "listed callee");
        // Kept for every later call, until replaced with an empty one.
        require(slots.sum() == 3, "still listed");
        vm.noAccessList();
        require(slots.sum() == 3, "emptied");
        require(slots.balanceOf(address(0xdead)) == 0, "unlisted account");
        vm.noAccessList();
        require(slots.sum() == 3, "emptied twice");
    }

    function blob_hashes() internal {
        // `setUp`'s hashes carry over to the test.
        bytes32[] memory got = vm.getBlobhashes();
        require(got.length == 1 && got[0] == SET_UP_HASH, "from setUp");
        require(blobs.at(0) == SET_UP_HASH && blobs.at(1) == 0, "setUp's hash");
        uint256 snapshot = vm.snapshotState();
        bytes32[] memory hashes = new bytes32[](2);
        hashes[0] = bytes32(uint256(1));
        hashes[1] = keccak256("two");
        vm.blobhashes(hashes);
        require(blobs.at(0) == hashes[0] && blobs.at(1) == hashes[1], "set");
        require(blobs.at(2) == 0 && blobs.at(type(uint256).max) == 0, "past the end");
        bytes32 own;
        assembly {
            own := blobhash(1)
        }
        require(own == hashes[1], "in the test's frame");
        got = vm.getBlobhashes();
        require(got.length == 2 && got[0] == hashes[0] && got[1] == hashes[1], "get");
        // `revertToState` puts back the hashes the snapshot saw.
        require(vm.revertToState(snapshot), "reverted");
        got = vm.getBlobhashes();
        require(got.length == 1 && got[0] == SET_UP_HASH, "restored");
        require(blobs.at(0) == SET_UP_HASH, "restored read");
        vm.blobhashes(new bytes32[](0));
        require(vm.getBlobhashes().length == 0 && blobs.at(0) == 0, "none");
    }

    function test_access_lists() public {
        access_lists();
    }

    function check_access_lists() public {
        access_lists();
    }

    function test_blob_hashes() public {
        blob_hashes();
    }

    function check_blob_hashes() public {
        blob_hashes();
    }

    /// The engine reads a blob hash at a symbolic index: `assert`, as a failing `require` only
    /// drops the path it fails on.
    function check_blob_hash_at(uint256 index) public view {
        bytes32 expected = index == 0 ? SET_UP_HASH : bytes32(0);
        assert(blobs.at(index) == expected);
        bytes32 own;
        assembly {
            own := blobhash(index)
        }
        assert(own == expected);
    }
}
