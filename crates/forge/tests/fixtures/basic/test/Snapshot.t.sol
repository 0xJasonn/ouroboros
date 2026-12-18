// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Cheats} from "./Cheats.sol";

/// Two slots, written only when asked.
contract Pair {
    uint256 public a;
    uint256 public b;
    mapping(uint256 => uint256) public map;

    function setA(uint256 x) external {
        a = x;
    }

    function setB(uint256 x) external {
        b = x;
    }

    function setMap(uint256 key, uint256 x) external {
        map[key] = x;
    }
}

/// Takes a snapshot in a call that then fails.
contract Taker is Cheats {
    function takeThenRevert() external {
        vm.snapshotState();
        revert();
    }
}

/// Takes a snapshot in a call of its own, which `isolate` runs as a transaction of its own.
contract IsolatedTaker is Cheats {
    function take() external returns (uint256) {
        return vm.snapshotState();
    }
}

/// Writes, then fails, which undoes the write.
contract Failer {
    uint256 internal y;

    function writeThenRevert() external {
        y = 1;
        revert();
    }
}

/// Reverts to a snapshot one frame below the test.
contract Reverter is Cheats {
    function revertTo(uint256 id) external {
        vm.revertToState(id);
    }
}

contract SnapshotTest is Cheats {
    Pair internal pair;
    uint256 internal x;
    uint256 internal setUpId;

    function setUp() public {
        pair = new Pair();
        x = 1;
        setUpId = vm.snapshotState();
        x = 2;
    }

    function tstore(uint256 value) internal {
        assembly {
            tstore(0, value)
        }
    }

    function tload() internal view returns (uint256 value) {
        assembly {
            value := tload(0)
        }
    }

    function check_ids_count_from_setup() public {
        assert(setUpId == 0);
        assert(vm.snapshotState() == 1);
        x = 3;
        assert(vm.snapshot() == 2);
    }

    // As in halmos, whose helpers prune a call that changed nothing by comparing the IDs.
    function check_an_equal_state_shares_its_id() public {
        uint256 id = vm.snapshotState();
        uint256 again = vm.snapshotState();
        x = 3;
        uint256 changed = vm.snapshotState();
        x = 2;
        uint256 back = vm.snapshotState();
        assert(again == id && changed != id && back == id);
    }

    function check_a_failed_call_leaves_the_id() public {
        Failer failer = new Failer();
        uint256 id = vm.snapshotState();
        try failer.writeThenRevert() {} catch {}
        uint256 failed = vm.snapshotState();
        pair.setA(1);
        uint256 written = vm.snapshotState();
        assert(failed == id && written != id);
    }

    /// The read warms a slot, which the IDs leave out, as halmos's do.
    function check_a_read_shares_the_id() public {
        uint256 id = vm.snapshotState();
        pair.a();
        uint256 read = vm.snapshotState();
        assert(read == id);
    }

    /// A revert to a shared ID restores its newest take: the nonce the failed call, isolated,
    /// moved, which names the next contract.
    function check_a_shared_id_restores_its_newest_take() public {
        Failer failer = new Failer();
        uint256 id = vm.snapshotState();
        try failer.writeThenRevert() {} catch {}
        uint256 failed = vm.snapshotState();
        Pair first = new Pair();
        bool reverted = vm.revertToState(id);
        Pair second = new Pair();
        assert(failed == id && reverted && address(second) == address(first));
    }

    function check_a_shared_id_stays_until_each_take_is_deleted() public {
        uint256 id = vm.snapshotState();
        uint256 again = vm.snapshotState();
        bool deleted = vm.deleteStateSnapshot(id);
        x = 3;
        bool reverted = vm.revertToStateAndDelete(id);
        uint256 restored = x;
        bool gone = !vm.revertToState(id);
        assert(again == id && deleted && reverted && restored == 2 && gone);
    }

    function check_revert_restores_state(uint256 v) public {
        pair.setA(v);
        vm.deal(address(pair), 7);
        vm.warp(100);
        vm.roll(50);
        tstore(1);
        uint256 id = vm.snapshotState();
        unchecked {
            pair.setA(v + 1);
        }
        vm.deal(address(pair), 9);
        vm.warp(200);
        vm.roll(60);
        tstore(2);
        assert(vm.revertToState(id));
        assert(pair.a() == v);
        assert(address(pair).balance == 7);
        assert(block.timestamp == 100);
        assert(block.number == 50);
        assert(tload() == 1);
    }

    function check_revert_removes_new_accounts() public {
        uint256 id = vm.snapshotState();
        Pair fresh = new Pair();
        assert(address(fresh).code.length > 0);
        assert(vm.revertToState(id));
        assert(address(fresh).code.length == 0);
    }

    function check_revert_to_the_setup_snapshot() public {
        assert(x == 2);
        assert(vm.revertToState(setUpId));
        assert(x == 1);
    }

    function check_revert_twice_then_delete() public {
        uint256 id = vm.snapshotState();
        x = 3;
        assert(vm.revertToState(id));
        assert(x == 2);
        x = 4;
        assert(vm.revertToStateAndDelete(id));
        assert(x == 2);
        x = 5;
        assert(!vm.revertToState(id));
        assert(x == 5);
    }

    function check_unknown_and_deleted_ids() public {
        assert(!vm.revertToState(99));
        assert(!vm.revertToState(type(uint256).max));
        assert(!vm.deleteStateSnapshot(type(uint256).max));
        uint256 id = vm.snapshotState();
        assert(vm.deleteStateSnapshot(id));
        assert(!vm.deleteStateSnapshot(id));
        assert(!vm.revertToState(id));
        uint256 other = vm.snapshotState();
        vm.deleteStateSnapshots();
        assert(!vm.revertToState(other));
        assert(!vm.revertToState(setUpId));
    }

    function check_deprecated_names() public {
        uint256 id = vm.snapshot();
        x = 5;
        assert(vm.revertTo(id));
        assert(x == 2);
        x = 6;
        assert(vm.revertToAndDelete(id));
        assert(x == 2);
        assert(!vm.deleteSnapshot(id));
        uint256 other = vm.snapshot();
        assert(vm.deleteSnapshot(other));
        uint256 last = vm.snapshot();
        vm.deleteSnapshots();
        assert(!vm.revertTo(last));
    }

    function check_ids_go_on_after_a_revert() public {
        assert(vm.snapshotState() == 1);
        assert(vm.revertToState(setUpId));
        // The state setUp's snapshot holds.
        assert(vm.snapshotState() == setUpId);
        x = 3;
        assert(vm.snapshotState() == 2);
    }

    function check_newer_snapshots_stay() public {
        uint256 older = vm.snapshotState();
        x = 7;
        uint256 newer = vm.snapshotState();
        x = 8;
        assert(vm.revertToState(older));
        assert(x == 2);
        assert(vm.revertToState(newer));
        assert(x == 7);
    }

    function check_a_snapshot_in_a_failed_call_stays() public {
        Taker taker = new Taker();
        x = 9;
        try taker.takeThenRevert() {} catch {}
        x = 10;
        assert(vm.snapshotState() == 2);
        x = 11;
        assert(vm.revertToState(1));
        assert(x == 9);
    }

    /// The snapshot holds the isolated call's transient storage, where the test's was empty,
    /// so the test's `tstore` is gone after the revert and the assertion fails.
    function check_a_revert_into_an_isolated_call_takes_its_transient_storage() public {
        IsolatedTaker taker = new IsolatedTaker();
        tstore(1);
        uint256 id = taker.take();
        assert(vm.revertToState(id));
        assert(tload() == 1);
    }

    function check_fails_after_a_revert(uint256 v) public {
        pair.setA(v);
        uint256 id = vm.snapshotState();
        pair.setA(0);
        assert(vm.revertToState(id));
        assert(pair.a() != 42);
    }

    /// The revert puts the `failed` slot back to 0, yet forge fails the test.
    function check_a_failure_before_a_revert_stays(uint256 v) public {
        uint256 id = vm.snapshotState();
        if (v == 7) {
            vm.store(address(vm), bytes32("failed"), bytes32(uint256(1)));
        }
        assert(vm.revertToState(id));
        if (vm.load(address(vm), bytes32("failed")) != 0) {
            revert();
        }
    }

    function check_symbolic_storage_read_again_after_a_revert() public {
        svm.enableSymbolicStorage(address(pair));
        uint256 id = vm.snapshotState();
        uint256 first = pair.b();
        assert(vm.revertToState(id));
        uint256 second = pair.b();
        if (first != second) {
            revert();
        }
        assert(second != 42);
    }

    /// Fails only if the replay numbers, keeps and restores snapshots as the engine does.
    function check_the_replay_follows_snapshots(uint256 v) public {
        Taker taker = new Taker();
        try taker.takeThenRevert() {} catch {}
        vm.deal(address(pair), 3);
        vm.warp(100);
        // Each step the replay could get wrong reverts, rather than failing as the test does.
        if (!vm.revertToState(setUpId)) revert();
        x = 3;
        uint256 id = vm.snapshotState();
        vm.deal(address(pair), 4);
        vm.warp(200);
        if (!vm.revertToStateAndDelete(id)) revert();
        if (vm.revertToState(id)) revert();
        // Taken one frame deeper, in the call that failed.
        if (!vm.revertToState(1)) revert();
        vm.deal(address(pair), 5);
        assert(id != 2 || block.timestamp != 1 || address(pair).balance != 5 || v != 3);
    }

    /// Fails only if the replay gives a take of an equal state the engine's shared ID, and
    /// restores its newest take.
    function check_the_replay_follows_shared_ids(uint256 v) public {
        Failer failer = new Failer();
        uint256 id = vm.snapshotState();
        try failer.writeThenRevert() {} catch {}
        if (vm.snapshotState() != id) revert();
        Pair first = new Pair();
        if (!vm.revertToState(id)) revert();
        if (address(new Pair()) != address(first)) revert();
        // Each take holds the ID: one delete leaves it.
        if (!vm.deleteStateSnapshot(id)) revert();
        if (!vm.revertToState(id)) revert();
        assert(v != 6);
    }

    /// Fails in the test frame after a revert to setUp's snapshot, so the replay's revert of
    /// that frame runs over setUp's journal.
    function check_fails_after_reverting_to_setup(uint256 v) public {
        x = 3;
        if (!vm.revertToState(setUpId)) revert();
        assert(x != 1 || v != 4);
    }

    /// Symbolic storage enabled after a snapshot is gone once the test reverts to it.
    function check_a_revert_undoes_symbolic_storage() public {
        uint256 id = vm.snapshotState();
        svm.enableSymbolicStorage(address(pair));
        if (pair.b() != 42) {
            revert();
        }
        assert(vm.revertToState(id));
        assert(pair.b() != 0);
    }

    function check_a_revert_in_a_nested_call_is_stuck() public {
        Reverter reverter = new Reverter();
        uint256 id = vm.snapshotState();
        reverter.revertTo(id);
    }

    function check_gas_snapshots_are_unsupported() public {
        vm.startSnapshotGas("a");
    }

    function check_storage_snapshots_follow_writes(uint256 v) public {
        uint256 empty = svm.snapshotStorage(address(pair));
        pair.setA(v);
        uint256 once = svm.snapshotStorage(address(pair));
        pair.setA(v);
        uint256 twice = svm.snapshotStorage(address(pair));
        assert(empty != once);
        assert(once == twice);
        assert(svm.snapshotStorage(address(0xdead)) == empty);
    }

    function check_storage_snapshots_differ_by_slots(uint256 v, uint256 w) public {
        pair.setA(v);
        Pair other = new Pair();
        other.setA(v);
        other.setB(w);
        assert(svm.snapshotStorage(address(pair)) != svm.snapshotStorage(address(other)));
    }

    function check_storage_snapshots_differ_by_value(uint256 v) public {
        pair.setA(5);
        uint256 before = svm.snapshotStorage(address(pair));
        pair.setA(v);
        assert(before != svm.snapshotStorage(address(pair)));
    }

    function check_a_storage_snapshot_with_a_symbolic_key_is_stuck(uint256 key) public {
        pair.setMap(key, 1);
        svm.snapshotStorage(address(pair));
    }
}
