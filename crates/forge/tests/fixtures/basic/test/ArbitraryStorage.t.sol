// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

interface CopyVm {
    function copyStorage(address from, address to) external;
}

/// Two slots, written only when asked.
contract Cell {
    uint256 public a;
    uint256 public b;

    error Seen(uint256 value);

    function setA(uint256 x) external {
        a = x;
    }

    function setB(uint256 x) external {
        b = x;
    }

    function at(bytes32 slot) external view returns (uint256 value) {
        assembly {
            value := sload(slot)
        }
    }

    /// The gas one read of `slot` costs, with the two `GAS` around it. The read value goes to
    /// transient storage, which keeps the optimizer from dropping the read and makes this a
    /// plain call, not a `STATICCALL`, which forge's `isolate` would make everything cold for.
    function readCost(bytes32 slot) external returns (uint256 cost) {
        assembly {
            let before := gas()
            let value := sload(slot)
            cost := sub(before, gas())
            tstore(0, value)
        }
    }

    function readTwice() external view returns (uint256, uint256) {
        return (a, a);
    }

    /// Reads slot 0, then reverts with what it read.
    function readThenRevert() external view {
        revert Seen(a);
    }
}

/// Runs code it delegates to with its own storage.
contract CellProxy {
    address internal immutable implementation;

    constructor(address target) {
        implementation = target;
    }

    fallback() external {
        address target = implementation;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), target, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            if iszero(ok) { revert(0, returndatasize()) }
            return(0, returndatasize())
        }
    }
}

/// Reads a cell in a static call.
contract Viewer {
    function peek(Cell cell) external view returns (uint256) {
        return cell.a();
    }
}

/// The verdict comments are forge 1.8.5's for the same semantics, probed with its random
/// values: a FAIL here needs one generated value, which forge draws only by chance.
contract ArbitraryStorageTest is Cheats {
    Cell internal cell;
    Cell internal written;
    Cell internal preset;

    function setUp() public {
        cell = new Cell();
        written = new Cell();
        written.setA(5);
        written.setA(0);
        preset = new Cell();
        preset.setA(5);
    }

    function seen(bytes memory data) internal pure returns (uint256 value) {
        assembly {
            value := mload(add(data, 36))
        }
    }

    // PASS
    function check_reads_agree() public {
        vm.setArbitraryStorage(address(cell));
        uint256 x = cell.a();
        assert(cell.a() == x);
        (uint256 p, uint256 q) = cell.readTwice();
        assert(p == x && q == x);
        assert(vm.load(address(cell), bytes32(0)) == bytes32(x));
    }

    // FAIL: the generated value is 42
    function check_read_is_arbitrary() public {
        vm.setArbitraryStorage(address(cell));
        assert(cell.a() != 42);
    }

    // FAIL: vm.load generates too
    function check_vm_load_is_arbitrary() public {
        vm.setArbitraryStorage(address(cell));
        assert(vm.load(address(cell), bytes32(0)) != bytes32(uint256(43)));
    }

    // PASS
    function check_vm_load_then_read_agree() public {
        vm.setArbitraryStorage(address(cell));
        bytes32 loaded = vm.load(address(cell), bytes32(uint256(1)));
        assert(uint256(loaded) == cell.b());
    }

    // PASS
    function check_nonzero_is_kept() public {
        cell.setA(5);
        vm.setArbitraryStorage(address(cell));
        assert(cell.a() == 5);
    }

    // PASS: a nonzero from setUp is cold, and kept
    function check_a_cold_nonzero_is_kept() public {
        vm.setArbitraryStorage(address(preset));
        assert(preset.a() == 5);
    }

    // PASS: the slot is warm, so its zero is kept
    function check_zero_written_in_the_transaction_is_kept() public {
        cell.setA(5);
        cell.setA(0);
        vm.setArbitraryStorage(address(cell));
        assert(cell.a() == 0);
    }

    // FAIL: a zero from setUp, an earlier transaction, is cold
    function check_zero_from_set_up_is_arbitrary() public {
        vm.setArbitraryStorage(address(written));
        assert(written.a() != 44);
    }

    // PASS
    function check_a_read_before_the_mark_warms() public {
        assert(cell.b() == 0);
        vm.setArbitraryStorage(address(cell));
        assert(cell.b() == 0);
    }

    // PASS
    function check_vm_load_before_the_mark_warms() public {
        vm.load(address(cell), bytes32(uint256(1)));
        vm.setArbitraryStorage(address(cell));
        assert(cell.b() == 0);
    }

    // PASS
    function check_vm_store_before_the_mark_warms() public {
        vm.store(address(cell), bytes32(uint256(1)), bytes32(0));
        vm.setArbitraryStorage(address(cell));
        assert(cell.b() == 0);
    }

    // PASS
    function check_vm_store_after_the_mark_is_kept() public {
        vm.setArbitraryStorage(address(cell));
        vm.store(address(cell), bytes32(0), bytes32(0));
        assert(cell.a() == 0);
    }

    // FAIL: overwrite leaves a slot vm.store set, so it reads 9
    function check_overwrite_keeps_a_stored_slot() public {
        vm.setArbitraryStorage(address(cell), true);
        vm.store(address(cell), bytes32(0), bytes32(uint256(9)));
        assert(cell.a() != 9);
    }

    // PASS
    function check_a_zero_written_after_the_mark_is_kept() public {
        vm.setArbitraryStorage(address(cell));
        cell.setA(0);
        assert(cell.a() == 0);
    }

    // FAIL: x is 15, and the zero written over it stays, as the slot is warm
    function check_a_zero_written_over_a_generated_value_stays() public {
        vm.setArbitraryStorage(address(cell));
        uint256 x = cell.a();
        cell.setA(0);
        uint256 y = cell.a();
        assert(!(x == 15 && y == 0));
    }

    // FAIL: overwrite replaces the 5 with 6
    function check_overwrite_replaces_nonzero() public {
        cell.setA(5);
        vm.setArbitraryStorage(address(cell), true);
        assert(cell.a() != 6);
    }

    // PASS: overwrite generates once per slot
    function check_overwrite_generates_once() public {
        cell.setA(5);
        vm.setArbitraryStorage(address(cell), true);
        uint256 x = cell.a();
        assert(cell.a() == x);
    }

    // PASS: once a slot has its value, overwrite doesn't replace what is written later
    function check_overwrite_keeps_a_later_write() public {
        vm.setArbitraryStorage(address(cell), true);
        cell.a();
        cell.setA(7);
        assert(cell.a() == 7);
    }

    // FAIL: a second mark generates its own values, so they can differ
    function check_a_mark_with_overwrite_generates_again() public {
        vm.setArbitraryStorage(address(cell));
        uint256 first = cell.a();
        vm.setArbitraryStorage(address(cell), true);
        assert(cell.a() == first);
    }

    // PASS: a plain mark keeps the value the first generated, which is warm
    function check_a_plain_mark_keeps_a_warm_value() public {
        vm.setArbitraryStorage(address(cell));
        uint256 first = cell.a();
        vm.setArbitraryStorage(address(cell));
        assert(cell.a() == first);
    }

    // FAIL: a mark forgets the slots vm.store set
    function check_a_mark_forgets_stored_slots() public {
        vm.setArbitraryStorage(address(cell));
        vm.store(address(cell), bytes32(uint256(1)), bytes32(0));
        vm.setArbitraryStorage(address(cell), true);
        assert(cell.b() != 8);
    }

    // FAIL: the mark is on the storage's account, the proxy
    function check_a_proxy_mark_covers_its_storage() public {
        Cell implementation = new Cell();
        CellProxy proxy = new CellProxy(address(implementation));
        vm.setArbitraryStorage(address(proxy));
        assert(Cell(address(proxy)).a() != 11);
    }

    // PASS
    function check_an_implementation_mark_leaves_the_proxy() public {
        Cell implementation = new Cell();
        CellProxy proxy = new CellProxy(address(implementation));
        vm.setArbitraryStorage(address(implementation));
        assert(Cell(address(proxy)).a() == 0);
    }

    // FAIL: a static call generates and stores too
    function check_a_static_read_is_arbitrary() public {
        Viewer viewer = new Viewer();
        vm.setArbitraryStorage(address(cell));
        uint256 x = viewer.peek(cell);
        assert(cell.a() == x);
        assert(x != 12);
    }

    // PASS: a failed call undoes the store but not the value generated
    function check_a_failed_call_keeps_the_value() public {
        vm.setArbitraryStorage(address(cell));
        try cell.readThenRevert() {}
        catch (bytes memory data) {
            assert(cell.a() == seen(data));
        }
    }

    // PASS
    function check_an_account_that_doesnt_exist() public {
        vm.setArbitraryStorage(address(0xdeadbeef));
    }

    // FAIL: a symbolic slot generates too
    function check_a_symbolic_slot_is_arbitrary(bytes32 slot) public {
        vm.setArbitraryStorage(address(cell));
        assert(uint256(vm.load(address(cell), slot)) != 101);
    }

    // PASS: a slot read under another name has its value generated
    function check_a_symbolic_slot_keeps_its_generated_value(bytes32 slot) public {
        vm.setArbitraryStorage(address(preset), true);
        preset.at(slot);
        preset.setA(9);
        assert(slot != bytes32(0) || preset.a() == 9);
    }

    // FAIL: vm.load overwrites nothing, so the SLOAD after it generates
    function check_vm_load_generates_nothing_to_keep(bytes32 slot) public {
        vm.setArbitraryStorage(address(preset), true);
        vm.load(address(preset), slot);
        preset.setA(9);
        assert(slot != bytes32(0) || preset.a() == 9);
    }

    // PASS: vm.load generates only for a cold zero, even under overwrite
    function check_vm_load_doesnt_overwrite() public {
        vm.setArbitraryStorage(address(preset), true);
        assert(uint256(vm.load(address(preset), bytes32(0))) == 5);
    }

    // PASS: vm.store at a symbolic slot keeps that slot
    function check_a_store_at_a_symbolic_slot_keeps_it(bytes32 slot) public {
        vm.setArbitraryStorage(address(cell), true);
        vm.store(address(cell), slot, bytes32(uint256(7)));
        assert(slot != bytes32(0) || cell.a() == 7);
    }

    // FAIL: and leaves the other slots generating
    function check_a_store_at_a_symbolic_slot_leaves_the_others(bytes32 slot) public {
        vm.setArbitraryStorage(address(cell));
        vm.store(address(cell), slot, bytes32(uint256(7)));
        assert(cell.a() != 102);
    }

    // PASS: a slot written in the transaction is warm when read by another name; the read
    // comes before the comparison, which would make the slot concrete on its side
    function check_a_symbolic_read_of_a_warm_slot_keeps_it(bytes32 slot) public {
        vm.setArbitraryStorage(address(cell));
        cell.setA(0);
        uint256 x = uint256(vm.load(address(cell), slot));
        assert(slot != bytes32(0) || x == 0);
    }

    // PASS: a slot with a value generated by its number keeps a write when read by another
    // name
    function check_a_symbolic_read_after_a_generated_slot_keeps_it(bytes32 slot) public {
        vm.setArbitraryStorage(address(preset), true);
        preset.a();
        preset.setA(9);
        uint256 x = preset.at(slot);
        assert(slot != bytes32(0) || x == 9);
    }

    // PASS: a symbolic read before the mark warms its slot
    function check_a_symbolic_read_before_the_mark_warms_its_slot(bytes32 slot) public {
        vm.load(address(cell), slot);
        vm.setArbitraryStorage(address(cell));
        assert(slot != bytes32(0) || cell.a() == 0);
    }

    // FAIL: halmos's enableSymbolicStorage gives the stored value, which a mark may replace
    function check_symbolic_storage_under_a_mark() public {
        svm.enableSymbolicStorage(address(cell));
        vm.setArbitraryStorage(address(cell));
        uint256 x = cell.a();
        assert(cell.a() == x);
        assert(x != 13);
    }
}

/// A mark in setUp stays for the test, whose transaction finds the slots cold again.
contract ArbitraryStorageSetUpTest is Cheats {
    Cell internal cell;

    function setUp() public {
        cell = new Cell();
        vm.setArbitraryStorage(address(cell));
    }

    // FAIL: generated in the test's transaction
    function check_a_mark_in_set_up_stays() public {
        assert(cell.a() != 14);
    }
}

/// Marks a cell, with or without overwrite, and keeps what it reads.
contract ArbitraryMarker is Cheats {
    Cell internal immutable cell;
    uint256 public seen = 5;

    constructor(Cell target) {
        cell = target;
    }

    function mark() external {
        vm.setArbitraryStorage(address(cell));
    }

    function markOverwrite() external {
        vm.setArbitraryStorage(address(cell), true);
    }

    function poke() external {
        seen = cell.a();
    }
}

/// The marks are state, so a state after markOverwrite differs from one after mark, which
/// is explored first.
contract InvArbitraryTest is Cheats {
    Cell internal cell;
    ArbitraryMarker internal marker;

    function setUp() public {
        cell = new Cell();
        cell.setA(5);
        marker = new ArbitraryMarker(cell);
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(marker);
    }

    // FAIL: markOverwrite then poke
    function invariant_seen_is_five() public view {
        assert(marker.seen() == 5);
    }
}

/// forge 1.10.1 writes the values `setArbitraryStorage` draws or copies without warming the
/// slot, so the read that drew one pays for a cold slot, where 1.9.0 warmed it first. Each
/// test fails only where the replay pays for it: the engine's `GAS` is symbolic.
contract ArbitraryWarmthTest is Cheats {
    Cell internal cell;
    uint256 internal earlier;

    function setUp() public {
        cell = new Cell();
        earlier = vm.snapshotState();
    }

    // FAIL
    function check_a_generated_read_is_cold() public {
        vm.setArbitraryStorage(address(cell));
        assert(cell.readCost(bytes32(uint256(7))) < 2000);
    }

    // FAIL: a read of a copy writes the drawn value to the source too, which stays cold
    function check_a_copy_leaves_its_source_cold() public {
        Cell copy = new Cell();
        vm.setArbitraryStorage(address(cell));
        CopyVm(address(vm)).copyStorage(address(cell), address(copy));
        copy.a();
        assert(cell.readCost(bytes32(0)) < 2000);
    }

    // FAIL
    function check_a_copy_target_is_cold() public {
        Cell copy = new Cell();
        vm.setArbitraryStorage(address(cell));
        CopyVm(address(vm)).copyStorage(address(cell), address(copy));
        assert(copy.readCost(bytes32(0)) < 2000);
    }

    // FAIL: back in setUp's world, carried into this transaction
    function check_a_generated_read_after_a_revert_to_set_up_is_cold() public {
        vm.revertToState(earlier);
        vm.setArbitraryStorage(address(cell));
        assert(cell.readCost(bytes32(uint256(7))) < 2000);
    }
}

/// forge-config: default.isolate = false
contract ArbitraryWarmthUnisolatedTest is ArbitraryWarmthTest {}
