// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Storage with a slot its constructor writes and one it doesn't.
contract Box {
    uint256 public preset = 5;
    uint256 public fresh;
}

/// Reads or writes slot 0 in a call that reverts, which shows what it read.
contract Reader {
    uint256 public value;

    error Seen(uint256 value);

    function readThenRevert() external view {
        revert Seen(value);
    }

    function writeThenRevert(uint256 x) external {
        value = x;
        revert();
    }
}

/// Reads slot 0 of whichever account runs it.
contract Peek {
    function peek() external view returns (uint256 value) {
        assembly {
            value := sload(0)
        }
    }
}

/// Runs `Peek` on its own storage.
contract Proxy {
    function peekVia(address peek) external returns (uint256) {
        (bool ok, bytes memory data) = peek.delegatecall(abi.encodeCall(Peek.peek, ()));
        require(ok);
        return abi.decode(data, (uint256));
    }
}

/// Makes `target`'s storage symbolic, then reverts.
contract Enabler is Cheats {
    function enableThenRevert(address target) external {
        svm.enableSymbolicStorage(target);
        revert();
    }
}

contract SymbolicStorageTest is Cheats {
    uint256 kept;
    uint256 fresh;
    uint256[] list;

    function setUp() public {
        kept = 7;
        svm.enableSymbolicStorage(address(this));
        // A second time changes nothing.
        svm.enableSymbolicStorage(address(this));
    }

    /// The array's length is any value, so it needn't start empty.
    function check_list_starts_empty() public view {
        assert(list.length == 0);
    }

    /// A slot written before the enable keeps its value; one that wasn't is any value.
    function check_kept_slot_keeps_its_value() public view {
        assert(kept != 7 || fresh == 0);
    }

    function check_kept_slot_passes() public view {
        assert(kept == 7);
    }

    /// A contract created in the test itself: its constructor's write stays, the rest
    /// is any value, read with `vm.load` here.
    function check_new_contract() public {
        Box box = new Box();
        svm.enableSymbolicStorage(address(box));
        assert(box.preset() != 5 || uint256(vm.load(address(box), bytes32(uint256(1)))) == 0);
    }

    /// A read in a call that reverts and a read after it see the same value.
    function check_read_survives_revert() public {
        Reader reader = new Reader();
        svm.enableSymbolicStorage(address(reader));
        uint256 seen;
        try reader.readThenRevert() {}
        catch (bytes memory data) {
            assembly {
                seen := mload(add(data, 36))
            }
        }
        assert(seen == reader.value());
    }

    function check_read_after_revert_is_any_value() public {
        Reader reader = new Reader();
        svm.enableSymbolicStorage(address(reader));
        try reader.readThenRevert() {} catch {}
        assert(reader.value() == 0);
    }

    /// A reverted write leaves the slot's symbolic value.
    function check_write_reverts_to_any_value(uint256 x) public {
        Reader reader = new Reader();
        svm.enableSymbolicStorage(address(reader));
        try reader.writeThenRevert(x) {} catch {}
        assert(reader.value() == 0);
    }

    /// `DELEGATECALL`'s callee reads its caller's storage.
    function check_delegatecall_reads_the_callers_storage() public {
        Proxy proxy = new Proxy();
        Peek peek = new Peek();
        svm.enableSymbolicStorage(address(proxy));
        assert(proxy.peekVia(address(peek)) == 0);
    }

    /// The engine can't undo an enable in a call that fails.
    function check_enable_in_a_reverted_call() public {
        Reader reader = new Reader();
        Enabler enabler = new Enabler();
        try enabler.enableThenRevert(address(reader)) {} catch {}
        assert(reader.value() == 0);
    }

    /// The same, failing whatever storage holds, for the replay to tell apart.
    function check_enable_in_a_reverted_call_fails() public {
        Reader reader = new Reader();
        Enabler enabler = new Enabler();
        try enabler.enableThenRevert(address(reader)) {} catch {}
        assert(false);
    }
}
