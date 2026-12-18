// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

interface ArbitraryRevertVm {
    function copyStorage(address from, address to) external;
}

/// Reads and writes any slot.
contract ArbWords {
    function readWord(uint256 key) external view returns (uint256 value) {
        assembly {
            value := sload(key)
        }
    }

    function writeWord(uint256 key, uint256 value) external {
        assembly {
            sstore(key, value)
        }
    }
}

/// Reads its own storage through a static self-call that delegates to `logic`.
contract ArbWordsProxy {
    address immutable logic;

    constructor(address logic_) {
        logic = logic_;
    }

    function readWord(uint256 key) external view returns (uint256 value) {
        (bool ok, bytes memory data) =
            address(this).staticcall(abi.encodeCall(this.readWordAsLogic, (key)));
        require(ok);
        value = abi.decode(data, (uint256));
    }

    function readWordAsLogic(uint256 key) external returns (uint256 value) {
        (bool ok, bytes memory data) = logic.delegatecall(abi.encodeCall(ArbWords.readWord, (key)));
        require(ok);
        value = abi.decode(data, (uint256));
    }
}

/// Arbitrary storage across reverts, as forge runs it: the marks, the values generated and the
/// slots `vm.store` set stay when a call reverts or `vm.revertToState` restores, while storage
/// itself rolls back. So a slot whose `vm.store` a revert dropped is still explicit and reads the
/// restored value, not the one a reverted read saw, and a slot with `overwrite` whose generated
/// value a revert dropped reads its value from before. The checks come from Foundry PR #18936
/// (`SymbolicRestoredStorage`), with its verdicts: each FAIL replays on the concrete interpreter.
contract ArbitraryRevertTest is Cheats {
    ArbWords words;
    ArbWords other;
    ArbWords overwritten;
    ArbWords source;
    ArbWords copy;
    ArbWords proxy;

    function setUp() public {
        words = new ArbWords();
        vm.setArbitraryStorage(address(words));
        other = new ArbWords();
        vm.setArbitraryStorage(address(other));
        overwritten = new ArbWords();
        overwritten.writeWord(5, 7);
        vm.setArbitraryStorage(address(overwritten), true);
        source = new ArbWords();
        source.writeWord(5, 7);
        vm.setArbitraryStorage(address(source));
        copy = new ArbWords();
        ArbitraryRevertVm(address(vm)).copyStorage(address(source), address(copy));
        copy.writeWord(5, 9);
        proxy = ArbWords(address(new ArbWordsProxy(address(new ArbWords()))));
        vm.setArbitraryStorage(address(proxy));
    }

    function readRevert(ArbWords target, uint256 key) external view {
        uint256 value = target.readWord(key);
        assembly {
            mstore(0, value)
            revert(0, 0x20)
        }
    }

    function readStoreRevert(ArbWords target, uint256 key) external {
        uint256 value = target.readWord(key);
        vm.store(address(target), bytes32(uint256(5)), bytes32(uint256(1)));
        assembly {
            mstore(0, value)
            revert(0, 0x20)
        }
    }

    function nestedReadStoreRevert(ArbWords target, uint256 key) external {
        uint256 value = seen(abi.encodeCall(this.readRevert, (target, key)));
        vm.store(address(target), bytes32(uint256(5)), bytes32(uint256(1)));
        assembly {
            mstore(0, value)
            revert(0, 0x20)
        }
    }

    function storeRevert(address target, uint256 slot) external {
        vm.store(target, bytes32(slot), bytes32(uint256(1)));
        revert();
    }

    function seen(bytes memory call) internal returns (uint256 value) {
        (bool ok, bytes memory data) = address(this).call(call);
        require(!ok);
        value = abi.decode(data, (uint256));
    }

    function check_constant_key_after_reverted_store(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.readStoreRevert, (words, key)));
        assert(key != 5 || value == words.readWord(5));
    }

    function check_delegatecall_after_reverted_store(uint256 key) public {
        vm.assume(key == 5);
        uint256 value = seen(abi.encodeCall(this.readStoreRevert, (proxy, key)));
        assert(value == proxy.readWord(5));
    }

    function check_two_reverted_calls(uint256 key) public {
        vm.assume(key == 5);
        uint256 value = seen(abi.encodeCall(this.readRevert, (words, key)));
        try this.storeRevert(address(words), 5) {} catch {}
        assert(value == words.readWord(5));
    }

    function check_nested_reverts(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.nestedReadStoreRevert, (words, key)));
        assert(key != 5 || value == words.readWord(5));
    }

    function check_read_after_snapshot_then_store(uint256 key) public {
        vm.assume(key == 5);
        uint256 id = vm.snapshotState();
        uint256 value = words.readWord(key);
        vm.revertToState(id);
        try this.storeRevert(address(words), 5) {} catch {}
        assert(value == words.readWord(5));
    }

    function check_live_read_and_store_before_revert_to_state(uint256 key) public {
        uint256 id = vm.snapshotState();
        uint256 value = words.readWord(key);
        vm.store(address(words), bytes32(uint256(5)), bytes32(uint256(1)));
        vm.revertToState(id);
        assert(key != 5 || value == words.readWord(5));
    }

    function check_symbolic_slot_store(uint256 key, uint256 slot) public {
        uint256 value = seen(abi.encodeCall(this.readRevert, (words, key)));
        try this.storeRevert(address(words), slot) {} catch {}
        assert(value == words.readWord(key));
    }

    function check_guarded_target_store(address target, uint256 key) public {
        vm.assume(target == address(words) || target == address(other));
        uint256 value = seen(abi.encodeCall(this.readRevert, (words, key)));
        try this.storeRevert(target, 5) {} catch {}
        assert(key != 5 || value == words.readWord(5));
    }

    function check_load_after_reverted_store(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.readRevert, (words, key)));
        try this.storeRevert(address(words), 5) {} catch {}
        assert(key != 5 || value == uint256(vm.load(address(words), bytes32(uint256(5)))));
    }

    function check_overwrite_after_reverted_read(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.readRevert, (overwritten, key)));
        assert(key != 5 || value == overwritten.readWord(5));
    }

    function check_copy_at_symbolic_key(uint256 key) public view {
        uint256 value = source.readWord(key);
        uint256 copied = copy.readWord(key);
        assert(key != 5 || value == copied);
    }

    function check_live_read_before_reverted_store(uint256 key) public {
        vm.assume(key == 5);
        uint256 value = words.readWord(key);
        try this.storeRevert(address(words), 5) {} catch {}
        assert(value == words.readWord(5));
    }

    function check_live_read_before_nested_reverts(uint256 key) public {
        uint256 value = words.readWord(key);
        try this.nestedReadStoreRevert(words, key) {} catch {}
        assert(key != 5 || value == words.readWord(5));
    }

    function check_read_before_snapshot(uint256 key) public {
        uint256 value = words.readWord(key);
        uint256 id = vm.snapshotState();
        vm.store(address(words), bytes32(uint256(5)), bytes32(uint256(1)));
        vm.revertToState(id);
        assert(key != 5 || value == words.readWord(5));
    }

    function check_reverted_store_other_account(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.readRevert, (words, key)));
        try this.storeRevert(address(other), 5) {} catch {}
        assert(key != 5 || value == words.readWord(5));
    }

    function check_overwrite_restores_set_up_value() public {
        seen(abi.encodeCall(this.readRevert, (overwritten, 5)));
        assert(overwritten.readWord(5) == 7);
    }

    function check_overwrite_zero_slot_after_reverted_read(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.readRevert, (overwritten, key)));
        assert(key != 6 || value == overwritten.readWord(6));
    }

    function check_reverted_reads_agree(uint256 key) public {
        uint256 value = seen(abi.encodeCall(this.readRevert, (words, key)));
        assert(key != 5 || value == seen(abi.encodeCall(this.readRevert, (words, 5))));
    }
}
