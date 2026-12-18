// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

struct RecordedLog {
    bytes32[] topics;
    bytes data;
    address emitter;
}

interface RecordsVm {
    function recordLogs() external;
    function getRecordedLogs() external returns (RecordedLog[] memory);
    function getRecordedLogsJson() external returns (string memory);
    function record() external;
    function stopRecord() external;
    function accesses(address target) external returns (bytes32[] memory reads, bytes32[] memory writes);
    function assume(bool condition) external pure;
}

contract LogEmitter {
    event Helper(uint256 indexed topic, uint256 value);

    function ok(uint256 topic, uint256 value) external {
        emit Helper(topic, value);
    }

    function fail(uint256 topic, uint256 value) external {
        emit Helper(topic, value);
        revert();
    }
}

contract StoreThenRevert {
    function run(bytes32 slot, bytes32 value) external {
        assembly {
            sstore(slot, value)
        }
        revert();
    }
}

/// `recordLogs` and `record`, as forge 1.9 keeps them: a reverted call takes back the logs it
/// recorded, no revert undoes the accesses, and an `SSTORE` counts as a read and a write.
/// Checked against concrete forge with `test_` copies: every test passes.
contract RecordsTest {
    RecordsVm internal constant vm = RecordsVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event Local(uint256 indexed topic, uint256 value);

    LogEmitter internal emitter = new LogEmitter();
    bytes32 internal sink;

    function check_a_reverted_calls_logs_are_taken_back(uint256 topic, uint256 value) public {
        vm.recordLogs();
        emit Local(topic, value);
        emitter.ok(topic, value);
        try emitter.fail(topic, value) {} catch {}
        RecordedLog[] memory logs = vm.getRecordedLogs();
        assert(logs.length == 2);
        assert(logs[0].topics.length == 2 && logs[0].topics[0] == Local.selector);
        assert(uint256(logs[0].topics[1]) == topic && logs[0].emitter == address(this));
        assert(abi.decode(logs[0].data, (uint256)) == value);
        assert(logs[1].emitter == address(emitter) && logs[1].topics[0] == LogEmitter.Helper.selector);
        assert(vm.getRecordedLogs().length == 0);
    }

    function check_getting_logs_starts_recording(uint256 value) public {
        assert(vm.getRecordedLogs().length == 0);
        emit Local(1, value);
        RecordedLog[] memory logs = vm.getRecordedLogs();
        assert(logs.length == 1 && abi.decode(logs[0].data, (uint256)) == value);
    }

    function check_logs_as_json() public {
        vm.recordLogs();
        emit Local(7, 9);
        string memory json = vm.getRecordedLogsJson();
        assert(keccak256(bytes(json)) == keccak256(bytes(EXPECTED_JSON)));
        assert(vm.getRecordedLogs().length == 0);
    }

    /// A symbolic topic's digits are expressions of it: the JSON keeps its length, and the
    /// topic's last digit, at 147, is its low nibble's.
    function check_symbolic_logs_as_json(uint256 topic) public {
        vm.recordLogs();
        emit Local(topic, 9);
        bytes memory json = bytes(vm.getRecordedLogsJson());
        assert(json.length == bytes(EXPECTED_JSON).length);
        uint8 nibble = uint8(topic % 16);
        assert(uint8(json[147]) == (nibble < 10 ? 48 + nibble : 87 + nibble));
    }

    function check_a_store_is_a_read_and_a_write(bytes32 slot, bytes32 value) public {
        vm.record();
        bytes32 loaded;
        assembly {
            sstore(slot, value)
            loaded := sload(slot)
        }
        (bytes32[] memory reads, bytes32[] memory writes) = vm.accesses(address(this));
        assert(loaded == value);
        assert(reads.length == 2 && reads[0] == slot && reads[1] == slot);
        assert(writes.length == 1 && writes[0] == slot);
    }

    function check_a_reverted_store_stays_recorded(bytes32 slot, bytes32 value) public {
        StoreThenRevert target = new StoreThenRevert();
        vm.record();
        (bool ok,) = address(target).call(abi.encodeCall(target.run, (slot, value)));
        (bytes32[] memory reads, bytes32[] memory writes) = vm.accesses(address(target));
        assert(!ok && reads.length == 1 && writes.length == 1 && writes[0] == slot);
    }

    function check_stopping_keeps_what_was_recorded(bytes32 slot) public {
        vm.record();
        bytes32 loaded;
        assembly {
            loaded := sload(slot)
        }
        vm.stopRecord();
        assembly {
            loaded := add(loaded, sload(slot))
        }
        sink = loaded;
        (bytes32[] memory reads,) = vm.accesses(address(this));
        assert(reads.length == 1);
        vm.record();
        (reads,) = vm.accesses(address(this));
        assert(reads.length == 0);
    }

    function check_a_symbolic_target(address target, bytes32 slot) public {
        vm.assume(target == address(this) || target == address(0xBEEF));
        vm.record();
        bytes32 loaded;
        assembly {
            loaded := sload(slot)
        }
        (bytes32[] memory reads,) = vm.accesses(target);
        sink = loaded;
        assert(reads.length == (target == address(this) ? 1 : 0));
    }

    function check_a_reverted_log_is_taken_back(uint256 value) public {
        vm.recordLogs();
        try emitter.fail(1, value) {} catch {}
        assert(vm.getRecordedLogs().length == 0);
    }

    string internal constant EXPECTED_JSON =
        '[{"topics":["0x2c4833e28897747d606d74f832968d75f1bc5c47417e21482d88dead981ef25c","0x0000000000000000000000000000000000000000000000000000000000000007"],"data":"0x0000000000000000000000000000000000000000000000000000000000000009","emitter":"0x7FA9385bE102ac3EAc297483Dd6233D62b3e1496"}]';
}
