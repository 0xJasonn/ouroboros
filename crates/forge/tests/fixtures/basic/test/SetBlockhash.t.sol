// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface SetBlockhashVm {
    function setBlockhash(uint256 blockNumber, bytes32 blockHash) external;
    function roll(uint256) external;
}

/// `setBlockhash`, checked against forge 1.8.6 at Osaka with isolation on and off.
contract SetBlockhashTest {
    SetBlockhashVm internal constant vm =
        SetBlockhashVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant HISTORY = 0x0000F90827F1C53a10cb7A02335B175320002935;

    function setUp() public {
        vm.roll(1000);
    }

    function history(uint256 n) internal view returns (bytes32 h) {
        (bool ok, bytes memory out) = HISTORY.staticcall(abi.encode(n));
        require(ok, "history call failed");
        h = abi.decode(out, (bytes32));
    }

    function check_a_set_hash_is_read() public {
        vm.setBlockhash(990, bytes32(uint256(7)));
        assert(blockhash(990) == bytes32(uint256(7)));
    }

    function check_an_unset_hash_is_the_default() public view {
        assert(blockhash(990) == keccak256(bytes("990")));
    }

    function check_the_current_block_reads_zero() public {
        vm.setBlockhash(1000, bytes32(uint256(7)));
        assert(blockhash(1000) == 0);
    }

    // REVERT: forge rejects a later block.
    function check_a_later_block_is_rejected() public {
        vm.setBlockhash(1001, bytes32(uint256(7)));
    }

    // REVERT
    function check_a_number_past_64_bits_is_rejected() public {
        vm.setBlockhash(2 ** 64, bytes32(uint256(7)));
    }

    function check_a_block_too_old_reads_zero() public {
        vm.setBlockhash(700, bytes32(uint256(7)));
        assert(blockhash(700) == 0);
    }

    function check_the_history_contract_gets_it() public {
        vm.setBlockhash(990, bytes32(uint256(7)));
        assert(history(990) == bytes32(uint256(7)));
    }

    function check_the_history_window_is_longer() public {
        vm.setBlockhash(700, bytes32(uint256(7)));
        assert(history(700) == bytes32(uint256(7)));
    }

    function check_a_roll_keeps_it() public {
        vm.setBlockhash(990, bytes32(uint256(7)));
        vm.roll(1005);
        assert(blockhash(990) == bytes32(uint256(7)));
    }

    function check_a_roll_writes_it_to_the_history() public {
        vm.setBlockhash(1000, bytes32(uint256(7)));
        vm.roll(1005);
        assert(blockhash(1000) == bytes32(uint256(7)));
        assert(history(1000) == bytes32(uint256(7)));
    }

    function setThenRevert() external {
        vm.setBlockhash(990, bytes32(uint256(7)));
        revert("r");
    }

    function check_a_failed_frame_keeps_the_hash() public {
        try this.setThenRevert() {} catch {}
        assert(blockhash(990) == bytes32(uint256(7)));
    }

    function check_a_failed_frame_undoes_the_history() public {
        try this.setThenRevert() {} catch {}
        assert(history(990) == keccak256(bytes("990")));
    }

    function check_a_symbolic_hash(bytes32 hash) public {
        vm.setBlockhash(990, hash);
        assert(blockhash(990) == hash);
    }

    // FAIL when `hash` is 5.
    function check_a_symbolic_hash_decides_a_failure(bytes32 hash) public {
        vm.setBlockhash(990, hash);
        assert(blockhash(990) != bytes32(uint256(5)));
    }

    // FAIL when `hash` is 5.
    function check_the_history_holds_a_symbolic_hash(bytes32 hash) public {
        vm.setBlockhash(990, hash);
        assert(history(990) != bytes32(uint256(5)));
    }

    // FAIL when `hash` is 5.
    function check_a_roll_writes_a_symbolic_hash(bytes32 hash) public {
        vm.setBlockhash(1000, hash);
        vm.roll(1005);
        assert(history(1000) != bytes32(uint256(5)));
    }

    function check_a_symbolic_number_finds_it(uint256 number) public {
        vm.setBlockhash(990, bytes32(uint256(7)));
        if (number == 990) {
            assert(blockhash(number) == bytes32(uint256(7)));
        }
    }

    // FAIL when `number` is 990.
    function check_a_symbolic_number_decides_a_failure(uint256 number) public {
        vm.setBlockhash(990, bytes32(uint256(7)));
        require(number == 990 || number == 1001);
        assert(blockhash(number) != bytes32(uint256(7)));
    }
}

/// forge-config: default.isolate = false
contract SetBlockhashUnisolatedTest is SetBlockhashTest {}
