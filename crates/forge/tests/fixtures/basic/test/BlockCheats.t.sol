// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Cheats} from "./Cheats.sol";

/// forge 1.8.5's block cheats at Osaka. The values and messages here were probed under
/// `forge test` with each `check_` renamed `test_`.
contract BlockCheatsTest is Cheats {
    address internal constant HISTORY = 0x0000F90827F1C53a10cb7A02335B175320002935;
    uint256 internal constant MAX64 = type(uint64).max;

    function error(string memory message) internal pure returns (bytes memory) {
        return abi.encodeWithSignature("CheatcodeError(string)", message);
    }

    function cheat(bytes memory data) internal returns (bool ok, bytes memory out) {
        (ok, out) = address(vm).call(data);
    }

    function slot(uint256 index) internal view returns (bytes32) {
        return vm.load(HISTORY, bytes32(index));
    }

    function check_coinbase(address who) public {
        vm.coinbase(who);
        assert(block.coinbase == who);
    }

    function check_the_default_chain_id() public view {
        assert(block.chainid == 31337);
    }

    function check_fee_up_to_64_bits(uint256 x) public {
        vm.assume(x <= MAX64);
        vm.fee(x);
        assert(block.basefee == x);
    }

    function check_fee_at_the_limits() public {
        vm.fee(MAX64);
        assert(block.basefee == MAX64);
        (bool ok, bytes memory out) = cheat(abi.encodeWithSignature("fee(uint256)", MAX64 + 1));
        assert(!ok);
        assert(keccak256(out) == keccak256(error("vm.fee: base fee must be less than 2^64")));
        assert(block.basefee == MAX64);
    }

    function check_a_symbolic_fee_reverts_past_64_bits(uint256 x) public {
        (bool ok,) = cheat(abi.encodeWithSignature("fee(uint256)", x));
        assert(ok == (x <= MAX64));
    }

    /// Fails: for an `x` past 64 bits the cheat reverts.
    function check_a_symbolic_fee_always_works(uint256 x) public {
        (bool ok,) = cheat(abi.encodeWithSignature("fee(uint256)", x));
        assert(ok);
    }

    function check_chain_id_at_the_limits(uint64 x) public {
        vm.chainId(x);
        assert(block.chainid == x);
        vm.chainId(MAX64);
        assert(block.chainid == MAX64);
        (bool ok, bytes memory out) = cheat(abi.encodeWithSignature("chainId(uint256)", MAX64 + 1));
        assert(!ok);
        assert(keccak256(out) == keccak256(error("vm.chainId: chain ID must be less than 2^64")));
    }

    function check_prevrandao(bytes32 r, uint256 s) public {
        vm.prevrandao(r);
        assert(block.prevrandao == uint256(r));
        vm.prevrandao(s);
        assert(block.prevrandao == s);
    }

    function check_difficulty_is_gone_at_osaka() public {
        (bool ok, bytes memory out) = cheat(abi.encodeWithSignature("difficulty(uint256)", 5));
        assert(!ok);
        assert(
            keccak256(out)
                == keccak256(
                    error(
                        "vm.difficulty: `difficulty` is not supported after the Paris hard fork, use `prevrandao` instead; see EIP-4399: https://eips.ethereum.org/EIPS/eip-4399"
                    )
                )
        );
    }

    function check_block_getters(uint256 n, uint256 t) public {
        assert(vm.getBlockNumber() == 1);
        vm.roll(n);
        vm.warp(t);
        assert(vm.getBlockNumber() == n);
        assert(vm.getBlockTimestamp() == t);
    }

    function check_block_hashes() public {
        assert(blockhash(0) == keccak256("0"));
        assert(blockhash(1) == 0);
        vm.roll(1000);
        assert(blockhash(999) == keccak256("999"));
        assert(blockhash(744) == keccak256("744"));
        assert(blockhash(743) == 0);
        assert(blockhash(1000) == 0);
        assert(blockhash(0) == 0);
    }

    function check_a_roll_fills_the_history_contract() public {
        vm.roll(1000);
        (bool ok, bytes memory out) = HISTORY.call(abi.encode(uint256(999)));
        assert(ok && abi.decode(out, (bytes32)) == keccak256("999"));
        assert(slot(500) == keccak256("500"));
        assert(slot(0) == keccak256("0"));
        assert(slot(1000) == 0);
    }

    /// The fill covers the last 8191 blocks before the new one, which take every slot.
    function check_a_far_roll_fills_the_last_8191_blocks() public {
        vm.roll(20000);
        assert(slot(19999 % 8191) == keccak256("19999"));
        assert(slot(20000 % 8191) == keccak256("11809"));
        (bool ok,) = HISTORY.call(abi.encode(uint256(11808)));
        assert(!ok);
    }

    function check_a_roll_back_fills_nothing() public {
        vm.roll(100);
        vm.roll(50);
        assert(slot(99) == keccak256("99"));
        vm.roll(60);
        assert(slot(55) == keccak256("55"));
        assert(slot(99) == keccak256("99"));
    }

    /// A roll the path decides is no later leaves the history as it was.
    function check_a_symbolic_roll_back_fills_nothing(uint256 x) public {
        vm.roll(100);
        vm.assume(x <= 100);
        vm.roll(x);
        assert(slot(99) == keccak256("99"));
    }

    /// The engine can't follow the fill, so the history storage is unknown and the failure
    /// it finds doesn't replay: no roll below 8000 touches slot 0.
    function check_a_symbolic_roll_leaves_the_history_unknown(uint256 x) public {
        vm.assume(x < 8000);
        vm.roll(x);
        assert(slot(0) == keccak256("0"));
    }

    /// Fails with v = 3, which the replay confirms only if it restores the chain ID too.
    function check_a_revert_restores_the_block_and_chain(uint256 v) public {
        vm.chainId(5);
        vm.fee(6);
        vm.coinbase(address(7));
        vm.prevrandao(bytes32(uint256(8)));
        vm.roll(9);
        vm.warp(10);
        uint256 id = vm.snapshotState();
        vm.chainId(50);
        vm.fee(60);
        vm.coinbase(address(70));
        vm.prevrandao(bytes32(uint256(80)));
        vm.roll(90);
        vm.warp(100);
        vm.revertToState(id);
        if (block.basefee != 6 || block.coinbase != address(7) || block.prevrandao != 8) revert();
        if (block.number != 9 || block.timestamp != 10) revert();
        (bool ok,) = HISTORY.call(abi.encode(uint256(50)));
        if (ok) revert();
        assert(block.chainid != 5 || v != 3);
    }

    /// Fails with v = 3, which the replay confirms only if it fills the history as forge does.
    function check_the_replay_fills_the_history(uint256 v) public {
        vm.roll(20000);
        if (slot(20000 % 8191) != keccak256("11809") || slot(19999 % 8191) != keccak256("19999")) revert();
        if (slot(11810 % 8191) != keccak256("11810")) revert();
        assert(v != 3);
    }

    /// Without the system code there, forge fills nothing.
    function check_an_etched_history_isnt_filled() public {
        vm.etch(HISTORY, hex"00");
        vm.roll(1000);
        assert(slot(999) == 0);
    }

    /// Fails with v = 3, which the replay confirms only if it skips an etched history too.
    function check_the_replay_skips_an_etched_history(uint256 v) public {
        vm.etch(HISTORY, hex"00");
        vm.roll(1000);
        if (slot(999) != 0) revert();
        assert(v != 3);
    }

    /// Fails with v = 3, which the replay confirms only if it takes 2^64 - 1 and rejects 2^64.
    function check_the_replay_limits_fee_and_chain_id(uint256 v) public {
        (bool ok,) = cheat(abi.encodeWithSignature("fee(uint256)", MAX64));
        if (!ok) revert();
        (ok,) = cheat(abi.encodeWithSignature("fee(uint256)", MAX64 + 1));
        if (ok) revert();
        (ok,) = cheat(abi.encodeWithSignature("chainId(uint256)", MAX64));
        if (!ok) revert();
        (ok,) = cheat(abi.encodeWithSignature("chainId(uint256)", MAX64 + 1));
        if (ok) revert();
        assert(v != 3);
    }

    /// forge masks an address argument's high bits away (probed).
    function check_a_dirty_coinbase_is_masked() public {
        (bool ok,) = cheat(abi.encodeWithSignature("coinbase(address)", (uint256(1) << 200) | 0xBEEF));
        assert(ok);
        uint256 word;
        assembly {
            word := coinbase()
        }
        assert(word == 0xBEEF);
    }

    /// Fails with v = 3, which the replay confirms only if its getters read the block.
    function check_the_replay_gets_the_block(uint256 v) public {
        vm.roll(5);
        vm.warp(7);
        if (vm.getBlockNumber() != 5 || vm.getBlockTimestamp() != 7) revert();
        assert(v != 3);
    }

    function check_blob_base_fee_is_unsupported() public {
        vm.blobBaseFee(1);
    }
}
