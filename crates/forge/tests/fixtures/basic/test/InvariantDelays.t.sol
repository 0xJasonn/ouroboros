// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface HistoryVm {
    function load(address target, bytes32 slot) external view returns (bytes32);
}

contract Stamper {
    uint256 public stamped;
    uint256 public calls;

    function stamp() external {
        stamped = block.timestamp;
        calls++;
    }
}

/// Delays before each call of a sequence. The tests run with forge's `invariant.max_time_delay`
/// and `max_block_delay` at 100 seconds and 10 blocks (each on its own), with the fuzzers'
/// default (a week and 60480 blocks, neither or both, no more blocks than seconds), and with
/// no delays. The search applies no maximum, so a delay may be longer than either.
contract InvariantDelaysTest {
    Stamper internal stamper;
    uint256 internal startTime;
    uint256 internal startBlock;

    function setUp() public {
        stamper = new Stamper();
        startTime = block.timestamp;
        startBlock = block.number;
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(stamper);
    }

    function invariant_time_stays() public view {
        assert(block.timestamp == startTime);
    }

    function invariant_blocks_stay() public view {
        assert(block.number == startBlock);
    }

    function invariant_time_moves_forward() public view {
        assert(block.timestamp >= startTime && block.number >= startBlock);
    }

    /// At most 99 seconds and 9 blocks a call, forge's maximum, which the search doesn't
    /// apply.
    function invariant_each_delay_is_below_its_maximum() public view {
        uint256 calls = stamper.calls();
        assert(block.timestamp - startTime <= 99 * calls && block.number - startBlock <= 9 * calls);
    }

    /// A call may wait the most there is.
    function invariant_the_longest_delay_is_reached() public view {
        assert(block.timestamp - startTime < 99 * stamper.calls() || stamper.calls() == 0);
    }

    /// Time may move without blocks.
    function invariant_time_moves_with_blocks() public view {
        assert(block.timestamp == startTime || block.number != startBlock);
    }

    /// Blocks may move more than seconds do.
    function invariant_blocks_trail_time() public view {
        assert(block.number - startBlock <= block.timestamp - startTime);
    }

    /// The fuzzers' default maximums, a week and 60480 blocks a call, which the search
    /// doesn't apply.
    function invariant_within_a_week() public view {
        uint256 calls = stamper.calls();
        assert(block.timestamp - startTime <= 604800 * calls && block.number - startBlock <= 60480 * calls);
    }

    /// A call may wait a whole week.
    function invariant_a_week_is_reached() public view {
        assert(block.timestamp - startTime < 604800 * stamper.calls() || stamper.calls() == 0);
    }

    /// Blocks move only with time.
    function invariant_blocks_move_with_time() public view {
        assert(block.number == startBlock || block.timestamp != startTime);
    }

    /// A delay may be 0.
    function invariant_a_call_moves_time() public view {
        assert(stamper.calls() == 0 || stamper.stamped() != startTime);
    }

    /// A delay moves only the block, as the fuzzers' do: unlike `vm.roll`, it writes no
    /// block's hash into the EIP-2935 history contract, so the start block's slot stays empty.
    function invariant_a_delay_writes_no_history() public view {
        HistoryVm vm = HistoryVm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
        address history = 0x0000F90827F1C53a10cb7A02335B175320002935;
        assert(vm.load(history, bytes32(startBlock % 8191)) == 0);
    }

    /// FAILS once a delay moves the block, which the replay confirms only if its delays
    /// leave the history empty too.
    function invariant_the_history_fills_with_the_blocks() public view {
        HistoryVm vm = HistoryVm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
        address history = 0x0000F90827F1C53a10cb7A02335B175320002935;
        assert(block.number == startBlock || vm.load(history, bytes32(startBlock % 8191)) != 0);
    }
}
