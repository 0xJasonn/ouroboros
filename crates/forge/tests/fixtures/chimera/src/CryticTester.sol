// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// A tester as Echidna and Medusa fuzz one in assertion mode: each function is a target,
/// and a failed assert in a call of it fails that function alone.
contract CryticTester {
    uint256 public immutable START;
    uint256 public immutable START_BLOCK;
    uint256 public counter;

    constructor() payable {
        START = block.timestamp;
        START_BLOCK = block.number;
    }

    /// FAILS at depth 1, with 42.
    function fails_on_42(uint256 x) public pure {
        assert(x != 42);
    }

    /// PASSES: another target's failure isn't its own.
    function never_fails(uint256 x) public {
        counter += x % 2;
    }

    /// FAILS at depth 1: a call can wait a week or more.
    function a_week_later() public view {
        assert(block.timestamp < START + 1 weeks);
    }

    /// FAILS at depth 1: no delay has a maximum, unlike Echidna's week.
    function two_weeks_later() public view {
        assert(block.timestamp < START + 2 weeks);
    }

    /// PASSES: Echidna moves the time and the block together or not at all.
    function time_moves_with_the_block() public view {
        assert((block.timestamp == START) == (block.number == START_BLOCK));
    }

    /// PASSES: calls come only from Echidna's senders.
    function from_a_sender() public view {
        assert(msg.sender == address(0x10000) || msg.sender == address(0x20000) || msg.sender == address(0x30000));
    }

    /// Holds: Echidna and Medusa deploy no CREATE2 deployer, unlike forge.
    function no_create2_deployer() public view {
        assert(address(0x4e59b44847b379578588920cA78FbF26c0B4956C).code.length == 0);
    }

    /// FAILS at depth 1: the tester starts with balanceContract, 300 ether.
    function holds_its_balance() public view {
        assert(address(this).balance != 300 ether);
    }

    /// FAILS at depth 1: each sender starts with balanceAddr, 300 ether.
    function sender_funded() public view {
        assert(msg.sender.balance != 300 ether);
    }

    /// FAILS at depth 1: an address may be the tester itself, a contract in the fuzzers'
    /// world, and the only account that answers `marker()` with its value.
    function calls_reach_the_tester(address who) public {
        (bool ok, bytes memory ret) = who.call(abi.encodeWithSelector(this.marker.selector));
        assert(!(ok && ret.length == 32 && abi.decode(ret, (uint256)) == 0x5eed));
    }

    function marker() public pure returns (uint256) {
        return 0x5eed;
    }

    /// Never a target: Echidna leaves out the configured prefix.
    function optimize_counter() public view returns (int256) {
        assert(false);
        // forge-lint: disable-next-line(unsafe-typecast)
        return int256(counter);
    }

    /// FAILS at depth 3, as a target: two calls of never_fails can make the counter 2, and
    /// its own call then fails, as Recon's properties do in assertion mode.
    function property_counter_below_two() public view {
        assert(counter < 2);
    }
}
