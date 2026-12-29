// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Clock is Cheats {
    uint256 public opened;
    bool public closed;

    function nextDay() external {
        vm.warp(block.timestamp + 1 days);
    }

    function open() external {
        opened = block.timestamp;
    }

    function close() external {
        require(opened != 0 && block.timestamp >= opened + 3 days);
        closed = true;
    }
}

abstract contract ClockSetUp {
    Clock internal clock;
    uint256 internal start;

    function setUp() public {
        clock = new Clock();
        start = block.timestamp;
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(clock);
    }
}

/// Fails only through calls that move nothing but the clock.
contract HandlerWarpTest is ClockSetUp {
    function invariant_never_closed() public view {
        assert(!clock.closed());
    }
}

contract HandlerWarpObjectiveTest is ClockSetUp {
    function optimize_time() public view returns (int256) {
        return int256(block.timestamp - start);
    }
}

contract QuotedPrice {
    function price() external pure returns (uint256) {
        return 1;
    }
}

contract FeeMover is Cheats {
    uint256 public raised;

    function raise(uint64 to) external {
        vm.fee(to);
    }

    function read() external {
        if (block.basefee > 5 gwei) raised++;
    }
}

/// Fails only after a handler's `vm.fee`, though `setUp` set a base fee too, which no
/// transaction of a test pays. The constructor's reaches `setUp`.
contract HandlerFeeTest is Cheats {
    FeeMover internal mover;

    constructor() {
        vm.fee(3 gwei);
    }

    function setUp() public {
        assert(block.basefee == 3 gwei);
        mover = new FeeMover();
        vm.fee(1 gwei);
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(mover);
    }

    function check_the_fee_is_set_ups() public view {
        assert(block.basefee == 1 gwei);
    }

    function invariant_never_raised() public view {
        assert(mover.raised() < 2);
    }
}

contract Simulator is Cheats {
    SimVm internal constant sim = SimVm(address(vm));
    uint256 public simulated;
    uint256 public left;
    uint256 internal lasting;

    /// What a step would do, then undone: only the count stays, written after.
    function simulate() external {
        uint256 id = sim.snapshotState();
        left++;
        require(left == 1);
        assert(sim.revertToState(id));
        simulated++;
    }

    function take() external {
        lasting = sim.snapshotState();
    }

    /// To another call's snapshot, which the fuzzer doesn't follow.
    function back() external {
        require(lasting != 0);
        sim.revertToState(lasting);
    }
}

/// Fails only after a handler that reverts to its own snapshot, thrice.
contract HandlerSnapshotTest {
    Simulator internal simulator;

    function setUp() public {
        simulator = new Simulator();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(simulator);
    }

    function invariant_few_simulations() public view {
        assert(simulator.simulated() < 3);
    }

    function invariant_undone() public view {
        assert(simulator.left() == 0);
    }
}

contract Dice is Cheats {
    uint256 public sixes;
    uint256 public last;
    bytes public drawn;

    function roll() external {
        last = SimVm(address(vm)).randomUint(1, 6);
        if (last == 6) sixes++;
        drawn = SimVm(address(vm)).randomBytes(33);
    }
}

/// Fails only on what a handler draws at random, never outside its range.
contract HandlerRandomTest {
    Dice internal dice;

    function setUp() public {
        dice = new Dice();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(dice);
    }

    function invariant_few_sixes() public view {
        assert(dice.sixes() < 2);
    }

    function invariant_in_range() public view {
        assert(dice.last() < 7 && (dice.last() == 0 || dice.drawn().length == 33));
    }
}

interface SimVm {
    function snapshotState() external returns (uint256);
    function revertToState(uint256 id) external returns (bool);
    function deleteStateSnapshot(uint256 id) external returns (bool);
    function randomUint(uint256 min, uint256 max) external returns (uint256);
    function randomBytes(uint256 length) external view returns (bytes memory);
}

interface MockVm {
    function mockCall(address callee, bytes calldata data, bytes calldata answer) external;
}

contract PriceMover is Cheats {
    QuotedPrice internal immutable quoted = new QuotedPrice();
    uint256 public last;

    function setPrice(uint256 to) external {
        MockVm(address(vm)).mockCall(
            address(quoted), abi.encodeCall(QuotedPrice.price, ()), abi.encode(to)
        );
    }

    function read() external {
        last = quoted.price();
    }
}

/// Fails only after a call that sets nothing but a mock.
contract HandlerMockTest {
    PriceMover internal mover;

    function setUp() public {
        mover = new PriceMover();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(mover);
    }

    function invariant_price_stays() public view {
        assert(mover.last() < 2);
    }
}

contract Deleter is Cheats {
    uint256 internal immutable taken = SimVm(address(vm)).snapshotState();
    bool public missing;
    bool internal done;

    function discard() external {
        if (done) return;
        done = true;
        missing = !SimVm(address(vm)).deleteStateSnapshot(taken);
    }
}

/// Holds: `setUp`'s snapshot is there to delete, though the fuzzer doesn't keep it.
contract HandlerDeletesSnapshotTest {
    Deleter internal deleter;

    function setUp() public {
        deleter = new Deleter();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(deleter);
    }

    function invariant_was_there() public view {
        assert(!deleter.missing());
    }
}
