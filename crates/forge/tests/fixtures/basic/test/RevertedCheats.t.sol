// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface RevertedCheatsVm {
    function mockCall(address callee, bytes calldata data, bytes calldata returnData) external;
    function assume(bool condition) external pure;
    function startPrank(address msgSender) external;
}

contract MockedSource {
    function read() external pure returns (uint256) {
        return 0;
    }
}

/// `mockAndRevert` sets a mock and reverts; `useMock` breaks if the mock is in place.
contract MockThenRevert {
    RevertedCheatsVm internal constant vm =
        RevertedCheatsVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    MockedSource internal immutable source = new MockedSource();
    bool public broken;
    bool internal immutable rejects;

    constructor(bool rejected) {
        rejects = rejected;
    }

    function mockAndRevert() external {
        vm.mockCall(address(source), abi.encodeCall(MockedSource.read, ()), abi.encode(uint256(42)));
        if (rejects) vm.assume(false);
        revert("after mock");
    }

    function useMock() external {
        if (source.read() == 42) broken = true;
    }
}

/// forge keeps what a target call's cheats set even when the call reverts, unless a
/// `vm.assume` rejected it: in concrete forge 1.8.6, `RevertedMockKeptTest` fails at depth 2
/// and `RejectedMockDroppedTest` passes.
contract RevertedMockKeptTest {
    MockThenRevert internal target;

    function setUp() public {
        target = new MockThenRevert(false);
    }

    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}

contract RejectedMockDroppedTest {
    MockThenRevert internal target;

    function setUp() public {
        target = new MockThenRevert(true);
    }

    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}

contract SenderLog {
    address public last;

    function hit() external {
        last = msg.sender;
    }
}

/// `prankAndRevert` starts a prank, uses it and reverts before `stopPrank`; `callPlainly`
/// calls the log with no prank of its own.
contract PrankThenRevert {
    RevertedCheatsVm internal constant vm =
        RevertedCheatsVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address internal constant ACTOR = address(0xBEEF);
    SenderLog public immutable log = new SenderLog();

    function prankAndRevert() external {
        vm.startPrank(ACTOR);
        log.hit();
        revert("after prank");
    }

    function callPlainly() external {
        log.hit();
    }
}

/// Unlike forge, a target call that reverts drops the pranks it started, as Echidna does.
/// forge's pranks live in its cheatcode inspector, which a revert doesn't roll back, so a
/// handler that reverts inside `vm.startPrank` ... `vm.stopPrank` leaves the prank on for
/// every later call: there `callPlainly` would log `ACTOR`.
contract RevertedPrankDroppedTest {
    PrankThenRevert internal target;

    function setUp() public {
        target = new PrankThenRevert();
    }

    function invariant_not_broken() public view {
        assert(target.log().last() != address(0xBEEF));
    }
}

/// `poke(x)` sets a mock and records `x`, reverting at 0, so its two paths keep the same
/// mock and differ in `last`: with sibling merging they are siblings, one reverted.
/// `check` breaks only after a `poke` that passed with 7.
contract PokeOrRevert {
    RevertedCheatsVm internal constant vm =
        RevertedCheatsVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    MockedSource internal immutable source = new MockedSource();
    uint256 public last;
    bool public broken;

    function poke(uint256 x) external {
        vm.mockCall(address(source), abi.encodeCall(MockedSource.read, ()), abi.encode(uint256(42)));
        last = x;
        if (x == 0) revert("zero");
    }

    function check() external {
        if (source.read() == 42 && last == 7) broken = true;
    }
}

contract RevertedSiblingTest {
    PokeOrRevert internal target;

    function setUp() public {
        target = new PokeOrRevert();
    }

    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}
