// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

// Invariant tests. Each test contract's comment gives the runner's verdicts, and forge
// 1.8.5's where they differ. forge runs every invariant 500 calls deep; the runner runs
// `--invariant-depth` (2 by default), and prints a PASS only up to that depth as BOUNDED.

struct FuzzSelector {
    address addr;
    bytes4[] selectors;
}

struct FuzzInterface {
    address addr;
    string[] artifacts;
}

contract InvStages {
    uint256 public stage;

    function step() external {
        stage += 1;
    }
}

/// invariant_below_two FAILs after step(), step(). invariant_below_two_at_depth_one PASSes
/// in the runner, whose sequences for it take one call.
contract InvDeepTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_below_two() public view {
        assert(stages.stage() < 2);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_below_two_at_depth_one() public view {
        assert(stages.stage() < 2);
    }
}

/// invariant_x_is_zero FAILs with no calls: setUp already breaks it.
contract InvSetUpTest {
    InvStages internal stages;
    uint256 internal x;

    function setUp() public {
        stages = new InvStages();
        x = 1;
    }

    function invariant_x_is_zero() public view {
        assert(x == 0);
    }
}

/// An invariant fails only on an assertion, as in halmos and Echidna's and Medusa's
/// assertion modes, so invariant_reverts_after_a_step holds, reverting on the two states
/// after step(). forge FAILs it after step(): it also fails an invariant that reverts.
contract InvRevertingInvariantTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_reverts_after_a_step() public view {
        require(stages.stage() == 0);
    }
}

/// The multiplication overflows, a Panic(0x11), only after step(), step().
/// invariant_overflows holds, reverting on that state; forge FAILs it.
/// invariant_overflow_is_a_failure, which counts 0x11 as a failure, FAILs after the two
/// calls, as in forge.
contract InvOverflowingInvariantTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_overflows() public view {
        assert(stages.stage() * type(uint256).max != 1);
    }

    /// @custom:halmos --panic-error-codes 0x01,0x11
    function invariant_overflow_is_a_failure() public view {
        assert(stages.stage() * type(uint256).max != 1);
    }
}

/// invariant_always_reverts reverts on every state, so no state shows it holding: it's
/// REVERT_ALL. forge FAILs it with no calls.
contract InvAlwaysRevertingInvariantTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_always_reverts() public view {
        require(stages.stage() == type(uint256).max);
    }
}

/// Each depth is checked before the next is built. invariant_stage_zero FAILs after step(),
/// so its search stops at depth 1; invariant_true still holds at depth 2.
contract InvEarlyFailTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_stage_zero() public view {
        assert(stages.stage() == 0);
    }

    function invariant_true() public pure {}
}

/// Depth 2 would keep a third state, past the limit of 2, but invariant_stage_zero FAILs at
/// depth 1, so depth 2 is never built: FAIL, not STUCK.
/// @custom:halmos --invariant-max-states 2
contract InvEarlyFailLimitTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_stage_zero() public view {
        assert(stages.stage() == 0);
    }
}

/// As InvEarlyFailLimitTest, but invariant_true needs depth 2, where the limit is reached:
/// invariant_stage_zero FAILs and invariant_true is STUCK.
/// @custom:halmos --invariant-max-states 2
contract InvEarlyFailLimitHoldsTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_stage_zero() public view {
        assert(stages.stage() == 0);
    }

    function invariant_true() public pure {}
}

contract InvCube {
    uint256 public stage;
    uint256 public x;

    function step() external {
        stage += 1;
    }

    function set(uint256 value) external {
        x = value;
    }
}

/// After set(), whether x cubes to the constant is a query the solver can't settle within
/// the 1 ms limit: UNKNOWN at depth 1. An UNKNOWN doesn't end the search, and
/// invariant_cube FAILs after step(), step() at depth 2.
contract InvUnknownThenFailTest {
    InvCube internal cube;

    function setUp() public {
        cube = new InvCube();
    }

    /// @custom:halmos --solver-timeout-assertion 1
    function invariant_cube() public view {
        assert(cube.stage() < 2);
        uint256 value = cube.x();
        unchecked {
            assert(value * value * value != 0x5affc20d475701078723a325c385ad6353c25e500ccaf485cbd5b18eea9fb959);
        }
    }
}

contract InvFlag {
    bool public hit;
    bool public called;
    address public last;

    function good() external {
        called = true;
        last = msg.sender;
    }

    function bad() external {
        hit = true;
    }
}

/// Only `a` is a target: invariant_b_untouched PASSes and invariant_a_untouched FAILs.
contract InvTargetContractTest {
    InvFlag internal a;
    InvFlag internal b;

    function setUp() public {
        a = new InvFlag();
        b = new InvFlag();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(a);
    }

    function invariant_b_untouched() public view {
        assert(!b.hit());
    }

    function invariant_a_untouched() public view {
        assert(!a.hit());
    }
}

/// `b` is excluded: invariant_b_untouched PASSes and invariant_a_untouched FAILs.
contract InvExcludeContractTest {
    InvFlag internal a;
    InvFlag internal b;

    function setUp() public {
        a = new InvFlag();
        b = new InvFlag();
    }

    function excludeContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(b);
    }

    function invariant_b_untouched() public view {
        assert(!b.hit());
    }

    function invariant_a_untouched() public view {
        assert(!a.hit());
    }
}

/// Only good() is a target: invariant_untouched PASSes.
contract InvTargetSelectorTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function targetSelectors() public view returns (FuzzSelector[] memory list) {
        bytes4[] memory selectors = new bytes4[](1);
        selectors[0] = InvFlag.good.selector;
        list = new FuzzSelector[](1);
        list[0] = FuzzSelector(address(a), selectors);
    }

    function invariant_untouched() public view {
        assert(!a.hit());
    }
}

/// bad() is excluded: invariant_untouched PASSes.
contract InvExcludeSelectorTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function excludeSelectors() public view returns (FuzzSelector[] memory list) {
        bytes4[] memory selectors = new bytes4[](1);
        selectors[0] = InvFlag.bad.selector;
        list = new FuzzSelector[](1);
        list[0] = FuzzSelector(address(a), selectors);
    }

    function invariant_untouched() public view {
        assert(!a.hit());
    }
}

/// Both selectors are targets and bad() is excluded, which wins in forge:
/// invariant_untouched PASSes. (halmos ignores the exclusion and FAILs.)
contract InvTargetAndExcludeSelectorTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function targetSelectors() public view returns (FuzzSelector[] memory list) {
        bytes4[] memory selectors = new bytes4[](2);
        selectors[0] = InvFlag.good.selector;
        selectors[1] = InvFlag.bad.selector;
        list = new FuzzSelector[](1);
        list[0] = FuzzSelector(address(a), selectors);
    }

    function excludeSelectors() public view returns (FuzzSelector[] memory list) {
        bytes4[] memory selectors = new bytes4[](1);
        selectors[0] = InvFlag.bad.selector;
        list = new FuzzSelector[](1);
        list[0] = FuzzSelector(address(a), selectors);
    }

    function invariant_untouched() public view {
        assert(!a.hit());
    }
}

/// Every call comes from 0xbeef: invariant_only_beef PASSes.
contract InvTargetSenderTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function targetSenders() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(0xbeef);
    }

    function invariant_only_beef() public view {
        assert(!a.called() || a.last() == address(0xbeef));
    }
}

/// No call comes from the excluded default sender: invariant_never_excluded PASSes.
contract InvExcludeSenderTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function excludeSenders() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(0x20000);
    }

    function invariant_never_excluded() public view {
        assert(a.last() != address(0x20000));
    }
}

/// Calls come from the default senders 0x10000, 0x20000 and 0x30000, as in Echidna and
/// Medusa: invariant_never_third FAILs, and invariant_no_excluded_sender PASSes.
contract InvSenderTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function invariant_never_third() public view {
        assert(a.last() != address(0x30000));
    }

    function invariant_no_excluded_sender() public view {
        address sender = a.last();
        uint160 raw = uint160(sender);
        assert(
            !a.called()
                || (sender != address(0)
                    && sender != 0x7109709ECfa91a80626fF3989D68f67F5b1DD12D
                    && sender != 0x000000000000000000636F6e736F6c652e6c6f67
                    && sender != 0x4e59b44847b379578588920cA78FbF26c0B4956C
                    && !(raw >= 1 && raw <= 0x11)
                    && raw != 0x100)
        );
    }
}

contract InvAsserting {
    uint256 public n;

    function poke(uint256 x) external {
        n++;
        assert(x % 4 != 3);
    }
}

contract InvCheatAsserting is Cheats {
    uint256 public n;

    function poke(uint256 x) external {
        n++;
        vm.assertTrue(x % 4 != 3);
    }
}

/// Not a target itself: InvCatching calls it.
contract InvChecking {
    function check(uint256 x) external pure {
        assert(x % 4 != 3);
    }
}

contract InvCatching {
    InvChecking public immutable checking = new InvChecking();
    uint256 public n;

    function poke(uint256 x) external {
        n++;
        try checking.check(x) {} catch {}
    }
}

contract InvRequiring {
    uint256 public n;

    function poke(uint256 x) external {
        n++;
        require(x % 4 != 3);
    }
}

/// An assert inside a target fails the run: invariant_true FAILs.
contract InvHandlerAssertTest {
    InvAsserting internal target;

    function setUp() public {
        target = new InvAsserting();
    }

    function invariant_true() public pure {}
}

/// A failing vm.assertTrue inside a target fails the run: invariant_true FAILs.
contract InvHandlerCheatAssertTest {
    InvCheatAsserting internal target;

    function setUp() public {
        target = new InvCheatAsserting();
    }

    function invariant_true() public pure {}
}

/// A require inside a target is a plain revert: invariant_true PASSes.
contract InvHandlerRequireTest {
    InvRequiring internal target;

    function setUp() public {
        target = new InvRequiring();
    }

    function invariant_true() public pure {}
}

/// An assert that fails in a call below a target fails the run though the target catches
/// it, as in forge: invariant_true FAILs.
contract InvHandlerCaughtAssertTest {
    InvCatching internal target;

    function setUp() public {
        target = new InvCatching();
    }

    function excludeContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(target.checking());
    }

    function invariant_true() public pure {}
}

/// afterInvariant() fails after two calls: invariant_true FAILs.
contract InvAfterInvariantTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function afterInvariant() public view {
        assert(stages.stage() < 2);
    }

    function invariant_true() public pure {}
}

contract InvSwitches {
    bool public a;
    bool public b;

    function onA() external {
        a = true;
    }

    function onB() external {
        b = true;
    }
}

/// The calls commute and repeat: invariant_true PASSes with 1, 2 and 1 new states at
/// depths 0, 1 and 2.
contract InvDedupTest {
    InvSwitches internal switches;

    function setUp() public {
        switches = new InvSwitches();
    }

    function invariant_true() public pure {}
}

/// As InvDedupTest, but the runner keeps 2 states: invariant_true is STUCK.
/// @custom:halmos --invariant-max-states 2
contract InvStateLimitTest {
    InvSwitches internal switches;

    function setUp() public {
        switches = new InvSwitches();
    }

    function invariant_true() public pure {}
}

contract InvNope {
    uint256 public calls;

    function nope() external {
        calls += 1;
        revert();
    }
}

/// Every call reverts: invariant_true PASSes with no states past setUp's.
/// invariant_with_a_parameter PASSes for every argument, as in hevm; forge FAILs it as
/// taking parameters.
contract InvRevertOnlyTest {
    InvNope internal nope;

    function setUp() public {
        nope = new InvNope();
    }

    function invariant_true() public pure {}

    function invariant_with_a_parameter(uint256) public pure {}
}

contract InvStuckReturn {
    bytes32 public h;

    /// Logs `x` bytes, a size the engine can't follow.
    function stash(uint256 x) external {
        h = bytes32(x);
        assembly {
            log0(0, x)
        }
    }
}

/// The target logs data of a symbolic size: invariant_true is STUCK.
contract InvStuckTest {
    InvStuckReturn internal stuck;

    function setUp() public {
        stuck = new InvStuckReturn();
    }

    function invariant_true() public pure {}
}

contract InvTwoTypes {
    uint256 public s;

    function f(uint8 x) external {
        if (x == 5) s = 1;
    }

    function g(address a) external {
        if (s == 1 && a == address(0xdead)) s = 2;
    }
}

/// invariant_below_two FAILs after f(5) then g(0xdead), two functions with different
/// argument types at each depth.
contract InvTwoTypesTest {
    InvTwoTypes internal target;

    function setUp() public {
        target = new InvTwoTypes();
    }

    function invariant_below_two() public view {
        assert(target.s() < 2);
    }
}

/// The runner doesn't take targetInterfaces(): invariant_true gets an ERROR. forge PASSes.
contract InvInterfacesTest {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function targetInterfaces() public view returns (FuzzInterface[] memory list) {
        string[] memory artifacts = new string[](1);
        artifacts[0] = "InvStages";
        list = new FuzzInterface[](1);
        list[0] = FuzzInterface(address(stages), artifacts);
    }

    function invariant_true() public pure {}
}

contract InvOwned {
    address internal owner = msg.sender;
    uint256 public num;

    function inc() external {
        require(msg.sender == owner);
        num++;
    }
}

/// Only the test contract, which has code, sends: invariant_untouched FAILs after inc().
contract InvTestContractSenderTest {
    InvOwned internal owned;

    function setUp() public {
        owned = new InvOwned();
    }

    function targetSenders() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(this);
    }

    function invariant_untouched() public view {
        assert(owned.num() == 0);
    }
}

contract InvBranching {
    event Big();

    uint256 public v;

    function set(uint256 x) external {
        v = x;
        if (x > 10) emit Big();
    }
}

/// set() leaves the same storage on both sides of its branch, under different
/// constraints, so both states must be kept: both invariants FAIL.
contract InvConstraintsTest {
    InvBranching internal target;

    function setUp() public {
        target = new InvBranching();
    }

    function invariant_not_three() public view {
        assert(target.v() != 3);
    }

    function invariant_not_thirty() public view {
        assert(target.v() != 30);
    }
}

/// Every target sender is excluded, so any other sender may call: invariant_never_called
/// FAILs.
contract InvAllSendersExcludedTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function targetSenders() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(0x22);
    }

    function excludeSenders() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(0x22);
    }

    function invariant_never_called() public view {
        assert(!a.called());
    }
}

/// Every default sender, the test contract among them, is excluded and none is targeted,
/// so no sender is left: an error.
contract InvNoSenderLeftTest {
    InvFlag internal a;

    function setUp() public {
        a = new InvFlag();
    }

    function excludeSenders() public view returns (address[] memory list) {
        list = new address[](4);
        list[0] = address(0x10000);
        list[1] = address(0x20000);
        list[2] = address(0x30000);
        list[3] = address(this);
    }

    function invariant_never_called() public view {
        assert(!a.called());
    }
}

/// The test contract is the target, and its reserved functions aren't called:
/// invariant_not_poked PASSes.
contract InvTestContractTargetTest {
    bool public poked;
    uint256 public bumps;

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(this);
    }

    function bump() public {
        bumps++;
    }

    function test_poke() public {
        poked = true;
    }

    function invariant_not_poked() public view {
        assert(!poked);
    }
}

contract InvPeek {
    uint256 public n;

    function poke() external {
        n++;
    }

    function peek() external view {
        assert(n > type(uint256).max - 1);
    }
}

/// View functions aren't called: invariant_true PASSes.
contract InvViewTest {
    InvPeek internal target;

    function setUp() public {
        target = new InvPeek();
    }

    function invariant_true() public pure {}
}

contract InvBoom {
    uint256 public stage;

    function step() external {
        stage += 1;
    }

    uint256 public booms;

    function boom() external {
        booms += 1;
        assert(stage == 0);
    }
}

/// boom() fails only after step(): invariant_true FAILs, and
/// invariant_true_at_depth_one PASSes in the runner, whose sequences for it take one call.
/// forge reports the failing boom() on its own and fails the run.
contract InvDeepHandlerTest {
    InvBoom internal target;

    function setUp() public {
        target = new InvBoom();
    }

    function invariant_true() public pure {}

    /// @custom:halmos --invariant-depth 1
    function invariant_true_at_depth_one() public pure {}
}

contract InvFlagging is Cheats {
    uint256 public n;

    function maybe(uint256 x) external {
        n += 1;
        vm.store(address(vm), bytes32("failed"), bytes32(x % 2));
    }
}

/// maybe() with an odd argument sets the ds-test flag: invariant_true FAILs, and the
/// states where the flag stays unset go on, 1, 1 and 1 by depth.
contract InvHandlerFlagTest {
    InvFlagging internal target;

    function setUp() public {
        target = new InvFlagging();
    }

    function invariant_true() public pure {}
}

/// The invariant sets the ds-test flag after a step: invariant_flagged FAILs.
contract InvFlaggingInvariantTest is Cheats {
    InvStages internal stages;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_flagged() public {
        if (stages.stage() > 0) vm.store(address(vm), bytes32("failed"), bytes32(uint256(1)));
    }
}

/// The invariant writes, but each check's writes are undone, as forge undoes them:
/// invariant_checks_are_undone holds, seeing its own count at 1 every time.
contract InvUndoneCheckTest {
    InvStages internal stages;
    uint256 internal checks;

    function setUp() public {
        stages = new InvStages();
    }

    function invariant_checks_are_undone() public {
        checks += 1;
        assert(checks == 1);
    }
}

contract InvAlwaysFlagging is Cheats {
    uint256 public n;

    function always() external {
        n += 1;
        vm.store(address(vm), bytes32("failed"), bytes32(uint256(1)));
    }
}

/// always() sets the ds-test flag: invariant_true FAILs, and no state goes on past setUp's.
contract InvAlwaysFlagTest {
    InvAlwaysFlagging internal target;

    function setUp() public {
        target = new InvAlwaysFlagging();
    }

    function invariant_true() public pure {}
}

/// SimpleState's shape (ItyFuzz, Figure 2): each call bounds its own input by the counter.
contract InvCounter {
    uint256 public counter;

    function incr(uint256 x) external {
        require(x <= counter);
        counter += 1;
    }

    function decr(uint256 x) external {
        require(x >= counter);
        counter -= 1;
    }
}

/// BOUNDED at depth 3 with one state per depth: the bounds on each call's input concern no
/// later call, so the counter alone tells states apart, and decr back to an earlier count
/// is that earlier state.
contract InvCounterTest {
    InvCounter internal target;

    function setUp() public {
        target = new InvCounter();
    }

    /// @custom:halmos --invariant-depth 3
    function invariant_small() public view {
        assert(target.counter() < 100);
    }
}

contract InvSquare {
    function square(uint256 x) external {
        unchecked {
            require(x * x == 49);
        }
    }
}

/// PASS: square leaves the state as it was. Whether any x passes its guard is a product
/// the branch checker can't decide, so the solver's model shows the state reachable, and it
/// merges with setUp's.
contract InvSquareTest {
    InvSquare internal target;

    function setUp() public {
        target = new InvSquare();
    }

    function invariant_true() public pure {}
}

contract InvPhantom {
    uint256 public counter;
    bool public broken;

    /// No x passes: an odd square is 1 mod 8 and an even one 0 mod 4, so none is 2.
    function phantom(uint256 x) external {
        unchecked {
            require(x * x == 2);
        }
        counter = 1;
    }

    function real(uint256 x) external {
        require(x == 5);
        counter = 1;
    }

    function step() external {
        if (counter == 1) broken = true;
    }
}

/// FAIL after real, step. phantom's state stores what real's does, but nothing shows it
/// reachable, so it must not take the place of real's: merged first, it would hide the
/// failure behind a guard no input passes.
contract InvPhantomTest {
    InvPhantom internal target;

    function setUp() public {
        target = new InvPhantom();
    }

    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}

/// Invariants with parameters must hold for every argument, as in hevm.
contract InvParamTest {
    InvCounter internal target;

    function setUp() public {
        target = new InvCounter();
    }

    /// FAIL: after one call the counter is 1, which `k` 1 names.
    function invariant_not_k(uint8 k) public view {
        assert(k == 0 || target.counter() != k);
    }

    /// Holds for every `k`: the counter is at most 2 within the default depth.
    function invariant_below_k(uint256 k) public view {
        if (k > 5) assert(target.counter() < k);
    }
}

contract InvPriceFeed {
    uint256 public immutable price;

    constructor(uint256 price_) {
        price = price_;
    }
}

contract InvFeedSetter {
    InvPriceFeed public feed;

    function setPrice(uint256 price) external {
        feed = new InvPriceFeed(price);
        feed.price();
    }
}

/// Each setPrice deploys a feed holding its price in an immutable, as Aave v4's mocks do: to
/// coverage every feed is one program, so few states are kept. NO_FAILURE when fuzzed.
contract InvImmutableDeploysTest {
    InvFeedSetter internal target;

    function setUp() public {
        target = new InvFeedSetter();
    }

    function invariant_has_a_target() public view {
        assert(address(target) != address(0));
    }
}

contract InvCallCounter {
    uint256 public calls;

    function count() external {
        calls++;
    }
}

/// `afterInvariant` holds after any call, but not on the state `setUp` leaves: NO_FAILURE when
/// fuzzed.
contract InvAfterInvariantCalledTest {
    InvCallCounter internal target = new InvCallCounter();

    function invariant_true() public pure {}

    function afterInvariant() public view {
        assert(target.calls() > 0);
    }
}

/// `afterInvariant` fails everywhere: FAIL after one call when fuzzed, not after none.
contract InvAfterInvariantNeverTest {
    InvCallCounter internal target = new InvCallCounter();

    function invariant_true() public pure {}

    function afterInvariant() public pure {
        assert(false);
    }
}
