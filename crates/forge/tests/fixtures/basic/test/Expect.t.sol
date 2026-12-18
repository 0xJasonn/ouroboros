// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

contract Target {
    error Custom();
    error WithArg(uint256 x);

    event Ping(uint256 indexed id, uint256 value);
    event Pong(uint256 value);

    function fails() external pure {
        revert();
    }

    function failsWith(string memory reason) external pure {
        revert(reason);
    }

    function custom() external pure {
        revert Custom();
    }

    function withArg(uint256 x) external pure {
        revert WithArg(x);
    }

    function succeeds() external pure returns (uint256) {
        return 1;
    }

    function ping(uint256 id, uint256 value) external {
        emit Ping(id, value);
    }

    function pingPong(uint256 id, uint256 value) external {
        emit Ping(id, value);
        emit Pong(value);
    }
}

contract Deployed {
    constructor(bool fail) {
        require(!fail, "no");
    }
}

/// `expectRevert` and `expectEmit`. Each `test_` runs the `check_` of the same name with
/// arguments that pass, so `forge test` pins down forge's own behaviour for what the runner
/// checks. Calls are low-level, so a test sees what the expectation made of the call.
contract ExpectTest is Cheats {
    event Ping(uint256 indexed id, uint256 value);
    event Pong(uint256 value);

    Target internal target;
    Target internal other;

    function setUp() public {
        target = new Target();
        other = new Target();
    }

    function call(bytes memory data) internal returns (bool ok, bytes memory returned) {
        return address(target).call(data);
    }

    /// Passes: a revert that was expected returns forge's 8192 zero bytes.
    function check_any_revert_is_caught() public {
        vm.expectRevert();
        (bool ok, bytes memory data) = call(abi.encodeCall(Target.fails, ()));
        assert(ok && data.length == 8192);
    }

    function test_any_revert_is_caught() public {
        check_any_revert_is_caught();
    }

    /// Passes: a reason given as bytes matches the `Error(string)` with that message.
    function check_a_string_reason_matches_its_error() public {
        vm.expectRevert(bytes("nope"));
        (bool ok,) = call(abi.encodeCall(Target.failsWith, ("nope")));
        assert(ok);
    }

    function test_a_string_reason_matches_its_error() public {
        check_a_string_reason_matches_its_error();
    }

    /// Passes: a wrong reason leaves the call reverted.
    function check_a_wrong_reason_reverts() public {
        vm.expectRevert(bytes("other"));
        (bool ok,) = call(abi.encodeCall(Target.failsWith, ("nope")));
        assert(!ok);
    }

    function test_a_wrong_reason_reverts() public {
        check_a_wrong_reason_reverts();
    }

    /// Passes: a selector matches the custom error without arguments.
    function check_a_custom_error_matches_its_selector() public {
        vm.expectRevert(Target.Custom.selector);
        (bool ok,) = call(abi.encodeCall(Target.custom, ()));
        assert(ok);
    }

    function test_a_custom_error_matches_its_selector() public {
        check_a_custom_error_matches_its_selector();
    }

    /// Passes: a partial revert matches the selector, whatever the arguments.
    function check_a_partial_revert_matches_any_arguments(uint256 x) public {
        vm.expectPartialRevert(Target.WithArg.selector);
        (bool ok,) = call(abi.encodeCall(Target.withArg, (x)));
        assert(ok);
    }

    function test_a_partial_revert_matches_any_arguments() public {
        check_a_partial_revert_matches_any_arguments(3);
    }

    /// Fails for every x but 7: the revert data must match in full.
    function check_full_revert_data_must_match(uint256 x) public {
        vm.expectRevert(abi.encodeWithSelector(Target.WithArg.selector, 7));
        (bool ok,) = call(abi.encodeCall(Target.withArg, (x)));
        assert(ok);
    }

    function test_full_revert_data_must_match() public {
        check_full_revert_data_must_match(7);
    }

    /// Passes: the expected data may be symbolic too.
    function check_symbolic_expected_data_matches(uint256 x) public {
        vm.expectRevert(abi.encodeWithSelector(Target.WithArg.selector, x));
        (bool ok,) = call(abi.encodeCall(Target.withArg, (x)));
        assert(ok);
    }

    function test_symbolic_expected_data_matches() public {
        check_symbolic_expected_data_matches(3);
    }

    /// Fails wherever x and y differ.
    function check_symbolic_expected_data_differs(uint256 x, uint256 y) public {
        vm.expectRevert(abi.encodeWithSelector(Target.WithArg.selector, x));
        (bool ok,) = call(abi.encodeCall(Target.withArg, (y)));
        assert(ok);
    }

    /// Passes: a call that succeeds reverts with forge's message instead.
    function check_a_call_that_succeeds_reverts() public {
        vm.expectRevert();
        (bool ok, bytes memory data) = call(abi.encodeCall(Target.succeeds, ()));
        assert(!ok);
        bytes memory message =
            abi.encodeWithSignature("CheatcodeError(string)", "next call did not revert as expected");
        assert(keccak256(data) == keccak256(message));
    }

    function test_a_call_that_succeeds_reverts() public {
        check_a_call_that_succeeds_reverts();
    }

    /// Passes: a call to an account without code is judged too.
    function check_a_call_to_no_code_is_judged() public {
        vm.expectRevert();
        (bool ok,) = address(0x1234).call("");
        assert(!ok);
    }

    function test_a_call_to_no_code_is_judged() public {
        check_a_call_to_no_code_is_judged();
    }

    /// Passes: other cheats don't spend the expectation.
    function check_cheats_dont_spend_the_expectation() public {
        vm.expectRevert();
        vm.prank(address(0xbeef));
        (bool ok,) = call(abi.encodeCall(Target.fails, ()));
        assert(ok);
    }

    function test_cheats_dont_spend_the_expectation() public {
        check_cheats_dont_spend_the_expectation();
    }

    /// Passes: a second expectRevert before a call reverts, and the first still stands.
    function check_a_second_expectation_reverts() public {
        vm.expectRevert();
        (bool second,) = address(vm).call(abi.encodeWithSignature("expectRevert()"));
        assert(!second);
        (bool ok,) = call(abi.encodeCall(Target.fails, ()));
        assert(ok);
    }

    function test_a_second_expectation_reverts() public {
        check_a_second_expectation_reverts();
    }

    /// Fails for every x but 7, after a refused second expectRevert and a `console.log`, which
    /// leave the first standing, as the replay must agree.
    function check_console_and_refusal_leave_the_expectation(uint256 x) public {
        vm.expectRevert();
        (bool second, bytes memory why) = address(vm).call(abi.encodeWithSignature("expectRevert()"));
        bytes memory refusal = abi.encodeWithSignature(
            "CheatcodeError(string)",
            "vm.expectRevert: you must call another function prior to expecting a second revert"
        );
        require(!second && keccak256(why) == keccak256(refusal), "refusal");
        (bool logged,) = address(0x000000000000000000636F6e736F6c652e6c6f67).staticcall(
            abi.encodeWithSignature("log(string)", "hi")
        );
        require(logged, "console");
        (bool ok,) = call(abi.encodeCall(Target.fails, ()));
        require(ok, "expected revert");
        assert(x == 7);
    }

    function test_console_and_refusal_leave_the_expectation() public {
        check_console_and_refusal_leave_the_expectation(7);
    }

    /// Passes: a create that reverts as expected returns address 1.
    function check_a_reverting_create_is_caught() public {
        vm.expectRevert(bytes("no"));
        Deployed deployed = new Deployed(true);
        assert(address(deployed) == address(1));
    }

    function test_a_reverting_create_is_caught() public {
        check_a_reverting_create_is_caught();
    }

    /// Passes: the event emitted is the one expected.
    function check_an_expected_event_is_emitted(uint256 value) public {
        vm.expectEmit();
        emit Ping(1, value);
        (bool ok,) = call(abi.encodeCall(Target.ping, (1, value)));
        assert(ok);
    }

    function test_an_expected_event_is_emitted() public {
        check_an_expected_event_is_emitted(5);
    }

    /// Passes: an event with another topic fails the call, and the expectation stands for
    /// the next call, which meets it.
    function check_another_topic_fails_the_call() public {
        vm.expectEmit();
        emit Ping(1, 5);
        (bool ok, bytes memory data) = call(abi.encodeCall(Target.ping, (2, 5)));
        assert(!ok && data.length > 0);
        (ok,) = call(abi.encodeCall(Target.ping, (1, 5)));
        assert(ok);
    }

    function test_another_topic_fails_the_call() public {
        check_another_topic_fails_the_call();
    }

    /// Passes: topics not checked may differ; topic 0, the event, is always checked.
    function check_unchecked_topics_may_differ() public {
        vm.expectEmit(false, false, false, true);
        emit Ping(1, 5);
        (bool ok,) = call(abi.encodeCall(Target.ping, (2, 5)));
        assert(ok);
    }

    function test_unchecked_topics_may_differ() public {
        check_unchecked_topics_may_differ();
    }

    /// Fails for every value but 5: the data must match.
    function check_the_data_must_match(uint256 value) public {
        vm.expectEmit();
        emit Ping(1, 5);
        (bool ok,) = call(abi.encodeCall(Target.ping, (1, value)));
        assert(ok);
    }

    function test_the_data_must_match() public {
        check_the_data_must_match(5);
    }

    /// Passes: expected events are met in order.
    function check_events_are_met_in_order() public {
        vm.expectEmit();
        emit Ping(1, 2);
        vm.expectEmit();
        emit Pong(2);
        (bool ok,) = call(abi.encodeCall(Target.pingPong, (1, 2)));
        assert(ok);
    }

    function test_events_are_met_in_order() public {
        check_events_are_met_in_order();
    }

    /// Passes: an event from another emitter than the one expected fails the call.
    function check_the_emitter_must_match() public {
        vm.expectEmit(address(other));
        emit Ping(1, 2);
        (bool ok,) = call(abi.encodeCall(Target.ping, (1, 2)));
        assert(!ok);
        (ok,) = address(other).call(abi.encodeCall(Target.ping, (1, 2)));
        assert(ok);
    }

    function test_the_emitter_must_match() public {
        check_the_emitter_must_match();
    }
}

/// setUp meets its expectations, as damn-vulnerable-defi's challenges' do.
contract ExpectInSetUpTest is Cheats {
    event Ping(uint256 indexed id, uint256 value);

    Target internal target;

    function setUp() public {
        target = new Target();
        vm.expectEmit();
        emit Ping(1, 2);
        target.ping(1, 2);
        vm.expectRevert(Target.Custom.selector);
        target.custom();
    }

    /// Passes: setUp ran.
    function check_set_up_ran() public view {
        assert(address(target) != address(0));
    }

    function test_set_up_ran() public view {
        check_set_up_ran();
    }
}

/// setUp expects an event no call emits, so it reverts and every test is an error.
contract UnmetEmitInSetUpTest is Cheats {
    event Ping(uint256 indexed id, uint256 value);

    function setUp() public {
        vm.expectEmit();
        emit Ping(1, 2);
    }

    function check_set_up_ran() public pure {}
}

contract Limit {
    function above10(uint256 x) external pure {
        require(x > 10);
    }
}

/// An unmet expectation fails the test once its revert reaches the test's own frame, as
/// forge fails any test that reverts. Calls are high-level, so the revert bubbles up.
/// Checked against forge 1.8 with `test_` copies of these functions.
contract UnmetExpectTest is Cheats {
    event Ping(uint256 indexed id, uint256 value);

    Target internal target;
    Limit internal limit;

    function setUp() public {
        target = new Target();
        limit = new Limit();
    }

    /// FAIL for x > 10, where the call doesn't revert.
    function check_a_call_that_may_succeed(uint256 x) public {
        vm.expectRevert();
        limit.above10(x);
    }

    /// PASS: the call reverts on every input left.
    function check_a_call_that_always_reverts(uint256 x) public {
        vm.assume(x <= 10);
        vm.expectRevert();
        limit.above10(x);
    }

    /// FAIL for x != 7, where the revert's data differs.
    function check_the_revert_data_must_match(uint256 x) public {
        vm.expectRevert(abi.encodeWithSelector(Target.WithArg.selector, 7));
        target.withArg(x);
    }

    /// FAIL for value != 5, where the log's data differs.
    function check_the_emit_must_match(uint256 value) public {
        vm.expectEmit();
        emit Ping(1, 5);
        target.ping(1, value);
    }

    /// FAIL: the call emits nothing, so the test ends with the emit unmet.
    function check_an_emit_never_made() public {
        vm.expectEmit();
        emit Ping(1, 5);
        target.succeeds();
    }

    /// PASS: the emit is made.
    function check_an_emit_made(uint256 value) public {
        vm.assume(value == 5);
        vm.expectEmit();
        emit Ping(1, 5);
        target.ping(1, value);
    }
}
