// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Reaches stage 2 only through `step(7)` and then `finish` with 65 bytes.
contract Stages {
    uint256 public stage;

    function step(uint256 x) external {
        if (stage == 0 && x == 7) stage = 1;
    }

    function finish(bytes memory data) external {
        if (stage == 1 && data.length == 65) stage = 2;
    }

    function peek() external view returns (uint256) {
        return stage;
    }
}

/// Returns its calldata from the fallback, and nothing from `receive`.
contract Echo {
    fallback(bytes calldata input) external payable returns (bytes memory) {
        return input;
    }

    receive() external payable {}
}

/// A function next to a fallback, which returns nothing.
contract WithFallback {
    uint256 calls;

    function one() external returns (uint256) {
        calls += 1;
        return 1;
    }

    fallback() external {}
}

contract NoFunctions {}

contract CreateCalldataTest is Cheats {
    Stages stages;

    function setUp() public {
        stages = new Stages();
    }

    /// FAIL: `step(7)`, then `finish` with 65 bytes, picked by name and then by address.
    function check_two_calls_reach_stage_two() public {
        (bool ok,) = address(stages).call(svm.createCalldata("Stages"));
        vm.assume(ok);
        (ok,) = address(stages).call(svm.createCalldata(address(stages)));
        vm.assume(ok);
        assert(stages.stage() != 2);
    }

    /// BOUNDED: one call reaches stage 1 at most.
    function check_one_call_stays_below_two() public {
        (bool ok,) = address(stages).call(svm.createCalldata("CreateCalldata.t.sol", "Stages"));
        vm.assume(ok);
        assert(stages.stage() < 2);
    }

    /// BOUNDED: view functions are left out by default.
    function check_views_are_left_out() public pure {
        bytes memory data = svm.createCalldata("Stages");
        assert(bytes4(data) != Stages.peek.selector);
    }

    /// FAIL: and picked when asked for.
    function check_views_when_asked() public pure {
        bytes memory data = svm.createCalldata("Stages", true);
        assert(bytes4(data) != Stages.peek.selector);
    }

    /// BOUNDED: the fallback echoes any calldata, and `receive` gets the empty one.
    function check_fallback_and_receive() public {
        Echo echo = new Echo();
        bytes memory data = svm.createCalldata("Echo");
        (bool ok, bytes memory returned) = address(echo).call(data);
        assert(ok);
        assert(keccak256(returned) == keccak256(data));
    }

    /// BOUNDED: `one()`, or the fallback with a selector that isn't `one()`'s.
    function check_fallback_selector_is_no_function() public {
        WithFallback target = new WithFallback();
        (bool ok,) = address(target).call(svm.createCalldata("WithFallback"));
        assert(ok);
    }

    /// STUCK: no artifact has this name.
    function check_unknown_name() public pure {
        svm.createCalldata("Nowhere");
    }

    /// STUCK: nothing is deployed there.
    function check_no_code() public pure {
        svm.createCalldata(address(0xbeef));
    }

    /// STUCK: nothing to call.
    function check_no_functions() public pure {
        svm.createCalldata("NoFunctions");
    }

    /// FAIL: no artifact carries the etched code, so its ABI is recovered from the bytecode
    /// (as `--target` does) and `createCalldata` finds `poke()`, whose call sets slot 0. The
    /// runtime bytecode of a `Poker { uint256 poked; function poke() { poked = 1; } }` that is
    /// not a contract of this project, so no artifact matches it.
    function check_etched_code_recovers_a_call() public {
        address target = address(0xC0DE);
        vm.etch(
            target,
            hex"6080604052348015600f57600080fd5b506004361060325760003560e01c806318178358146037578063d1e89849146042575b600080fd5b60406001600055565b005b604a60005481565b60405190815260200160405180910390f3fea2646970667358221220d691b45b80e408eabea3d3a305d4ab0cd02f996c6027410f638ac6418a1be7d464736f6c63430008130033"
        );
        (bool ok,) = target.call(svm.createCalldata(target));
        vm.assume(ok);
        assert(vm.load(target, 0) == bytes32(0));
    }

    /// FAIL: etched code with no artifact and no dispatcher, so no function is recovered, but
    /// raw calldata is offered: the code stores 1 at slot 0 when the calldata is 69 bytes,
    /// a selector and 65 free bytes (`CALLDATASIZE PUSH1 0x45 EQ PUSH1 8 JUMPI STOP JUMPDEST
    /// PUSH1 1 PUSH1 0 SSTORE`).
    function check_etched_code_without_functions() public {
        address target = address(0xC0DF);
        vm.etch(target, hex"36604514600857005b6001600055");
        (bool ok,) = target.call(svm.createCalldata(target));
        vm.assume(ok);
        assert(vm.load(target, 0) == bytes32(0));
    }
}
