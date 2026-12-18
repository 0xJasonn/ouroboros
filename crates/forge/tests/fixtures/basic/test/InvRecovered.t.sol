// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

// The runtime code of a `Poker { uint256 poked; function poke() { poked = 1; } }` that is not
// a contract of this project, so no artifact matches it once etched.
bytes constant POKER =
    hex"6080604052348015600f57600080fd5b506004361060325760003560e01c806318178358146037578063d1e89849146042575b600080fd5b60406001600055565b005b604a60005481565b60405190815260200160405180910390f3fea2646970667358221220d691b45b80e408eabea3d3a305d4ab0cd02f996c6027410f638ac6418a1be7d464736f6c63430008130033";

address constant ETCHED = address(0xC0DE);

struct FuzzSelector {
    address addr;
    bytes4[] selectors;
}

/// A target with an artifact, so the unnamed test has something to call.
contract InvRecoveredCounter {
    uint256 public count;

    function bump() external {
        count += 1;
    }
}

/// FAIL: the etched code has no artifact, but the test names it, so its ABI is recovered from
/// the bytecode and `poke()` is called.
contract InvRecoveredTargetTest is Cheats {
    function setUp() public {
        vm.etch(ETCHED, POKER);
    }

    function targetContracts() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = ETCHED;
    }

    function invariant_never_poked() public view {
        assert(vm.load(ETCHED, 0) == 0);
    }
}

/// PASS: the same etched code, unnamed, is no target, as in forge: only the counter is called.
contract InvRecoveredUnnamedTest is Cheats {
    function setUp() public {
        vm.etch(ETCHED, POKER);
        new InvRecoveredCounter();
    }

    function invariant_never_poked() public view {
        assert(vm.load(ETCHED, 0) == 0);
    }
}

/// FAIL: `targetSelectors` names the etched code's `poke()` by the selector its dispatcher
/// checks, which the recovered ABI must match, not the hash of the placeholder name.
contract InvRecoveredSelectorTest is Cheats {
    function setUp() public {
        vm.etch(ETCHED, POKER);
    }

    function targetSelectors() public pure returns (FuzzSelector[] memory list) {
        bytes4[] memory selectors = new bytes4[](1);
        selectors[0] = 0x18178358;
        list = new FuzzSelector[](1);
        list[0] = FuzzSelector(ETCHED, selectors);
    }

    function invariant_never_poked() public view {
        assert(vm.load(ETCHED, 0) == 0);
    }
}

/// FAIL: etched code with no dispatcher, from which no function is recovered, gets a raw call:
/// it stores 1 at slot 0 when the calldata is exactly 69 bytes (`CALLDATASIZE PUSH1 0x45 EQ
/// PUSH1 8 JUMPI STOP JUMPDEST PUSH1 1 PUSH1 0 SSTORE`).
contract InvRecoveredRawTest is Cheats {
    address constant RAW = address(0xC0DF);

    function setUp() public {
        vm.etch(RAW, hex"36604514600857005b6001600055");
    }

    function targetContracts() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = RAW;
    }

    function invariant_never_stored() public view {
        assert(vm.load(RAW, 0) == 0);
    }
}

/// Code that stores only for calldata longer than a raw call's 1028 bytes: CALLDATASIZE >
/// 0x404 jumps to the store. A raw call's length is bounded, so nothing reaches it.
contract InvRecoveredRawBoundTest is Cheats {
    address constant RAW = address(0xC0DF);

    function setUp() public {
        vm.etch(RAW, hex"3661040410600957005b6001600055");
    }

    function targetContracts() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = RAW;
    }

    function invariant_never_stored() public view {
        assert(vm.load(RAW, 0) == 0);
    }
}

/// PASS: a call into the etched code, which no artifact maps to source, so a flame graph names
/// its frame by the selector whose dispatcher entry the call reached.
contract EtchedCallTest is Cheats {
    function setUp() public {
        vm.etch(ETCHED, POKER);
    }

    function check_poke_runs() public {
        (bool ok,) = ETCHED.call(abi.encodeWithSelector(0x18178358));
        assert(ok);
    }
}
