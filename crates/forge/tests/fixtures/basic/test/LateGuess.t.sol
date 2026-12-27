// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Checks the selector where its ABI puts the bytes, and runs the bytes where their offset says.
contract Smuggled {
    uint256 public ran;

    function execute(address, bytes calldata data) external {
        bytes4 selector;
        assembly {
            selector := calldataload(100)
        }
        require(selector == 0x11223344);
        // Thousands of paths where the bytes are where they belong.
        for (uint256 i = 4; i < 18; i++) {
            if (uint8(data[i]) & 1 == 1) ran++;
        }
        if (bytes4(data[:4]) == 0x55667788) ran = 1000;
    }
}

contract LateGuessTest is Cheats {
    Smuggled smuggled = new Smuggled();

    /// FAIL: the bytes sit past where the check looks, which the search guesses last.
    function check_smuggled_bytes_are_reached() public {
        bytes memory raw = svm.createBytes(320, "raw");
        (bool ok,) = address(smuggled).call(abi.encodePacked(Smuggled.execute.selector, raw));
        ok;
        assert(smuggled.ran() < 1000);
    }

    /// FAIL: only 77 fails, which isn't the value the search first tries for the large term.
    function check_another_value_of_a_large_operand(uint256 x, uint256 y) public pure {
        uint256 term = x;
        unchecked {
            for (uint256 i = 1; i < 200; i++) {
                term = (term ^ (term >> i)) + (y ^ i);
            }
            term = term * (y | 1);
        }
        assert(x != 77 || term == 1);
    }
}

contract SymbolicSelectorTest is Cheats {
    /// PASS: the last byte of `assume(bool)`'s selector is one of three values.
    function check_a_cheat_with_a_symbolic_selector_byte() public {
        bytes memory last = svm.createBytes(1, "last");
        vm.assume(uint8(last[0]) >= 0x61 && uint8(last[0]) <= 0x63);
        (bool ok,) = address(vm).call(abi.encodePacked(hex"4c63e5", last, uint256(1)));
        assert(ok == (last[0] == 0x62));
    }
}

/// Its first function has more paths than any search ends; only `spot` can break it.
contract CrowdedFirst {
    uint256 public total;
    bool public broken;

    function crowd(uint256 bits) external virtual {
        for (uint256 i = 0; i < 64; i++) {
            if (bits >> i & 1 == 1) total += i;
        }
    }

    /// Needs both sides of a branch, so a search that has run out of paths misses it.
    function spot(uint256 bits) external virtual {
        uint256 seen = 1;
        for (uint256 i = 0; i < 4; i++) {
            if (bits >> i & 1 == 1) {
                total++;
                seen = seen * 2 + 1;
            } else {
                seen = seen * 2;
            }
        }
        if (seen == 21) broken = true;
    }
}

contract FairFunctionsTest is Cheats {
    CrowdedFirst target = new CrowdedFirst();

    /// FAIL: `spot` gets its turns while `crowd` goes on.
    function check_no_function_breaks_it() public {
        (bool ok,) = address(target).call(svm.createCalldata("CrowdedFirst"));
        ok;
        assert(!target.broken());
    }

    /// FAIL: as above, where only the target's own dispatcher tells the functions apart.
    function check_no_raw_call_breaks_it() public {
        (bool ok,) = address(target).call(svm.createBytes(36, "raw"));
        ok;
        assert(!target.broken());
    }
}

/// One call of thousands of paths, the first of which break the invariant.
contract ManyPaths {
    bool public broken;
    uint256 public total;

    function run(uint256 bits) external {
        broken = true;
        for (uint256 i = 0; i < 12; i++) {
            if (bits >> i & 1 == 1) total += 1 << i;
        }
    }
}

contract EarlyBatchInvariantTest {
    ManyPaths paths = new ManyPaths();

    function invariant_holds() public view {
        assert(!paths.broken());
    }
}

/// As `CrowdedFirst`, but `spot` needs a call before it.
contract CrowdedSecond is CrowdedFirst {
    bool public opened;

    function open() external {
        opened = true;
    }

    /// Leaves no states for the next call to start from.
    function crowd(uint256 bits) external override {
        for (uint256 i = 0; i < 64; i++) {
            if (bits >> i & 1 == 1) total += i;
        }
        revert();
    }

    /// Named to come after `crowd`, and to need both sides of a branch.
    function spotOpened(uint256 bits) external {
        require(opened);
        uint256 seen = 1;
        for (uint256 i = 0; i < 4; i++) {
            if (bits >> i & 1 == 1) {
                total++;
                seen = seen * 2 + 1;
            } else {
                seen = seen * 2;
            }
        }
        if (seen == 21) broken = true;
    }

    function spot(uint256) external pure override {}
}

contract CrowdCaller is Cheats {
    CrowdedSecond immutable target;

    constructor(CrowdedSecond called) {
        target = called;
    }

    function transact() external {
        (bool ok,) = address(target).call(svm.createCalldata("CrowdedSecond"));
        require(ok);
    }
}

contract FairSecondCallTest {
    CrowdedSecond target = new CrowdedSecond();
    CrowdCaller caller = new CrowdCaller(target);

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(caller);
    }

    /// FAIL: `open`, then `spotOpened`, which gets its turns while `crowd` goes on.
    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}
