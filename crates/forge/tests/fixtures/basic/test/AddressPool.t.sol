// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Cheats} from "./Cheats.sol";

/// Records each address it was given, and whether that was from inside a callback.
contract Marks {
    address public immutable recovery;
    address public immutable bystander;
    address public immutable sender;
    mapping(address => bool) public hit;
    bool public freshHit;
    bool public nestedRecovery;

    constructor(address recovery_, address bystander_, address sender_) {
        recovery = recovery_;
        bystander = bystander_;
        sender = sender_;
    }

    function mark(address who, bool nested) external {
        hit[who] = true;
        if (nested && who == recovery) {
            nestedRecovery = true;
        }
        // No account the test knows of: not one with code, a precompile, address 0 or any
        // address the test made.
        if (
            who.code.length == 0 && uint160(who) > 0x100 && who != recovery && who != bystander
                && who != sender
        ) {
            freshHit = true;
        }
    }
}

/// Marks an address directly, or from inside `executeFromHere`'s callback.
contract PoolHandler is Cheats {
    Marks public immutable marks;
    bool internal inside;

    constructor(Marks marks_) {
        marks = marks_;
    }

    function mark(address who) external {
        marks.mark(who, inside);
    }

    function reenter() external {
        inside = true;
        svm.executeFromHere();
        inside = false;
    }
}

/// Address arguments come from the pool: a labelled account is in it, an unlabelled one
/// that exists isn't, nor is the cheat address; a contract is, and so is one fresh address.
contract AddressPoolTest is Cheats {
    address internal constant SENDER = address(0x5e4de2);
    address internal constant RECOVERY = address(0x4ec0);
    address internal constant BYSTANDER = address(0xb757);
    Marks internal marks;
    PoolHandler internal handler;

    function setUp() public {
        vm.label(RECOVERY, "recovery");
        // Both exist, without code; only the recovery account is labelled.
        vm.deal(RECOVERY, 1);
        vm.deal(BYSTANDER, 1);
        marks = new Marks(RECOVERY, BYSTANDER, SENDER);
        handler = new PoolHandler(marks);
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(handler);
    }

    function targetSenders() public pure returns (address[] memory list) {
        list = new address[](1);
        list[0] = SENDER;
    }

    function invariant_labelled_unmarked() public view {
        assert(!marks.hit(RECOVERY));
    }

    function invariant_labelled_unmarked_in_a_callback() public view {
        assert(!marks.nestedRecovery());
    }

    function invariant_contract_unmarked() public view {
        assert(!marks.hit(address(marks)));
    }

    function invariant_fresh_unmarked() public view {
        assert(!marks.freshHit());
    }

    // Holds: the bystander exists unlabelled, so it is neither in the pool nor fresh.
    function invariant_bystander_unmarked() public view {
        assert(!marks.hit(BYSTANDER));
    }

    // Holds: the cheat address is left out.
    function invariant_cheat_unmarked() public view {
        assert(!marks.hit(address(vm)));
    }
}
