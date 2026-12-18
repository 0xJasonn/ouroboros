// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Cheats} from "./Cheats.sol";

/// forge keeps a prank for each call depth, and `stopPrank` ends only its own depth's: each
/// `check_` passes as its `test_` twin does in forge 1.9.0, with `isolate` on and off.

contract PokeTarget {
    address public last;

    function poke() external {
        last = msg.sender;
    }
}

/// Pranks its own calls, as halmos-helpers' actor fallback does.
contract PrankingHelper is Cheats {
    function pokeAsThenStop(PokeTarget target, address who) external {
        vm.startPrank(who);
        target.poke();
        vm.stopPrank();
    }

    function startOnly(address who) external {
        vm.startPrank(who);
    }

    function poke(PokeTarget target) external {
        target.poke();
    }
}

contract NestedPrankTest is Cheats {
    address internal constant ALICE = address(0xa11ce);
    address internal constant BOB = address(0xb0b);
    PokeTarget internal target;
    PrankingHelper internal helper;

    function setUp() public {
        target = new PokeTarget();
        helper = new PrankingHelper();
    }

    function check_an_inner_stop_keeps_the_outer_prank() public {
        vm.startPrank(ALICE);
        helper.pokeAsThenStop(target, BOB);
        assert(target.last() == BOB);
        target.poke();
        assert(target.last() == ALICE);
        vm.stopPrank();
        target.poke();
        assert(target.last() == address(this));
    }

    /// A startPrank a deeper frame leaves applies to that contract's next call from there.
    function check_a_prank_left_deeper_stays() public {
        helper.startOnly(BOB);
        helper.poke(target);
        assert(target.last() == BOB);
        target.poke();
        assert(target.last() == address(this));
    }

    /// The outer startPrank is in force in the inner frame, so a single prank there is refused.
    function check_a_single_prank_inside_a_start_prank_is_refused() public {
        vm.startPrank(ALICE);
        try this.singleInside() {
            assert(false);
        } catch (bytes memory reason) {
            assert(
                keccak256(reason)
                    == keccak256(
                        abi.encodeWithSignature(
                            "CheatcodeError(string)",
                            "vm.prank: cannot override an ongoing prank with a single vm.prank; use vm.startPrank to override the current prank"
                        )
                    )
            );
        }
    }

    function singleInside() external {
        vm.prank(BOB);
    }

    /// Fails only if the replay refuses the inner single prank as the engine does.
    function check_the_replay_refuses_a_single_prank_inside(uint256 v) public {
        vm.startPrank(ALICE);
        try this.singleInside() {
            revert();
        } catch {}
        assert(v != 7);
    }

    /// Fails only if the replay keeps the outer prank as the engine does.
    function check_the_replay_follows_nested_pranks(uint256 v) public {
        vm.startPrank(ALICE);
        helper.pokeAsThenStop(target, BOB);
        target.poke();
        if (target.last() != ALICE) revert();
        assert(v != 9);
    }
}
