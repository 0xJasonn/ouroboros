// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// A `vm.assume` holds on the whole path wherever it is called, as in halmos and forge
/// --symbolic: where its condition fails the path is dropped, even inside a call the test
/// catches. Concrete forge differs: there only that call reverts, with `FOUNDRY::ASSUME`,
/// so `test_` copies of the first and third tests fail under it.
contract CaughtAssumeTest is Cheats {
    function reject(uint256 x) external pure {
        vm.assume(x < 10);
    }

    function check_caught_assume_holds(uint256 x) public view {
        try this.reject(x) {} catch {}
        assert(x < 10);
    }

    function check_uncaught_assume_holds(uint256 x) public view {
        this.reject(x);
        assert(x < 10);
    }

    function check_caught_assume_never_reverts(uint256 x) public view {
        try this.reject(x) {}
        catch {
            assert(false);
        }
    }

    function check_caught_assume_keeps_the_paths_it_allows(uint256 x) public view {
        try this.reject(x) {} catch {}
        assert(x != 5);
    }
}
