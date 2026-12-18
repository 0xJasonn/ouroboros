// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// The cheat accounts' code and code hashes, as forge (and halmos, for svm) give them.
contract CodeHashTest is Cheats {
    /// Passes: forge gives the cheatcode account one byte of code and a fixed hash.
    function check_cheatcode_account() public view {
        assert(address(vm).code.length == 1);
        assert(address(vm).codehash == 0xb0450508e5a2349057c3b4c9c84524d62be4bb17e565dbe2df34725a26872291);
    }

    function test_cheatcode_account() public view {
        check_cheatcode_account();
    }

    /// Passes: halmos gives svm's account code, so calls pass Solidity's check, but no hash.
    function check_svm_account() public view {
        assert(address(svm).code.length == 1);
        assert(address(svm).codehash == 0);
    }

    /// Fails, which the replay confirms only with the same hash in evm2.
    function check_cheatcode_hash_differs(bytes32 h) public view {
        assert(address(vm).codehash != h);
    }
}
