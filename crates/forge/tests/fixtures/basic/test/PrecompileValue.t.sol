// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Value sent to a precompile whose call fails comes back, as from any failed call. From
/// halmos parity probes; forge 1.8 refunds it.
contract PrecompileValueTest is Cheats {
    address internal constant SENDER = address(0xabcd);

    /// PASS: BN254 pairing (0x08) fails on one byte of input, and the sender keeps its wei.
    function check_a_failed_precompile_call_gives_the_value_back(uint96 amount) public {
        vm.deal(SENDER, type(uint96).max);
        uint256 before = SENDER.balance;
        vm.prank(SENDER);
        (bool ok,) = address(0x08).call{value: amount}(hex"01");
        assert(!ok && SENDER.balance == before);
    }

    /// FAIL for any amount but 0: identity (0x04) succeeds, and keeps what it was sent.
    function check_a_successful_precompile_call_keeps_the_value(uint96 amount) public {
        vm.deal(SENDER, type(uint96).max);
        uint256 before = SENDER.balance;
        vm.prank(SENDER);
        (bool ok,) = address(0x04).call{value: amount}(hex"01");
        assert(ok && SENDER.balance == before);
    }
}
