// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Vault, Token} from "../src/Vault.sol";

contract ReceiverTest {
    // Only `Vault` of the cycle: forge 1.9.0 compiles the cycle when the test also
    // deploys `Receiver`.
    function check_deploys() public {
        Token token = new Token();
        Vault vault = new Vault(token);
        assert(address(vault.token()) == address(token));
    }
}
