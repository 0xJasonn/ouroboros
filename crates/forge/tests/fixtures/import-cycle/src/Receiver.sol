// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// `Token` through the cycle, as `Vault.sol` imports it.
import {Token, Vault} from "./Vault.sol";

contract Receiver {
    Vault public immutable vault;

    constructor(Vault vault_) {
        vault = vault_;
    }
}
