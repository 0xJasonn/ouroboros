// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Receiver} from "./Receiver.sol";
import {Token} from "./Token.sol";

contract Vault {
    Token public immutable token;

    constructor(Token token_) {
        token = token_;
    }

    function pay(Receiver receiver) external pure returns (address) {
        return address(receiver);
    }
}
