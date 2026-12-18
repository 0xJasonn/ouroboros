// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Counter {
    uint256 public count;

    constructor(uint256 start) {
        count = start;
    }

    function add(uint256 n) external {
        count += n;
    }

    function addUnchecked(uint256 n) external {
        unchecked {
            count += n;
        }
    }
}
