// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract Shapes {
    struct Position {
        uint128 debt;
        int64 health;
        bool open;
        mapping(uint256 => Position) children;
    }

    struct Pair {
        uint128 first;
        uint256 second;
    }

    uint256 public total;
    uint128 public low;
    int64 public signedPart;
    bool public flag;
    address public owner;
    mapping(address => Position) public positions;
    mapping(uint256 => mapping(address => uint96)) public nested;
    uint256[] public list;
    uint8[3] public fixedList;
    string public name;
    Pair internal pair;
}
