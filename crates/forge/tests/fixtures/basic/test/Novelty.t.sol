// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Each call writes the next entry of `log`, on one path with no branch to take: once the
/// coverage kept a call, the next one writes nothing new, as `log`'s entries count as one.
contract NoveltyLog {
    uint256 public next;
    mapping(uint256 => uint256) public log;

    function push() external {
        log[next] = 1;
        next += 1;
    }
}

/// A probe's setUp state for `tests/fuzz.rs`; it has no properties.
contract NoveltyTest {
    NoveltyLog internal target;

    function setUp() public {
        target = new NoveltyLog();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(target);
    }
}
