// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

interface Drips {
    function dripped() external view returns (bool);
}

/// Names a proxy only the fork holds, which setUp never touches: an EIP-1967 proxy in front of
/// `basic`'s `Drip`, neither with an artifact here. FAIL: `drip()`, which only the
/// implementation has, called at the proxy.
contract ForkProxyTargetTest {
    address constant PROXY = address(0xD71B1);

    function targetContracts() public pure returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = PROXY;
    }

    function invariant_never_dripped() public view {
        assert(!Drips(PROXY).dripped());
    }
}
