// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// Morpho's createMarket gates: a rate model and a ratio must each be a key an owner enabled,
/// checked in turn. Both are worked out at run time, so no constant or account gives them.
contract Registry {
    mapping(address => bool) public irms;
    mapping(uint256 => bool) public lltvs;
    bool public opened;

    constructor(address irm, uint256 lltv) {
        irms[irm] = true;
        lltvs[lltv] = true;
    }

    function open(address irm, uint256 lltv) external {
        require(irms[irm]);
        require(lltvs[lltv]);
        opened = true;
    }
}

/// Another contract's mappings at the same slots, filled first: their keys are its own, so they
/// must not fill the registry's.
contract Decoy {
    mapping(address => bool) internal irms;
    mapping(uint256 => bool) internal lltvs;

    constructor() {
        for (uint256 i = 1; i <= 16; i++) {
            irms[address(uint160(i))] = true;
            lltvs[i] = true;
        }
    }
}

/// FAILs at depth 1: open with the keys setUp enabled, which only its writes show.
/// @custom:halmos --invariant-depth 1
contract KeyedTest {
    Registry internal registry;

    function setUp() public {
        new Decoy();
        address irm = address(uint160(uint256(keccak256(abi.encode(address(this), "irm")))));
        uint256 lltv = uint256(keccak256(abi.encode(address(this), "lltv"))) % 1e18;
        registry = new Registry(irm, lltv);
    }

    function invariant_closed() public view {
        assert(!registry.opened());
    }
}
