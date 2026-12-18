// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Clamping: fuzzers need handlers that squeeze inputs into the range a call accepts, and a
// clamp can also hide the one value that matters. A deposit of exactly the cap mints one
// share too many. Unclamped, a fuzzer must guess 1000 among 2^256 values; clamped as a
// Recon handler would, it must hit 999 modulo 1000. The solver finds either.

contract Shares {
    uint256 public constant CAP = 1000;
    uint256 public totalAssets;
    uint256 public totalShares;

    function deposit(uint256 assets) external {
        require(assets > 0 && assets <= CAP);
        totalAssets += assets;
        totalShares += assets == CAP ? assets + 1 : assets;
    }
}

contract SharesHandler {
    Shares internal immutable shares;

    constructor(Shares target) {
        shares = target;
    }

    function deposit_clamped(uint256 assets) external {
        shares.deposit(1 + assets % shares.CAP());
    }
}

/// FAILs: deposit(1000), on the unclamped target.
/// @custom:halmos --invariant-depth 1
contract UnclampedTest {
    Shares internal shares;

    function setUp() public {
        shares = new Shares();
    }

    function invariant_backed() public view {
        assert(shares.totalShares() <= shares.totalAssets());
    }
}

/// FAILs too: deposit_clamped with an input 999 modulo 1000. The invariant is named as
/// Recon names properties.
/// @custom:halmos --invariant-depth 1
contract ClampedTest {
    Shares internal shares;
    SharesHandler internal handler;

    function setUp() public {
        shares = new Shares();
        handler = new SharesHandler(shares);
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function property_backed() public view {
        assert(shares.totalShares() <= shares.totalAssets());
    }
}
