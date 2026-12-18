// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

struct Params {
    address loanToken;
    address collateralToken;
    address oracle;
    address irm;
    uint256 lltv;
}

/// Morpho's market gate: a market is the hash of its whole parameter struct, and every call
/// but `create` takes the struct and needs its market to exist. A loud one emits the struct
/// of each market it creates, as Morpho does.
contract Markets {
    event Created(bytes32 indexed id, Params params);

    mapping(bytes32 => bool) public created;
    mapping(address => bool) public irms;
    mapping(uint256 => bool) public lltvs;
    bool public borrowed;
    bool internal immutable loud;

    constructor(address irm, uint256 lltv, bool loud_) {
        irms[irm] = true;
        lltvs[lltv] = true;
        loud = loud_;
    }

    function create(Params memory params) external {
        require(irms[params.irm] && lltvs[params.lltv]);
        bytes32 id = keccak256(abi.encode(params));
        require(!created[id]);
        created[id] = true;
        if (loud) emit Created(id, params);
    }

    function borrow(Params memory params) external {
        require(created[keccak256(abi.encode(params))]);
        borrowed = true;
    }
}

contract Token {}

/// FAILs at depth 1: borrow from the market setUp created, whose struct only setUp's event
/// shows.
/// @custom:halmos --invariant-depth 1
contract MarketSetUpTest {
    Markets internal markets;

    function setUp() public {
        address irm = address(new Token());
        markets = new Markets(irm, 0.77e18, true);
        markets.create(Params(address(new Token()), address(new Token()), address(new Token()), irm, 0.77e18));
    }

    function invariant_unborrowed() public view {
        assert(!markets.borrowed());
    }
}

/// FAILs at depth 2: create a market with the enabled rate model and ratio, then borrow
/// from it with the same struct, which only the call to `create` shows.
/// @custom:halmos --invariant-depth 2
contract MarketCreatedTest {
    Markets internal markets;

    function setUp() public {
        new Token();
        new Token();
        new Token();
        markets = new Markets(address(new Token()), 0.77e18, false);
    }

    function invariant_unborrowed() public view {
        assert(!markets.borrowed());
    }
}
