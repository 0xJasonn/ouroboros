// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

interface Vm {
    function prank(address sender) external;
}

/// A rate model the lender calls when a market opens: only a deployed one answers 1, where an
/// account with no code reverts and a precompile answers with something else.
contract RateModel {
    function borrowRate() external pure returns (uint256) {
        return 1;
    }
}

/// Morpho's market creation: the owner enables rate models and ratios, and a market needs an
/// enabled rate model that answers, as Morpho calls `IIrm(irm).borrowRate`, and an enabled
/// ratio. Markets differ by their ratio, as Morpho's do.
contract Lender {
    address public immutable owner;
    mapping(address => bool) internal isIrmEnabled;
    mapping(uint256 => bool) internal isLltvEnabled;
    mapping(uint256 => bool) internal hasMarket;
    uint256 public markets;

    constructor(address owner_) {
        owner = owner_;
    }

    function enableIrm(address irm) external {
        require(msg.sender == owner);
        require(!isIrmEnabled[irm]);
        isIrmEnabled[irm] = true;
    }

    function enableLltv(uint256 lltv) external {
        require(msg.sender == owner);
        require(!isLltvEnabled[lltv]);
        require(lltv < 1e18);
        isLltvEnabled[lltv] = true;
    }

    function createMarket(address irm, uint256 lltv) external {
        require(isIrmEnabled[irm]);
        require(isLltvEnabled[lltv]);
        require(!hasMarket[lltv]);
        require(RateModel(irm).borrowRate() == 1);
        hasMarket[lltv] = true;
        markets += 1;
    }
}

/// A Recon tester of the Morpho harness with a barebones setup: nothing is enabled, so the
/// campaign must enable the rate model and two ratios while the owner (the tester, the first
/// actor) acts, then open a market with each. Junk rate models it enables fill the
/// `isIrmEnabled` keys beside the one that answers.
contract LenderTester {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    Lender internal lender;
    RateModel internal model;
    address[] internal actors;
    address internal actor;

    /// The fuzzers fund the tester as they deploy it (`balanceContract`).
    constructor() payable {
        lender = new Lender(address(this));
        model = new RateModel();
        actors.push(address(this));
        actors.push(address(0x10000));
        actors.push(address(0x20000));
        actor = address(this);
    }

    modifier asActor() {
        vm.prank(actor);
        _;
    }

    function switchActor(uint256 entropy) public {
        actor = actors[entropy % actors.length];
    }

    function lender_enableIrm(address irm) public asActor {
        lender.enableIrm(irm);
    }

    function lender_enableLltv(uint256 lltv) public asActor {
        lender.enableLltv(lltv);
    }

    /// FAILS once a second market opens.
    function lender_createMarket(address irm, uint256 lltv) public asActor {
        lender.createMarket(irm, lltv);
        assert(lender.markets() < 2);
    }
}
