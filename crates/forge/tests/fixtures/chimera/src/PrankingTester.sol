// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

interface PrankVm {
    function prank(address) external;
    function startPrank(address) external;
    function stopPrank() external;
}

contract Owned {
    address public last;

    function touch() external {
        last = msg.sender;
    }
}

/// A tester in assertion mode whose handler pranks, as Recon's `asActor` handlers do: its
/// repro must still replay in forge, which refuses `vm.startPrank` under a single `vm.prank`
/// and a single `vm.prank` under `vm.startPrank`.
contract PrankingTester {
    PrankVm internal constant vm = PrankVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Owned internal owned = new Owned();
    bool internal stepped;
    bool internal nudged;

    constructor() payable {}

    function step() public {
        vm.startPrank(address(0xbeef));
        owned.touch();
        vm.stopPrank();
        stepped = owned.last() == address(0xbeef);
    }

    /// The same with a prank for one call, once `step()` has run.
    function nudge() public {
        vm.prank(address(0xcafe));
        owned.touch();
        nudged = stepped && owned.last() == address(0xcafe);
    }

    /// FAILS once `step()` and then `nudge()` have run, with 7.
    function check(uint256 v) public view {
        assert(!(nudged && v == 7));
    }
}
