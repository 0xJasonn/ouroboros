// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `poke` breaks the gate with the key `arm` stored, plus 7, three days after `arm` at the
/// earliest: a call that gets past its `require` waited first. The directed calls answer a
/// poke that missed with the guess its comparison names, rerun from the state that poke ran
/// from; that rerun must wait as the poke did, or the counterexample leaves the wait out and
/// the replay's poke reverts.
contract WaitGate {
    uint256 public opensAt;
    uint256 internal key;
    uint256 public pokes;
    bool public broken;

    function arm(uint256 seed) external {
        if (opensAt == 0) {
            opensAt = block.timestamp + 3 days;
            key = uint256(keccak256(abi.encode(seed)));
        }
    }

    function poke(uint256 guess) external {
        require(opensAt != 0 && block.timestamp >= opensAt);
        pokes++;
        unchecked {
            if (guess == key + 7) {
                broken = true;
            }
        }
    }
}

contract WaitDirectedTest {
    WaitGate internal gate;

    function setUp() public {
        gate = new WaitGate();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(gate);
    }

    function invariant_unbroken() public view {
        assert(!gate.broken());
    }
}
