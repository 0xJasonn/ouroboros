// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// A bug only two calls inside one transaction reach: multicall delegatecalls the contract
// itself, so each call it makes sees the transaction's msg.value, and deposit credits it
// once per call (as in the SushiSwap MISO auction). Called on its own, deposit is sound.

contract Pool {
    uint256 public credited;
    mapping(address => uint256) public balanceOf;

    function deposit() external payable {
        balanceOf[msg.sender] += msg.value;
        credited += msg.value;
    }

    function multicall(bytes[] calldata calls) external payable {
        for (uint256 i = 0; i < calls.length; i++) {
            (bool ok,) = address(this).delegatecall(calls[i]);
            require(ok);
        }
    }
}

/// FAILs in one multicall of two deposits, sent a value above 0 by a sender that holds it:
/// payable targets are sent value, as in forge. An array of length 2, each call 4 bytes or
/// more. The default lengths find it too, but 1024-byte calls take ten times as long.
/// @custom:halmos --invariant-depth 1 --default-bytes-lengths 4,65
contract MulticallTest {
    Pool internal pool;

    function setUp() public {
        pool = new Pool();
    }

    function invariant_backed() public view {
        assert(address(pool).balance >= pool.credited());
    }
}
