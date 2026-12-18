// SPDX-License-Identifier: MIT
pragma solidity ^0.8.15;

import {Test94} from "./Inumi.t.sol";

// h/t https://x.com/shoucccc/status/1833957952866447756
// The token is deployed from the initcode of
// https://etherscan.io/tx/0xbbd2cd9790fb03c9551f65a7ca06431f9e450d82bc36517ee2c013b7b43330a8
//
// halmos finds this as check_inumi_k2 in two calls:
//     halmos_calldata_bytes_01 = 0x5d098b380000000000000000000000007fa9385be102ac3eac297483dd6233d62b3e149600...00 (100 bytes)
//     halmos_calldata_bytes_02 = 0xce31a06b000000000000000000000000000000000000000000000000000000000000000000...00 (100 bytes)
// [FAIL] check_inumi_k2() (paths: 1100, time: 62.23s (paths: 62.23s, models: 0.00s), bounds: [])

/// Forwards any calldata to the token, which has no artifact (it is deployed from raw
/// initcode), so the fuzzer can't target it directly. Its empty receive() fits in the
/// 2300 gas that `transfer` forwards, as the real backrun bot's did.
contract InumiHandler {
    address immutable target;

    constructor(address _target) {
        target = _target;
    }

    function anything(bytes calldata data) external {
        (bool success,) = target.call(data);
        require(success);
    }

    receive() external payable {}
}

/// Invariant-mode version of Inumi.t.sol's check: no sequence of calls should take the
/// token's ether.
contract Test94Invariant is Test94 {
    function setUp() public override {
        super.setUp();
        targetContract(address(new InumiHandler(targetAddr)));
    }

    function invariant_inumi_keeps_its_ether() external view {
        assert(targetAddr.balance >= 5 ether);
    }
}
