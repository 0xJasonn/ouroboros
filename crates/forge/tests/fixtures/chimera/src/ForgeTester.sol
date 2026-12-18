// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

import {CryticTester} from "./CryticTester.sol";

/// forge-std's `Test` marker, as Recon's testers inherit it when their `Setup` does.
abstract contract Test {
    bool public IS_TEST = true;
}

/// A tester that is a forge test too: the fuzzers run it all the same.
contract ForgeTester is Test, CryticTester {}
