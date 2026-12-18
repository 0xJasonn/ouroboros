// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

import {CryticTester} from "./CryticTester.sol";

/// A tester only ouroboros runs, in place of the `CryticTester` it inherits.
contract OuroborosTester is CryticTester {}
