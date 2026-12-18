// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Owned} from "../src/Owned.sol";

interface Vm {
  function prank(address sender) external;
}

/// A symbolic immutable makes the code bytes after each patched `PUSH20` symbolic: the
/// `JUMPDEST`s past them must still be found.
contract OwnedTest {
  Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

  function check_set(address who, uint256 v) public {
    Owned o = new Owned(who);
    vm.prank(who);
    o.set(v);
    assert(o.value() == v);
    assert(o.OWNER() == who);
  }

  /// Fails only if execution gets past the immutable: a missing `JUMPDEST` would revert
  /// `set`, and a reverting path passes.
  function check_reaches_past_the_immutable(address who, uint256 v) public {
    Owned o = new Owned(who);
    vm.prank(who);
    o.set(v);
    assert(o.OWNER() != who || o.value() != v);
  }
}
