// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// `poke` marks itself poked, then returns early when `by` is 0, and otherwise writes
/// `last = 1 + by`, which at 0 is what `last` already holds: the early path's state is the
/// other's with `by` at 0, and neither is the state before.
contract Accrual {
    uint256 public last = 1;
    bool public poked;

    function poke(uint256 by) external {
        require(by < 1e18);
        poked = true;
        if (by == 0) return;
        last = 1 + by;
    }
}

/// With sibling merging, `poke`'s two states are one.
contract InstanceSiblingsTest {
    Accrual internal accrual;

    function setUp() public {
        accrual = new Accrual();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(accrual);
    }

    function invariant_last_is_positive() public view {
        assert(accrual.last() > 0);
    }
}

/// At 0, `poke` marks `zeroed`, which the other side never writes: the early path's state is
/// not the other's with `by` at 0, so the two stay apart.
contract Zeroed {
    uint256 public last = 1;
    bool public zeroed;

    function poke(uint256 by) external {
        require(by < 1e18);
        if (by == 0) {
            zeroed = true;
            return;
        }
        last = 1 + by;
    }
}

/// FAILs at `poke(0)`, merged or not.
contract ZeroedSiblingsTest {
    Zeroed internal zeroed;

    function setUp() public {
        zeroed = new Zeroed();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(zeroed);
    }

    function invariant_never_zeroed() public view {
        assert(!zeroed.zeroed());
    }
}

/// As `Accrual`, but at a key the caller picks, as Morpho's `market[id].lastUpdate`: only
/// the two accounts set up pass the guard, and at 0 the write puts back the 1 each holds.
/// Only a proof shows that, the key being symbolic.
contract Ledger {
    mapping(address => uint256) public last;
    bool public poked;

    constructor() {
        last[address(0x1234)] = 1;
        last[address(0x5678)] = 1;
    }

    function poke(address who, uint256 by) external {
        require(by < 1e18 && last[who] != 0);
        poked = true;
        if (by == 0) return;
        last[who] = 1 + by;
    }
}

/// With sibling merging, `poke`'s two states are one.
contract KeyedSiblingsTest {
    Ledger internal ledger;

    function setUp() public {
        ledger = new Ledger();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(ledger);
    }

    function invariant_poked_or_not() public view {
        assert(ledger.last(address(0)) == 0);
    }
}
