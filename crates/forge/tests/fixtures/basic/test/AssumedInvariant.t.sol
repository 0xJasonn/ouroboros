// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// One cold SSTORE, more than 3,000 gas.
contract Burner {
    uint256 public stored;

    function store() external {
        stored = 1;
    }
}

abstract contract StoresWithTooLittle {
    Burner internal burner = new Burner();

    function stores() internal returns (bool ok) {
        (ok,) = address(burner).call{gas: 3000}(abi.encodeCall(Burner.store, ()));
    }
}

/// BOUNDED (call gas) though the search closes: the invariant's own call runs as if its gas
/// were enough. forge FAILs it.
contract AssumedGasInvariantTest is StoresWithTooLittle {
    function invariant_stores() public {
        assert(stores());
    }
}

/// BOUNDED (call gas): the assumption is `afterInvariant`'s.
contract AssumedGasAfterInvariantTest is StoresWithTooLittle {
    function invariant_true() public pure {}

    function afterInvariant() public {
        assert(stores());
    }
}

/// BOUNDED (call gas), both: the assumption is `setUp`'s. forge FAILs the invariant.
contract AssumedGasSetUpTest is StoresWithTooLittle {
    bool internal stored;

    function setUp() public {
        stored = stores();
    }

    function check_stored() public view {
        assert(stored);
    }

    function invariant_stored() public view {
        assert(stored);
    }
}

/// BOUNDED (call gas): the assumption is the constructor's, and there is no `setUp`.
contract AssumedGasConstructorTest is StoresWithTooLittle {
    bool internal stored;

    constructor() {
        stored = stores();
    }

    function invariant_stored() public view {
        assert(stored);
    }
}

contract Box {
    uint256 public value;

    function put(uint256 to) external {
        value = to;
    }
}

/// BOUNDED (preimage): the invariant takes a hash of the value as unequal to the constant.
contract AssumedPreimageInvariantTest {
    Box internal box = new Box();

    function invariant_no_preimage() public view {
        assert(keccak256(abi.encode(box.value())) != bytes32(uint256(0x1111)));
    }
}

/// Calls back into itself from its own receive.
contract Pinger is Cheats {
    uint256 public deepest;
    uint256 internal depth;

    function ping() external {
        depth++;
        if (depth > deepest) deepest = depth;
        (bool ok,) = address(this).call("");
        require(ok);
        depth--;
    }

    receive() external payable {
        svm.executeFromHere();
    }
}

/// BOUNDED (re-entry): the invariant's own call goes only one callback deep.
contract AssumedReentryInvariantTest {
    Pinger internal pinger = new Pinger();

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(this);
    }

    function idle() public {}

    function invariant_shallow() public {
        pinger.ping();
        assert(pinger.deepest() < 3);
    }
}

contract Switch {
    bool public on;

    function flip() external {
        on = true;
    }
}

/// BOUNDED (call gas): the assumption is the getter's, and picks the target left out. forge
/// FAILs it.
contract AssumedGasGetterTest is StoresWithTooLittle {
    Switch internal left = new Switch();
    Switch internal right = new Switch();

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](2);
        list[0] = address(left);
        list[1] = address(right);
    }

    function excludeContracts() public returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(stores() ? right : left);
    }

    function invariant_right_is_off() public view {
        assert(!right.on());
    }
}

/// `profit()` PASSes: it runs no `afterInvariant`, whose assumption bounds the invariant.
contract AssumedGasProfitTest is StoresWithTooLittle {
    Switch internal target = new Switch();

    function setUp() public {}

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(target);
    }

    function invariant_true() public pure {}

    function afterInvariant() public {
        assert(stores());
    }
}
