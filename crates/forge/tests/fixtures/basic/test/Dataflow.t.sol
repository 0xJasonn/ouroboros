// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// `aMix` and `bMix` rewrite `h` by maps that don't commute, so every order of them is a
/// new state, and they take no branch a first call didn't. They write two slots that both
/// of them read: two readers, counted once each, against the gates' slot's three. Each
/// gate opens the next one's `require`.
contract InvDataflow {
    uint256 public h;
    uint256 public g;
    bool internal opened;
    bool internal armed;
    bool public broken;

    function aMix() external {
        unchecked {
            h = h * 3 + 1;
            g += h;
        }
    }

    function bMix() external {
        unchecked {
            h = h * 5 + 3;
            g ^= h;
        }
    }

    function gate1() external {
        opened = true;
    }

    function gate2() external {
        require(opened);
        armed = true;
    }

    function gate3() external {
        require(armed);
        broken = true;
    }
}

/// FAIL after the three gates in order: breadth first at depth 3, having built every mix of
/// calls at depth 2; with `--dataflow novelty`, after extending only the state each gate
/// opened at depths 2 and 3, as each took a `require`'s passing side first.
/// @custom:halmos --invariant-depth 3 --early-exit
contract InvDataflowTest {
    InvDataflow internal target;

    function setUp() public {
        target = new InvDataflow();
    }

    function invariant_notBroken() public view {
        assert(!target.broken());
    }
}

/// [`InvDataflow`] with its functions renamed to sort in another order: every search order
/// must make the same search of it.
contract InvDataflowRenamed {
    uint256 public h;
    uint256 public g;
    bool internal opened;
    bool internal armed;
    bool public broken;

    function zMix() external {
        unchecked {
            h = h * 3 + 1;
            g += h;
        }
    }

    function yMix() external {
        unchecked {
            h = h * 5 + 3;
            g ^= h;
        }
    }

    function aOpen() external {
        opened = true;
    }

    function bArm() external {
        require(opened);
        armed = true;
    }

    function cFire() external {
        require(armed);
        broken = true;
    }
}

/// @custom:halmos --invariant-depth 3 --early-exit
contract InvDataflowRenamedTest {
    InvDataflowRenamed internal target;

    function setUp() public {
        target = new InvDataflowRenamed();
    }

    function invariant_notBroken() public view {
        assert(!target.broken());
    }
}

/// `aMix` and `bMix` as in [`InvDataflow`]. `drip` counts `left` down and `fire` needs it at
/// zero: every drip takes the branches the first one took, so nothing about it is new, but
/// each brings `fire`'s comparison closer. The ticks count up to a cap of 2^200, and
/// each brings its cap's comparison 1 closer: no depth reaches it.
contract InvDistance {
    uint256 public h;
    uint256 public g;
    uint256 public left = 4;
    uint256 public ticks1;
    uint256 public ticks2;
    uint256 public ticks3;
    uint256 public ticks4;
    bool public broken;

    function aMix() external {
        unchecked {
            h = h * 3 + 1;
            g += h;
        }
    }

    function bMix() external {
        unchecked {
            h = h * 5 + 3;
            g ^= h;
        }
    }

    function tick1() external {
        require(ticks1 < 2 ** 200);
        ticks1 += 1;
    }

    function tick2() external {
        require(ticks2 < 2 ** 200);
        ticks2 += 1;
    }

    function tick3() external {
        require(ticks3 < 2 ** 200);
        ticks3 += 1;
    }

    function tick4() external {
        require(ticks4 < 2 ** 200);
        ticks4 += 1;
    }

    function drip() external {
        require(left > 0);
        left -= 1;
    }

    function fire() external {
        require(left == 0);
        broken = true;
    }
}

/// FAIL after four drips and a fire, at depth 5.
/// @custom:halmos --invariant-depth 5 --early-exit
contract InvDistanceTest {
    InvDistance internal target;

    function setUp() public {
        target = new InvDistance();
    }

    function invariant_notBroken() public view {
        assert(!target.broken());
    }
}

/// A token that answers `balanceOf`, which only its owner moves.
contract ValueToken {
    address internal immutable owner;
    mapping(address => uint256) public balanceOf;

    constructor(address vault, uint256 amount) {
        owner = msg.sender;
        balanceOf[vault] = amount;
        // Echidna's and Medusa's senders, which the search sends from.
        balanceOf[address(0x10000)] = amount;
        balanceOf[address(0x20000)] = amount;
        balanceOf[address(0x30000)] = amount;
    }

    function move(address from, address to, uint256 amount) external {
        require(msg.sender == owner);
        unchecked {
            balanceOf[from] -= amount;
            balanceOf[to] += amount;
        }
    }
}

/// `aMix`, `bMix` and the ticks change state as in [`InvDistance`] and move no tokens. Each
/// `skim` moves one of its own six tokens to a sink, with no comparison or branch the
/// first skim didn't take: only its balance shows the skims getting anywhere. `topUp` adds
/// a token, so a skim after it leaves the balance below its parent's but not its start;
/// `pay` moves one of the sender's own, which no sender signing away counts.
contract InvValue {
    ValueToken public immutable token;
    uint256 public h;
    uint256 public g;
    uint256 public ticks1;
    uint256 public ticks2;
    uint256 public ticks3;
    uint256 public ticks4;

    constructor() {
        token = new ValueToken(address(this), 6);
    }

    function aMix() external {
        unchecked {
            h = h * 3 + 1;
            g += h;
        }
    }

    function bMix() external {
        unchecked {
            h = h * 5 + 3;
            g ^= h;
        }
    }

    function tick1() external {
        unchecked {
            ticks1 += 1;
        }
    }

    function tick2() external {
        unchecked {
            ticks2 += 1;
        }
    }

    function tick3() external {
        unchecked {
            ticks3 += 1;
        }
    }

    function tick4() external {
        unchecked {
            ticks4 += 1;
        }
    }

    function topUp() external {
        token.move(address(0xbeef), address(this), 1);
    }

    function pay() external {
        token.move(msg.sender, address(0xdead), 1);
    }

    function skim() external {
        token.move(address(this), address(0xdead), 1);
    }
}

/// FAIL after four skims, at depth 4.
/// @custom:halmos --invariant-depth 4 --early-exit
contract InvValueTest {
    InvValue internal target;

    function setUp() public {
        target = new InvValue();
    }

    function invariant_vaultKeepsTwo() public view {
        assert(target.token().balanceOf(address(target)) > 2);
    }
}

/// Which calls `--dataflow value` scores. `skim` and `skimSome`, which takes 2 or 3 so the
/// balance it leaves is symbolic and below the start even after `topUp`, drain the
/// contract's tokens; `tick` moves none; `topUp`
/// adds one, only at the start, so a skim after it leaves the balance below its parent's
/// but not its start; `pay` moves one of the sender's own.
contract InvValueScored {
    ValueToken public immutable token;
    uint256 public ticks;

    constructor() {
        token = new ValueToken(address(this), 6);
    }

    function tick() external {
        unchecked {
            ticks += 1;
        }
    }

    function topUp() external {
        require(token.balanceOf(address(this)) == 6);
        token.move(address(0xbeef), address(this), 1);
    }

    function pay() external {
        token.move(msg.sender, address(0xdead), 1);
    }

    function skim() external {
        token.move(address(this), address(0xdead), 1);
    }

    function skimSome(uint256 amount) external {
        require(amount == 2 || amount == 3);
        token.move(address(this), address(0xdead), amount);
    }
}

/// The senders are labelled, as `makeAddr` labels a player, so they are accounts the ledger
/// could otherwise weigh.
/// @custom:halmos --invariant-depth 2
contract InvValueScoredTest is Cheats {
    InvValueScored internal target;

    function setUp() public {
        target = new InvValueScored();
        vm.label(address(0x10000), "sender1");
        vm.label(address(0x20000), "sender2");
        vm.label(address(0x30000), "sender3");
    }

    function invariant_holds() public view {
        assert(target.ticks() < 3);
    }
}
