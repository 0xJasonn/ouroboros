// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Handlers whose guards give each kind of input domain (input-domains design, section 9):
// a range, a value left out, a signed range, a wrapped range, known bits, a guard in a
// callee, branches that all return, and two inputs a relation ties; and guards on state:
// a slot, a mapping entry the sender keys, the clock and a balance, for the footprints;
// and address arguments, which are pool members or fresh as in the invariant search.
// `tests/fuzz.rs` checks every domain against every input.

contract DomainCheck {
    function atLeastThree(uint8 x) external pure {
        require(x >= 3);
    }
}

contract DomainGuards {
    DomainCheck internal immutable check = new DomainCheck();
    uint256 public hits;
    uint256 public limit = 1000;
    mapping(address => uint256) public allowed;
    mapping(uint256 => uint256) public caps;

    constructor() {
        caps[0] = 50;
        caps[1] = 80;
        caps[2] = 120;
    }

    function range(uint8 x) external {
        require(x >= 10 && x <= 200);
        hits += 1;
    }

    function notEqual(uint8 x) external {
        require(x != 77);
        hits += 1;
    }

    function signedRange(int8 x) external {
        require(x >= -5 && x < 7);
        hits += 1;
    }

    function wrapped(uint8 x) external {
        unchecked {
            require(uint8(x + 100) < 50);
        }
        hits += 1;
    }

    function masked(uint8 x) external {
        require(x & 0x0f == 0x05);
        hits += 1;
    }

    function nested(uint8 x) external {
        check.atLeastThree(x);
        hits += 1;
    }

    function sum(uint8 a, uint8 b) external {
        require(uint256(a) + b == 100);
        hits += 1;
    }

    function belowLimit(uint256 x) external {
        require(x <= limit);
        hits += 1;
    }

    function withinAllowance(uint256 x) external {
        require(x <= allowed[msg.sender]);
        hits += 1;
    }

    function beforeNow(uint256 x) external {
        require(x < block.timestamp);
        hits += 1;
    }

    function withinBalance(uint256 x) external {
        require(x <= address(this).balance);
        hits += 1;
    }

    /// Passes only for the cheat address, which no address argument may be.
    function isCheats(address who) external {
        require(who == 0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
        hits += 1;
    }

    /// Passes only for the callee, an account with code and so a member of the pool.
    function isCheck(address who) external {
        require(who == address(check));
        hits += 1;
    }

    /// A clamped index keying a mapping, as Recon's `between` does, and a guard on the entry.
    function capped(uint256 id, uint256 x) external {
        id = id % 3;
        require(x <= caps[id]);
        hits += 1;
    }

    /// An unclamped id keying a mapping that lists three: any other id reverts.
    function listedCap(uint256 id, uint256 x) external {
        require(caps[id] != 0 && x <= caps[id]);
        hits += 1;
    }

    function branches(uint8 x) external {
        if (x < 100) {
            hits += 1;
        } else if (x > 150) {
            hits += 2;
        }
    }
}

/// No verdict of its own: the target of the domain checks.
contract DomainsTest {
    DomainGuards internal guards;

    function setUp() public {
        guards = new DomainGuards();
    }

    function invariant_true() public pure {}
}

/// A window of four values no constant of the code names, once for any sender and once for
/// one: a fresh draw rarely lands in it, a draw from its domain always does.
contract DomainWindow {
    uint256 internal low = uint256(keccak256("window"));
    uint256 public opened;

    function window(uint256 x) external {
        require(x > low && x < low + 5);
        opened += 1;
    }

    /// The window for one of the fuzzer's default senders alone.
    function senderWindow(uint256 x) external {
        require(msg.sender == address(0x20000));
        require(x > low && x < low + 5);
        opened += 1;
    }
}

/// A window whose low end another handler moves: each move is a state the window's domain
/// doesn't hold in, so requests go out from states in the middle of chains.
contract DomainMovingWindow {
    uint256 internal low = uint256(keccak256("window"));
    uint256 public opened;

    function shift(uint8 by) external {
        low += by;
    }

    function window(uint256 x) external {
        require(x > low && x < low + 5);
        opened += 1;
    }
}

/// No verdict of its own: `tests/fuzz.rs` counts its requests' answers.
contract DomainsMovingWindowTest {
    DomainMovingWindow internal window;

    function setUp() public {
        window = new DomainMovingWindow();
    }

    function invariant_true() public pure {}
}

/// No verdict of its own: the domain draws `tests/fuzz.rs` counts.
contract DomainsWindowTest {
    DomainWindow internal window;

    function setUp() public {
        window = new DomainWindow();
    }

    function invariant_true() public pure {}
}

/// One path and no fork: its first machine returns, so a request with no time left still has a
/// returned path to leave undecided.
contract DomainStraight {
    uint256 public stored;

    function set(uint256 x) external {
        stored = x;
    }
}

/// No verdict of its own: `tests/fuzz.rs` asks for its handler's domain with no time.
contract DomainsStraightTest {
    DomainStraight internal straight;

    function setUp() public {
        straight = new DomainStraight();
    }

    function invariant_true() public pure {}
}

/// Guards on the caller, on an account argument, and on a value tied to an argument: a request
/// asked at a call keeps the sender and the account at the call's, and ties the value to the
/// argument it equalled.
contract DomainCallers {
    mapping(address => uint256) public allowed;
    uint256 public hits;
    address public owner = msg.sender;

    constructor() {
        allowed[address(0x10000)] = 100;
        allowed[address(0x20000)] = 200;
    }

    function spend(uint256 x) external {
        require(x <= allowed[msg.sender]);
        hits += 1;
    }

    function spendFor(address who, uint256 x) external {
        require(x <= allowed[who]);
        hits += 1;
    }

    function payOwner(address to, uint256 x) external {
        require(to == owner && x <= 10);
        hits += 1;
    }

    function spendIf(bool open, uint256 x) external {
        require(x <= (open ? 100 : 10));
        hits += 1;
    }

    function deposit(uint256 x) external payable {
        require(msg.value == x && x <= 50);
        hits += 1;
    }
}

/// No verdict of its own: `tests/fuzz.rs` asks for its handlers' domains.
contract DomainsCallersTest {
    DomainCallers internal callers;

    function setUp() public {
        callers = new DomainCallers();
    }

    function invariant_true() public pure {}
}
