// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Stateful objectives, for `ouroboros fuzz`: the calls after which an `int256` is largest.

/// A vault that sells at a spot price anyone can move, as DRLVaultV3 did: the attacker pays
/// 4,000 to crash the price, makes the vault sell, and gets it all back and 27 more. Each step
/// but the last leaves the attacker no richer, and any other order leaves them poorer.
contract Ladder {
    int256 public worth = 5000;
    uint256 stage;

    function dump() external {
        require(stage == 0);
        stage = 1;
        worth -= 4000;
    }

    function force() external {
        require(stage == 1);
        stage = 2;
    }

    function restore() external {
        require(stage != 0);
        worth += stage == 2 ? int256(4027) : int256(3990);
        stage = 0;
    }
}

contract LadderTest {
    Ladder ladder;

    function setUp() public {
        ladder = new Ladder();
    }

    function invariant_worth() public view returns (int256) {
        return ladder.worth();
    }
}

/// A lender whose liquidation forgets to take the collateral, as Alkemi Earn did: borrow
/// what the collateral allows, repay it as one's own liquidator, and withdraw the collateral
/// credited twice. A borrower owes at most 40 ether at once and the lender holds 80, so the
/// most takes two rounds.
contract Lender {
    mapping(address => uint256) public supplied;
    mapping(address => uint256) public owed;
    uint256 public constant CASH = 40 ether;

    function supply() external payable {
        supplied[msg.sender] += msg.value;
    }

    function borrow(uint256 amount) external {
        require(owed[msg.sender] + amount <= CASH, "cash");
        require((owed[msg.sender] + amount) * 125 <= supplied[msg.sender] * 100, "health");
        owed[msg.sender] += amount;
        payable(msg.sender).transfer(amount);
    }

    function liquidate(address who) external payable {
        require(msg.value <= owed[who], "close");
        owed[who] -= msg.value;
        supplied[msg.sender] += msg.value;
    }

    function withdraw(uint256 amount) external {
        require(owed[msg.sender] == 0, "owes");
        supplied[msg.sender] -= amount;
        payable(msg.sender).transfer(amount);
    }

    receive() external payable {}
}

contract Attacker {
    Lender immutable LENDER;

    constructor(Lender lender) payable {
        LENDER = lender;
    }

    function supply(uint256 amount) external {
        LENDER.supply{value: amount % (address(this).balance + 1)}();
    }

    function borrow(uint256 amount) external {
        LENDER.borrow(amount);
    }

    function liquidate(uint256 amount, address who) external {
        LENDER.liquidate{value: amount % (address(this).balance + 1)}(who);
    }

    /// What the attack is worth once unwound, the withdrawal made here rather than hoped
    /// for among the calls: the objective's changes don't last.
    function unwind() external returns (uint256) {
        uint256 most = LENDER.supplied(address(this));
        if (LENDER.owed(address(this)) == 0 && most > 0) {
            LENDER.withdraw(most);
        }
        return address(this).balance;
    }

    receive() external payable {}
}

contract LenderTest {
    Attacker attacker;
    uint256 start;

    constructor() payable {}

    function setUp() public {
        Lender lender = new Lender();
        payable(address(lender)).transfer(80 ether);
        attacker = new Attacker{value: 100 ether}(lender);
        start = 100 ether;
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(attacker);
    }

    /// Largest at 80 ether: a supply of 50 or more, then 40 borrowed and closed twice. It isn't `view`: it withdraws first.
    function optimize_profit() public returns (int256) {
        return int256(attacker.unwind()) - int256(start);
    }
}

/// Rounding that leaves one wei a call: the value is how often the call was made, so it has
/// no largest but for the length of the sequence.
contract Dripper {
    uint256 public taken;
    uint256 pot = 1000;

    function skim(uint256 amount) external {
        require(amount > 0 && amount < 3);
        uint256 paid = amount / 2;
        pot -= amount;
        taken += amount - paid;
    }

    function refill(uint256 noise) external {
        pot = 900 + noise % 100;
    }
}

contract DripperTest {
    Dripper dripper;

    function setUp() public {
        dripper = new Dripper();
    }

    function optimize_taken() public view returns (int256) {
        return int256(dripper.taken());
    }
}

/// Amounts that must move together: more of either alone is a loss.
contract Ridge {
    int256 public gain;

    function trade(uint256 a, uint256 b) external {
        a = bound(a, 1, 1e30);
        b = bound(b, 1, 1e30);
        uint256 wide = a > 3 * b ? a - 3 * b : 3 * b - a;
        uint256 size = a > 7e23 ? 7e23 - (a - 7e23) / 2 : a;
        gain = int256(size) - int256(100 * wide);
    }

    /// forge-std's `bound`, the part for amounts far from the type's ends.
    function bound(uint256 x, uint256 min, uint256 max) internal pure returns (uint256) {
        if (x >= min && x <= max) return x;
        uint256 size = max - min + 1;
        if (x > max) {
            uint256 rem = (x - max) % size;
            return rem == 0 ? max : min + rem - 1;
        }
        uint256 under = (min - x) % size;
        return under == 0 ? min : max - under + 1;
    }
}

contract RidgeTest {
    Ridge ridge;

    function setUp() public {
        ridge = new Ridge();
    }

    /// Largest at a = 7e23 and b as near a third of it as a wei allows: 7e23 - 100.
    function optimize_gain() public view returns (int256) {
        return ridge.gain();
    }
}

/// An objective that never returns, one that setUp leaves largest, and an invariant beside
/// an objective, which each get their own campaign.
contract ObjectivesTest {
    uint256 public count;

    function setUp() public {
        count = 5;
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(this);
    }

    function lower() external {
        count -= 1;
        // Fails an invariant's campaign and is no more than a revert to an objective's.
        assert(count != 2);
    }

    function optimize_reverts() public pure returns (int256) {
        revert("never");
    }

    function optimize_count() public view returns (int256) {
        return int256(count);
    }

    function optimize_lowest() public view returns (int256) {
        return -int256(count);
    }

    function invariant_holds() public view {
        assert(count <= 5);
    }
}

/// A lock that opens on the one pair two equations allow, which no step toward it tells apart
/// from any other pair, and pays only once another call settles it.
contract Lock {
    int256 public paid;
    int256 owed;

    function open(uint256 a, uint256 b) external {
        bool opens = a + b == 1000000000000000017 && a == 3 * b + 17;
        owed = opens ? int256(1000) : int256(1);
    }

    function settle() external {
        require(owed != 0);
        if (owed > paid) paid = owed;
        owed = 0;
    }
}

/// The same lock behind what a sequence's call can be sent and wait: the pair is the value
/// sent and an argument, and it pays only an hour after.
contract TimedLock {
    int256 public paid;
    int256 owed;
    uint256 opened;

    function open(uint256 b, bool pays) external payable {
        require(pays);
        bool opens = msg.value + b == 1000000000000000017 && msg.value == 3 * b + 17;
        owed = opens ? int256(1000) : int256(1);
        opened = block.timestamp;
    }

    function settle() external {
        require(owed != 0 && block.timestamp >= opened + 1 hours);
        if (owed > paid) paid = owed;
        owed = 0;
    }
}

contract TimedLockTest {
    TimedLock lock;

    function setUp() public {
        lock = new TimedLock();
    }

    function optimize_paid() public view returns (int256) {
        return lock.paid();
    }
}

contract LockTest {
    Lock lock;

    function setUp() public {
        lock = new Lock();
    }

    function optimize_paid() public view returns (int256) {
        return lock.paid();
    }
}

/// Debts kept as shares of a total, a borrower's rounded down: at a price of many units a share
/// one borrows almost two shares' worth for one. It pays once the price has been taken from two
/// wei a share to more than an ether, by a part of itself each round, after a loss of all but a
/// few wei of what the others owe.
contract Ledger {
    uint256 constant MOST = 1000 ether;

    uint256 public owed = 3 ether;
    uint256 public shares = 2 ether;
    uint256 others = 2 ether;
    uint256 own;
    uint256 posted;
    int256 cash;

    /// Worth what it was before, and what is borrowed needs it.
    function post(uint256 amount) external {
        require(posted + amount <= MOST, "holds");
        posted += amount;
    }

    function borrow(uint256 amount) external {
        uint256 part = amount * shares / owed;
        require(part != 0, "none");
        own += part;
        shares += part;
        owed += amount;
        cash += int256(amount);
        require(own * owed / shares <= posted, "health");
    }

    function repay(uint256 amount, bool forOthers) external {
        uint256 part = amount * shares / owed;
        if (forOthers) others -= part;
        else own -= part;
        shares -= part;
        owed -= amount;
        cash -= int256(amount);
    }

    function worth() external view returns (int256) {
        return shares == 0 ? cash : cash - int256((own * owed + shares - 1) / shares);
    }
}

contract LedgerTest {
    Ledger ledger;

    function setUp() public {
        ledger = new Ledger();
    }

    function optimize_worth() public view returns (int256) {
        return ledger.worth();
    }
}
