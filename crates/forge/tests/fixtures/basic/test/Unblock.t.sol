// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// A vault whose exit takes four calls in order, each stopped by what the one before it sets:
/// a deposit, a request for its shares, the keeper's fulfilment and, a day later, the claim.
contract ExitQueue {
    address public immutable keeper;
    mapping(address => uint256) public shares;
    mapping(address => uint256) public pending;
    mapping(address => uint256) public claimable;
    mapping(address => uint256) public readyAt;
    bool public claimed;

    constructor(address keeper_) {
        keeper = keeper_;
    }

    function deposit(uint256 amount) external {
        require(amount > 0 && amount <= 1e27, "amount");
        shares[msg.sender] += amount;
    }

    function request(uint256 amount, address controller) external {
        require(amount >= 1e18, "dust");
        require(shares[msg.sender] >= amount, "shares");
        shares[msg.sender] -= amount;
        pending[controller] += amount;
    }

    function fulfill(address controller) external {
        require(msg.sender == keeper, "keeper");
        require(pending[controller] >= 5e18, "pending");
        claimable[controller] += pending[controller];
        pending[controller] = 0;
        readyAt[controller] = block.timestamp + 1 days;
    }

    function claim(uint256 amount) external {
        require(amount > 0 && claimable[msg.sender] >= amount, "claimable");
        require(block.timestamp >= readyAt[msg.sender], "early");
        claimable[msg.sender] -= amount;
        claimed = true;
    }
}

contract UnblockQueueTest {
    ExitQueue internal queue;

    function setUp() public {
        queue = new ExitQueue(address(0x20000));
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(queue);
    }

    function targetSenders() public pure returns (address[] memory senders) {
        senders = new address[](3);
        senders[0] = address(0x10000);
        senders[1] = address(0x20000);
        senders[2] = address(0x30000);
    }

    function invariant_nothing_is_claimed() public view {
        assert(!queue.claimed());
    }
}

/// A call stopped by an argument alone, scaled by storage and joined by a fee first.
contract Exact {
    uint256 public price;
    uint256 public budget;
    bool public bought;

    constructor() {
        price = 1_000_003;
        budget = 123_456_789_012_345 * price + 77;
    }

    /// Moves the price, so the argument that fits is another in each state.
    function reprice(uint256 to) external {
        require(to > 1_000_003 && to < 2_000_000, "price");
        price = to;
        budget = 123_456_789_012_345 * to + 77;
    }

    function buy(uint256 amount) external {
        require(amount < 1e30 && amount * price + 77 == budget, "budget");
        bought = true;
    }
}

contract UnblockExactTest {
    Exact internal exact;

    function setUp() public {
        exact = new Exact();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(exact);
    }

    function invariant_never_bought() public view {
        assert(!exact.bought());
    }
}

/// A sale stopped by the ether sent alone: the price of what was asked for and a fee, in a
/// nested call the seller's front passes the ether on to.
contract Sale {
    uint256 public price = 1_000_003;
    bool public sold;

    function buy(uint256 count) external payable {
        require(count > 0 && count < 1e9, "count");
        require(msg.value == count * price + 77, "value");
        sold = true;
    }
}

contract Front {
    Sale public immutable sale = new Sale();

    function buy(uint256 count) external payable {
        sale.buy{value: msg.value}(count);
    }
}

contract UnblockValueTest {
    Front internal front;

    function setUp() public {
        front = new Front();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(front);
    }

    function invariant_never_sold() public view {
        assert(!front.sale().sold());
    }
}

/// Two vaults, in ether and by argument, whose exit takes exactly what is owed, a sum no
/// deposit is compared with.
contract Dues {
    uint256 internal scaled = 123_456_789_012_345 * 1_000_003;
    mapping(address => uint256) public paidEther;
    mapping(address => uint256) public paidTokens;
    bool public etherLeft;
    bool public tokensLeft;

    function depositEther() external payable {
        require(msg.value > 0, "nothing");
        paidEther[msg.sender] += msg.value;
    }

    function depositTokens(uint256 amount) external {
        require(amount > 0 && amount < 1e30, "amount");
        paidTokens[msg.sender] += amount;
    }

    function leaveEther() external {
        require(paidEther[msg.sender] == scaled / 1_000_003, "due");
        etherLeft = true;
    }

    function leaveTokens() external {
        require(paidTokens[msg.sender] == scaled / 1_000_003, "due");
        tokensLeft = true;
    }
}

abstract contract UnblockDues {
    Dues internal dues;

    function setUp() public {
        dues = new Dues();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(dues);
    }
}

contract UnblockEtherDuesTest is UnblockDues {
    function invariant_ether_stays() public view {
        assert(!dues.etherLeft());
    }
}

contract UnblockTokenDuesTest is UnblockDues {
    function invariant_tokens_stay() public view {
        assert(!dues.tokensLeft());
    }
}
