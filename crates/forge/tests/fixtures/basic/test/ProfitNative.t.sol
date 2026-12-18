// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// INUMI's bug: anyone may name the wallet, which alone may take the contract's ether.
/// With `guarded`, only the deployer may name it.
contract Rescuable {
    address public owner;
    address public wallet;
    bool public guarded;

    constructor(bool guarded_) payable {
        owner = msg.sender;
        guarded = guarded_;
    }

    function setWallet(address next) external {
        require(!guarded || msg.sender == owner);
        wallet = next;
    }

    function rescue() external {
        require(msg.sender == wallet);
        (bool sent,) = wallet.call{value: address(this).balance}("");
        require(sent);
    }
}

/// A vault that pays back what was paid in, and `bonus` wei more on each withdrawal.
contract Refunds {
    mapping(address => uint256) public paid;
    uint256 public bonus;

    constructor(uint256 bonus_) payable {
        bonus = bonus_;
    }

    function deposit() external payable {
        paid[msg.sender] += msg.value;
    }

    function withdraw() external {
        uint256 amount = paid[msg.sender];
        require(amount > 0);
        paid[msg.sender] = 0;
        (bool sent,) = msg.sender.call{value: amount + bonus}("");
        require(sent);
    }
}

/// A vault that pays back twice what was paid in.
contract Doubles {
    mapping(address => uint256) public paid;

    constructor() payable {}

    function deposit() external payable {
        paid[msg.sender] += msg.value;
    }

    function withdraw() external {
        uint256 amount = paid[msg.sender];
        paid[msg.sender] = 0;
        (bool sent,) = msg.sender.call{value: 2 * amount}("");
        require(sent);
    }
}

/// FAIL at depth 2: a sender names itself the wallet, then takes the 5 ether.
/// @custom:halmos --profit
contract ProfitRescueTest {
    Rescuable internal target;

    function setUp() public {
        target = new Rescuable{value: 5 ether}(false);
    }
}

/// PASS: only the test contract may name the wallet, and it is no attacker, so a
/// sequence in which it hands the ether to a sender doesn't count.
/// @custom:halmos --profit
contract ProfitGuardedTest {
    Rescuable internal target;

    function setUp() public {
        target = new Rescuable{value: 5 ether}(true);
    }
}

/// PASS: what a sender pays in is what it gets back.
/// @custom:halmos --profit
contract ProfitHonestVaultTest {
    Refunds internal target;

    function setUp() public {
        target = new Refunds{value: 5 ether}(0);
    }
}

/// FAIL at depth 2: deposit, then withdraw twice the deposit.
/// @custom:halmos --profit
contract ProfitDoubleTest {
    Doubles internal target;

    function setUp() public {
        target = new Doubles{value: 5 ether}();
    }
}

/// PASS: the labelled owner may take the ether, but the addresses setUp labelled are no
/// attackers.
/// @custom:halmos --profit
contract ProfitOwnerTest is Cheats {
    Rescuable internal target;
    address internal constant OWNER = address(0xBEEF);

    function setUp() public {
        vm.label(OWNER, "owner");
        vm.deal(OWNER, 5 ether);
        vm.prank(OWNER);
        target = new Rescuable{value: 5 ether}(true);
        vm.prank(OWNER);
        target.setWallet(OWNER);
    }
}

/// FAIL at depth 2 at the default threshold: each withdrawal pays 1 wei more.
/// @custom:halmos --profit
contract ProfitDustTest {
    Refunds internal target;

    function setUp() public {
        target = new Refunds{value: 5 ether}(1);
    }
}

/// PASS: the same 1 wei is within a threshold of 1 wei.
/// @custom:halmos --profit --profit-threshold 1
contract ProfitDustThresholdTest {
    Refunds internal target;

    function setUp() public {
        target = new Refunds{value: 5 ether}(1);
    }
}

/// Pays out its ether to whoever claims once a day has passed.
contract Timelocked {
    uint256 internal immutable unlock;

    constructor() payable {
        unlock = block.timestamp + 1 days;
    }

    function claim() external {
        require(block.timestamp >= unlock);
        (bool sent,) = msg.sender.call{value: address(this).balance}("");
        require(sent);
    }
}

/// PASS: the ether is only free after a day, and a profit must be made within one block.
/// @custom:halmos --profit
contract ProfitTimelockTest {
    Timelocked internal target;

    function setUp() public {
        target = new Timelocked{value: 5 ether}();
    }
}

/// `profit()` beside an invariant: `--match-test` selects each by its name.
/// @custom:halmos --profit
contract ProfitBesideInvariantTest {
    Doubles internal target;

    function setUp() public {
        target = new Doubles{value: 5 ether}();
    }

    function invariant_holds() public pure {
        assert(true);
    }
}

/// Pays the 1 wei it holds to the first caller.
contract Drip {
    bool public dripped;

    constructor() payable {}

    function drip() external {
        require(!dripped);
        dripped = true;
        (bool sent,) = msg.sender.call{value: 1}("");
        require(sent);
    }
}

/// Pays what it holds to a caller who swaps as `OWNER`. The payer check is UniswapV4Router04's:
/// calldata word 164, where `abi.encode` puts `data`'s third word, while the decode follows
/// `data`'s offset. Calls Solidity encodes can't get past it; an offset past a gap can.
contract PayerCheck {
    address constant OWNER = address(0xA11CE);

    constructor() payable {}

    function swap(bytes calldata data, uint256) external {
        assembly {
            if iszero(eq(calldataload(164), caller())) { revert(0, 0) }
        }
        (,, address payer) = abi.decode(data, (uint256, uint256, address));
        if (payer == OWNER) {
            (bool sent,) = msg.sender.call{value: address(this).balance}("");
            require(sent);
        }
    }
}

/// An EIP-1967 proxy: every call runs the implementation its slot names, on the proxy's own
/// storage and balance. The `--target` tests put it in front of a `Drip`.
contract Erc1967Proxy {
    fallback() external payable {
        assembly {
            let implementation := sload(0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc)
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), implementation, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            switch ok
            case 0 { revert(0, returndatasize()) }
            default { return(0, returndatasize()) }
        }
    }
}

/// FAIL at depth 1 with the drip's 1 wei: the first gain found ends the search.
/// @custom:halmos --profit --invariant-depth 4
contract ProfitFirstTest {
    Rescuable internal rescuable;
    Drip internal drip;

    function setUp() public {
        rescuable = new Rescuable{value: 5 ether}(false);
        drip = new Drip{value: 1}();
    }
}

/// FAIL with 5 ether and 1 wei: the drip, then naming the wallet and rescuing, three calls
/// that take everything the other accounts hold, which ends the search before depth 4.
/// @custom:halmos --profit-max --invariant-depth 4
contract ProfitMaxTest {
    Rescuable internal rescuable;
    Drip internal drip;

    function setUp() public {
        rescuable = new Rescuable{value: 5 ether}(false);
        drip = new Drip{value: 1}();
    }
}

/// Pays 3 wei once from `big`, 1 wei once from `small`, and keeps the rest of its ether.
contract Payouts {
    bool public bigPaid;
    bool public smallPaid;

    constructor() payable {}

    function big() external {
        require(!bigPaid);
        bigPaid = true;
        (bool sent,) = msg.sender.call{value: 3}("");
        require(sent);
    }

    function small() external {
        require(!smallPaid);
        smallPaid = true;
        (bool sent,) = msg.sender.call{value: 1}("");
        require(sent);
    }
}

/// FAIL with 3 wei: `small`'s 1 wei, judged after `big` at the same depth, doesn't beat it.
/// @custom:halmos --profit-max --invariant-depth 1
contract ProfitMaxSameLevelTest {
    Payouts internal payouts;

    function setUp() public {
        payouts = new Payouts{value: 1 ether}();
    }
}

