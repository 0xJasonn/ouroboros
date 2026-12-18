// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Ids a fuzzer can't guess, so its handlers hard-code or compute them (Alex's "dictionaries"
// pain point). No handler here does: the inputs that reach the bugs are the solver's.

// Morpho's market id: the hash of the market's params. No market exists before the run.
contract Markets {
    struct Params {
        address loanToken;
        address collateralToken;
        address oracle;
        uint256 lltv;
    }

    mapping(bytes32 => bool) internal created;
    mapping(bytes32 => uint256) internal supplied;

    function createMarket(Params calldata params) external {
        // As in Morpho, only enabled LLTVs; and no zero tokens, so the defaults don't do.
        require(params.lltv == 0.86e18 && params.loanToken != address(0) && params.collateralToken != address(0));
        bytes32 id = keccak256(abi.encode(params));
        require(!created[id]);
        created[id] = true;
    }

    function supply(Params calldata params, uint256 assets) external {
        bytes32 id = keccak256(abi.encode(params));
        require(created[id]);
        supplied[id] += assets;
    }

    function borrow(Params calldata params, uint256 assets) external {
        bytes32 id = keccak256(abi.encode(params));
        require(created[id]);
        // The bug: a market lends what nobody supplied.
        assert(assets <= supplied[id]);
        supplied[id] -= assets;
    }
}

/// FAILs in borrow after createMarket, with the same params in both calls.
/// @custom:halmos --invariant-depth 2
contract CreatedMarketTest {
    Markets internal markets;

    function setUp() public {
        markets = new Markets();
    }

    function invariant_true() public pure {}
}

// Liquity V2 governance's user proxy: each user's stake sits in a proxy deployed with
// CREATE2 at an address salted with the user's (UserProxyFactory.deriveUserProxyAddress).
// As there, the proxy's code is the same for every user; only its address differs.
contract UserProxy {
    address public immutable stakingV2;

    constructor() {
        stakingV2 = msg.sender;
    }
}

contract Governance {
    mapping(address => uint256) internal staked;

    function derive(address user) public view returns (address) {
        bytes32 salt = bytes32(uint256(uint160(user)));
        bytes32 code = keccak256(type(UserProxy).creationCode);
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, code)))));
    }

    function deployUserProxy() external returns (address) {
        return address(new UserProxy{salt: bytes32(uint256(uint160(msg.sender)))}());
    }

    function deposit() external {
        address proxy = derive(msg.sender);
        require(proxy.code.length > 0);
        staked[proxy] += 1;
    }

    function release(address proxy) external {
        require(staked[proxy] > 0);
        // The bug: release doesn't check the proxy is the caller's.
        assert(proxy == derive(msg.sender));
        staked[proxy] = 0;
    }
}

/// FAILs in release from one sender with the other's proxy, after that one deployed its
/// proxy and deposited.
/// @custom:halmos --invariant-depth 3
contract UserProxyIdTest {
    Governance internal governance;

    function setUp() public {
        governance = new Governance();
    }

    function targetSenders() public pure returns (address[] memory list) {
        list = new address[](2);
        list[0] = address(0x10000);
        list[1] = address(0x20000);
    }

    function invariant_true() public pure {}
}
