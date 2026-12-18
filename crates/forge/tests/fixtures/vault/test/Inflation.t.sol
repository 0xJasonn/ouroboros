// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {MockERC20} from "../src/solmate/MockERC20.sol";
import {MockERC4626} from "../src/solmate/MockERC4626.sol";

/// One holder of the vault's asset and shares, which the handler acts through.
contract Actor {
    function deposit(MockERC4626 vault, uint256 assets) external returns (uint256) {
        vault.asset().approve(address(vault), assets);
        return vault.deposit(assets, address(this));
    }

    function donate(MockERC4626 vault, uint256 assets) external {
        vault.asset().transfer(address(vault), assets);
    }

    function redeem(MockERC4626 vault, uint256 shares) external returns (uint256) {
        return vault.redeem(shares, address(this), address(this));
    }
}

/// Two actors that deposit, donate to the vault and redeem, each amount bounded by what the
/// actor holds. It counts what each deposited and took out; a donation is a gift, so it isn't
/// counted.
contract VaultHandler {
    MockERC20 public immutable token;
    MockERC4626 public immutable vault;
    Actor[2] public actors;
    uint256[2] public deposited;
    uint256[2] public tookOut;

    constructor() {
        token = new MockERC20("Asset", "A", 18);
        vault = new MockERC4626(token, "Vault", "V");
        for (uint256 i = 0; i < 2; i++) {
            actors[i] = new Actor();
            token.mint(address(actors[i]), 1000 ether);
        }
    }

    function deposit(bool second, uint256 assets) external {
        uint256 i = second ? 1 : 0;
        assets %= token.balanceOf(address(actors[i])) + 1;
        actors[i].deposit(vault, assets);
        deposited[i] += assets;
    }

    function donate(bool second, uint256 assets) external {
        uint256 i = second ? 1 : 0;
        assets %= token.balanceOf(address(actors[i])) + 1;
        actors[i].donate(vault, assets);
    }

    function redeem(bool second, uint256 shares) external {
        uint256 i = second ? 1 : 0;
        shares %= vault.balanceOf(address(actors[i])) + 1;
        tookOut[i] += actors[i].redeem(vault, shares);
    }

    /// What `i` took out and its shares are worth now.
    function holds(uint256 i) external view returns (uint256) {
        return tookOut[i] + vault.convertToAssets(vault.balanceOf(address(actors[i])));
    }
}

/// The inflation attack on solmate's vault, whose deposit refuses zero shares: the first
/// depositor puts in 1 and donates D, the next deposits X with D + 1 <= X < 2(D + 1) and gets
/// one share, worth half the pool: (X - D - 1) / 2 less than it deposited.
contract InflationTest {
    VaultHandler internal handler;

    function setUp() public {
        handler = new VaultHandler();
    }

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(handler);
    }

    function invariant_no_actor_loses_what_it_deposited() public view {
        for (uint256 i = 0; i < 2; i++) {
            assert(handler.holds(i) + 1 ether >= handler.deposited(i));
        }
    }
}
