// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/*
 * Source: Truebit Purchase contract, Ethereum proxy 0x764C64b2A09b09Acb100B80d8c505Aa6a0302EF2,
 *   implementation 0xC186e6F0163e21be057E95aA135eDD52508D14d3 (NOT verified on Etherscan). Exploited
 *   2026-01-08 (~8540 ETH; DeFiHackLabs Truebit_exp.sol, fork block 24191018).
 *   The arithmetic comes from the Dedaub decompilation quoted in the DeFiHackLabs PoC:
 *     denom = 100*T*T - THETA*T*T   (SafeMul / SafeSub)
 *     num   = 100*(A*(A*R)) + 200*(T*(A*R))   (every * is SafeMul; the + is a plain ADD, no check)
 *     price = num / denom            (SafeDiv)
 *   where T = TRU.totalSupply(), R = reserve, A = amount.
 *   Cross-checked against mainnet with eth_call at block 24191018 (THETA = 75,
 *   R = 8539408935947150350830, T = 161753242367424992669183203):
 *     getPurchasePrice(1e21) = 422343822349204871 on chain; this port gives the same value;
 *     getPurchasePrice(240442509453545333947284131) = 0 on chain; this port gives 0.
 * Kept: getPurchasePrice exactly as decompiled (operand order kept, since SafeMul overflow points depend on it).
 * Changed: logic port. Solidity 0.6-style SafeMath became 0.8 checked ops; the unchecked ADD is in
 *   `unchecked {}`. The totalSupply external call is replaced by a stored `totalSupply` (harness-set).
 *   buyTRU/sellTRU are not ported (the property is about the price).
 * Fixed variant: the addition is checked (what SafeMath.add would have done).
 */
contract TruebitVuln {
    uint256 public reserve;
    uint256 public THETA;
    uint256 public totalSupply;

    function init(uint256 r, uint256 theta, uint256 ts) external {
        reserve = r;
        THETA = theta;
        totalSupply = ts;
    }

    function _add(uint256 a, uint256 b) internal pure virtual returns (uint256) {
        unchecked {
            return a + b; // BUG: wraps
        }
    }

    function getPurchasePrice(uint256 amount) public view returns (uint256) {
        uint256 t = totalSupply;
        uint256 denom = 100 * (t * t) - THETA * (t * t);
        uint256 v9 = 200 * (t * (amount * reserve));
        uint256 v12 = 100 * (amount * (amount * reserve));
        require(denom > 0);
        return _add(v12, v9) / denom;
    }
}

contract TruebitFixed is TruebitVuln {
    function _add(uint256 a, uint256 b) internal pure override returns (uint256) {
        return a + b; // FIX: checked
    }
}
