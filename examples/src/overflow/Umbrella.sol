// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/*
 * Source: Umbrella Network StakingRewards, Ethereum 0xB3FB1D01B07A706736Ca175f827e4F56021b85dE,
 *   Etherscan verified source contracts/staking/StakingRewards.sol (solc 0.7.5, no SafeMath on these lines).
 *   Exploited 2022-03-17 (attacker 0x1751e3e1..., withdraw(8792873290680252648282) with zero stake).
 * Kept: _withdraw verbatim (`// not using safe math, because there is no way to overflow ...`),
 *   the updateReward modifier, rewardPerToken, earned, lastTimeRewardApplicable verbatim, and the state
 *   they read (rewardRate, rewardPerTokenStored, userRewardPerTokenPaid, rewards, _totalSupply, _balances,
 *   timeData.{periodFinish,lastUpdateTime}). nonReentrant kept as a simple lock.
 * Changed: 0.7.5 -> 0.8. The original compiled with no overflow checks at all, so every function body that
 *   does arithmetic is in `unchecked {}` (0.7 semantics). Times struct flattened to two uint32 fields;
 *   stake/getReward/notifyRewardAmount/rescueToken/pausable/owner/rewardsDistribution dropped (not on the
 *   withdraw path). `init` is a harness hook that sets the state a real history would have produced.
 * Fixed variant: the two subtractions in _withdraw are checked (equivalent to the SafeMath.sub that the
 *   comment claims is unnecessary). Everything else stays unchecked, as in the original.
 */
interface IERC20Like {
    function transfer(address, uint256) external returns (bool);
}

contract UmbrellaVuln {
    IERC20Like public immutable stakingToken;
    uint256 public rewardRate;
    uint256 public rewardPerTokenStored;
    mapping(address => uint256) public userRewardPerTokenPaid;
    mapping(address => uint256) public rewards;
    uint256 internal _totalSupply;
    mapping(address => uint256) internal _balances;
    uint32 public periodFinish;
    uint32 public lastUpdateTime;
    bool private locked;

    constructor(address token) {
        stakingToken = IERC20Like(token);
    }

    function init(address user, uint256 bal, uint256 total, uint256 rate, uint256 rpts, uint256 paid, uint32 pf, uint32 lut)
        external
    {
        _balances[user] = bal;
        _totalSupply = total;
        rewardRate = rate;
        rewardPerTokenStored = rpts;
        userRewardPerTokenPaid[user] = paid;
        periodFinish = pf;
        lastUpdateTime = lut;
    }

    modifier nonReentrant() {
        require(!locked);
        locked = true;
        _;
        locked = false;
    }

    modifier updateReward(address account) {
        uint256 newRewardPerTokenStored = rewardPerToken();
        rewardPerTokenStored = newRewardPerTokenStored;
        lastUpdateTime = uint32(lastTimeRewardApplicable());
        if (account != address(0)) {
            rewards[account] = earned(account);
            userRewardPerTokenPaid[account] = newRewardPerTokenStored;
        }
        _;
    }

    function balanceOf(address a) external view returns (uint256) {
        return _balances[a];
    }

    function totalSupply() external view returns (uint256) {
        return _totalSupply;
    }

    function lastTimeRewardApplicable() public view returns (uint256) {
        return block.timestamp < periodFinish ? block.timestamp : periodFinish; // Math.min
    }

    function rewardPerToken() public view returns (uint256) {
        if (_totalSupply == 0) return rewardPerTokenStored;
        unchecked {
            return rewardPerTokenStored
                + ((lastTimeRewardApplicable() - lastUpdateTime) * rewardRate * 1e18 / _totalSupply);
        }
    }

    function earned(address account) public view returns (uint256) {
        unchecked {
            return (_balances[account] * (rewardPerToken() - userRewardPerTokenPaid[account]) / 1e18) + rewards[account];
        }
    }

    function withdraw(uint256 amount) public {
        _withdraw(amount, msg.sender, msg.sender);
    }

    function _withdraw(uint256 amount, address user, address recipient) internal virtual nonReentrant updateReward(user) {
        require(amount != 0, "Cannot withdraw 0");
        unchecked {
            // not using safe math, because there is no way to overflow if stake tokens not overflow
            _totalSupply = _totalSupply - amount; // BUG: wraps
            _balances[user] = _balances[user] - amount; // BUG: wraps (0 - amount)
        }
        require(stakingToken.transfer(recipient, amount), "token transfer failed");
    }
}

contract UmbrellaFixed is UmbrellaVuln {
    constructor(address token) UmbrellaVuln(token) {}

    function _withdraw(uint256 amount, address user, address recipient) internal override nonReentrant updateReward(user) {
        require(amount != 0, "Cannot withdraw 0");
        _totalSupply = _totalSupply - amount; // FIX: checked
        _balances[user] = _balances[user] - amount; // FIX: checked
        require(stakingToken.transfer(recipient, amount), "token transfer failed");
    }
}
