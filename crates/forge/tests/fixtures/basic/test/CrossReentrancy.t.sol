// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

import {Cheats} from "./Cheats.sol";

// Cross-function, cross-contract and read-only reentrancy, each next to a version that
// isn't vulnerable. The handlers carry no exploit: their receive() runs
// svm.executeFromHere(), and the search finds which of their functions to run there.

abstract contract Lock {
    bool internal entered;

    modifier nonReentrant() {
        require(!entered);
        entered = true;
        _;
        entered = false;
    }
}

/// withdraw() holds the lock, but transfer(), which moves the same balances, doesn't.
contract SplitLockBank is Lock {
    mapping(address => uint256) public balances;

    function deposit() external payable {
        balances[msg.sender] += msg.value;
    }

    function withdraw() external nonReentrant {
        uint256 amount = balances[msg.sender];
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok);
        balances[msg.sender] = 0;
    }

    function transfer(address to, uint256 amount) external virtual {
        move(to, amount);
    }

    function move(address to, uint256 amount) internal {
        balances[msg.sender] -= amount;
        balances[to] += amount;
    }
}

/// transfer() takes the lock withdraw() holds.
contract SharedLockBank is SplitLockBank {
    function transfer(address to, uint256 amount) external override nonReentrant {
        move(to, amount);
    }
}

contract BankHandler is Cheats {
    SplitLockBank internal immutable bank;
    address public constant MATE = address(0xB0B);

    constructor(SplitLockBank bank_) {
        bank = bank_;
    }

    function deposit() external {
        bank.deposit{value: 1 ether}();
    }

    function withdraw() external {
        bank.withdraw();
    }

    function transferToMate() external {
        bank.transfer(MATE, bank.balances(address(this)));
    }

    receive() external payable {
        svm.executeFromHere();
    }
}

/// invariant_backed FAILs: withdraw()'s callback runs transferToMate() before the
/// balance is cleared, so the handler's mate keeps a balance that was paid out.
contract CrossFunctionReentrancyTest is Cheats {
    SplitLockBank internal bank;
    BankHandler internal handler;

    function setUp() public {
        bank = bank_();
        vm.deal(address(this), 1 ether);
        bank.deposit{value: 1 ether}();
        handler = new BankHandler(bank);
        vm.deal(address(handler), 1 ether);
        handler.deposit();
    }

    function bank_() internal virtual returns (SplitLockBank) {
        return new SplitLockBank();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(handler);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_backed() public view {
        assert(
            address(bank).balance
                >= bank.balances(address(this)) + bank.balances(address(handler)) + bank.balances(handler.MATE())
        );
    }
}

/// BOUNDED: with the lock shared, the callback's transferToMate() reverts.
contract CrossFunctionLockedTest is CrossFunctionReentrancyTest {
    function bank_() internal override returns (SplitLockBank) {
        return new SharedLockBank();
    }
}

/// Shares of a ShareVault, which alone mints and burns them.
contract Shares {
    address internal immutable vault;
    mapping(address => uint256) public balanceOf;

    constructor() {
        vault = msg.sender;
    }

    function mint(address to, uint256 amount) external {
        require(msg.sender == vault);
        balanceOf[to] += amount;
    }

    function burnAll(address from) external {
        require(msg.sender == vault);
        balanceOf[from] = 0;
    }

    function transfer(address to, uint256 amount) external {
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount;
    }
}

/// Pays out a holder's shares, then burns them: its lock doesn't cover Shares.transfer().
contract ShareVault is Lock {
    Shares public immutable shares;

    constructor() {
        shares = new Shares();
    }

    function deposit() external payable nonReentrant {
        shares.mint(msg.sender, msg.value);
    }

    function withdraw() external virtual nonReentrant {
        uint256 amount = shares.balanceOf(msg.sender);
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok);
        shares.burnAll(msg.sender);
    }
}

/// Burns the shares before paying them out.
contract BurnFirstVault is ShareVault {
    function withdraw() external override nonReentrant {
        uint256 amount = shares.balanceOf(msg.sender);
        shares.burnAll(msg.sender);
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok);
    }
}

contract VaultHandler is Cheats {
    ShareVault internal immutable vault;
    address public constant MATE = address(0xB0B);

    constructor(ShareVault vault_) {
        vault = vault_;
    }

    function deposit() external {
        vault.deposit{value: 1 ether}();
    }

    function withdraw() external {
        vault.withdraw();
    }

    function transferToMate() external {
        Shares shares = vault.shares();
        shares.transfer(MATE, shares.balanceOf(address(this)));
    }

    receive() external payable {
        svm.executeFromHere();
    }
}

/// invariant_backed FAILs: withdraw()'s callback moves the shares in Shares, which the
/// vault's lock doesn't cover, before they are burned.
contract CrossContractReentrancyTest is Cheats {
    ShareVault internal vault;
    VaultHandler internal handler;

    function setUp() public {
        vault = vault_();
        vm.deal(address(this), 1 ether);
        vault.deposit{value: 1 ether}();
        handler = new VaultHandler(vault);
        vm.deal(address(handler), 1 ether);
        handler.deposit();
    }

    function vault_() internal virtual returns (ShareVault) {
        return new ShareVault();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(handler);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_backed() public view {
        Shares shares = vault.shares();
        assert(
            address(vault).balance
                >= shares.balanceOf(address(this)) + shares.balanceOf(address(handler))
                    + shares.balanceOf(handler.MATE())
        );
    }
}

/// BOUNDED: the shares are burned before the callback can move them.
contract CrossContractBurnFirstTest is CrossContractReentrancyTest {
    function vault_() internal override returns (ShareVault) {
        return new BurnFirstVault();
    }
}

/// Pays out removed liquidity before lowering its reserve, so price() reads high while the
/// payout's callback runs. Every state change holds the lock; price() doesn't.
contract Pool is Lock {
    uint256 public reserve;
    uint256 public totalShares;
    mapping(address => uint256) public sharesOf;

    function add() external payable nonReentrant returns (uint256 minted) {
        minted = totalShares == 0 ? msg.value : msg.value * totalShares / reserve;
        sharesOf[msg.sender] += minted;
        totalShares += minted;
        reserve += msg.value;
    }

    function remove(uint256 amount) external nonReentrant {
        uint256 paid = amount * reserve / totalShares;
        sharesOf[msg.sender] -= amount;
        totalShares -= amount;
        (bool ok,) = msg.sender.call{value: paid}("");
        require(ok);
        reserve -= paid;
    }

    function price() public view virtual returns (uint256) {
        return reserve * 1e18 / totalShares;
    }
}

/// price() reverts while the lock is held.
contract GuardedPool is Pool {
    function price() public view override returns (uint256) {
        require(!entered);
        return super.price();
    }
}

/// Lends ETH against pool shares, valued at the pool's price().
contract Lender {
    Pool internal immutable pool;
    mapping(address => uint256) public collateral;
    mapping(address => uint256) public debt;

    constructor(Pool pool_) {
        pool = pool_;
    }

    function pledge() external payable {
        collateral[msg.sender] += pool.add{value: msg.value}();
    }

    function value(address user) public view returns (uint256) {
        return collateral[user] * pool.price() / 1e18;
    }

    function borrowMax() external {
        uint256 amount = value(msg.sender) - debt[msg.sender];
        debt[msg.sender] += amount;
        (bool ok,) = msg.sender.call{value: amount}("");
        require(ok);
    }
}

contract LenderHandler is Cheats {
    Pool internal immutable pool;
    Lender internal immutable lender;

    constructor(Pool pool_, Lender lender_) {
        pool = pool_;
        lender = lender_;
    }

    function addLiquidity() external {
        pool.add{value: 1 ether}();
    }

    function pledge() external {
        lender.pledge{value: 1 ether}();
    }

    function removeAll() external {
        pool.remove(pool.sharesOf(address(this)));
    }

    function borrowMax() external {
        lender.borrowMax();
    }

    receive() external payable {
        svm.executeFromHere();
    }
}

/// invariant_covered FAILs: removeAll()'s callback runs borrowMax() while price() reads
/// the old reserve over fewer shares, and the debt outgrows the collateral once the
/// reserve is lowered.
contract ReadOnlyReentrancyTest is Cheats {
    Lender internal lender;
    LenderHandler internal handler;

    function setUp() public {
        Pool pool = pool_();
        vm.deal(address(this), 10 ether);
        pool.add{value: 10 ether}();
        lender = new Lender(pool);
        vm.deal(address(lender), 10 ether);
        handler = new LenderHandler(pool, lender);
        vm.deal(address(handler), 2 ether);
        handler.addLiquidity();
        handler.pledge();
    }

    function pool_() internal virtual returns (Pool) {
        return new Pool();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(handler);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_covered() public view {
        assert(lender.debt(address(handler)) <= lender.value(address(handler)));
    }
}

/// BOUNDED: price() reverts in the callback, and borrowMax() with it.
contract ReadOnlyGuardedTest is ReadOnlyReentrancyTest {
    function pool_() internal override returns (Pool) {
        return new GuardedPool();
    }
}

// GMX V1, July 2025, cut down to its root cause. Shorts opened through the manager are
// also recorded in a tracker, whose average short price the GLP price is computed from.
// The vault also lets an account open a short for itself, but only while leverage is on,
// and only the manager turns it on: around its own increases, and around executing a
// decrease order. The order book refunds the order's ETH while that runs, so the
// account's callback can open a short straight on the vault, which the tracker never sees.

contract GmxVault {
    address internal immutable manager;
    bool public leverageEnabled;
    uint256 public totalShorts;

    constructor() {
        manager = msg.sender;
    }

    function setLeverage(bool enabled) external {
        require(msg.sender == manager);
        leverageEnabled = enabled;
    }

    function increaseShort(address account, uint256 size) external {
        require(leverageEnabled);
        require(allowed(account));
        totalShorts += size;
    }

    function allowed(address account) internal view virtual returns (bool) {
        return msg.sender == manager || msg.sender == account;
    }
}

/// Only the manager increases shorts, as GMX V2 keeps the price update with the order.
contract ManagerOnlyVault is GmxVault {
    function allowed(address) internal view override returns (bool) {
        return msg.sender == manager;
    }
}

contract GmxOrderBook is Lock {
    address internal immutable manager;
    mapping(address => uint256) public orders;

    constructor() {
        manager = msg.sender;
    }

    function placeDecreaseOrder() external payable nonReentrant {
        orders[msg.sender] += msg.value;
    }

    function executeDecreaseOrder(address account) external nonReentrant {
        require(msg.sender == manager);
        uint256 refund = orders[account];
        require(refund > 0);
        orders[account] = 0;
        (bool ok,) = account.call{value: refund}("");
        require(ok);
    }
}

contract GmxManager {
    GmxVault public immutable vault;
    GmxOrderBook public immutable orderBook;
    uint256 public trackedShorts;

    constructor(bool managerOnly) {
        vault = managerOnly ? new ManagerOnlyVault() : new GmxVault();
        orderBook = new GmxOrderBook();
    }

    function increaseShort(uint256 size) external {
        trackedShorts += size;
        vault.setLeverage(true);
        vault.increaseShort(msg.sender, size);
        vault.setLeverage(false);
    }

    /// A keeper's call in GMX; anyone's here.
    function executeDecreaseOrder(address account) external {
        vault.setLeverage(true);
        orderBook.executeDecreaseOrder(account);
        vault.setLeverage(false);
    }
}

contract GmxHandler is Cheats {
    GmxManager internal immutable manager;

    constructor(GmxManager manager_) {
        manager = manager_;
    }

    function placeOrder() external {
        manager.orderBook().placeDecreaseOrder{value: 1 ether}();
    }

    function executeOrder() external {
        manager.executeDecreaseOrder(address(this));
    }

    function shortThroughManager() external {
        manager.increaseShort(1 ether);
    }

    function shortOnVault() external {
        manager.vault().increaseShort(address(this), 1 ether);
    }

    receive() external payable {
        svm.executeFromHere();
    }
}

/// invariant_shorts_tracked FAILs: executeOrder()'s refund runs shortOnVault() while
/// leverage is on, and the vault's shorts outgrow the tracker's.
contract GmxReentrancyTest is Cheats {
    GmxManager internal manager;
    GmxHandler internal handler;

    function setUp() public {
        manager = new GmxManager(managerOnly());
        handler = new GmxHandler(manager);
        vm.deal(address(handler), 1 ether);
        handler.placeOrder();
    }

    function managerOnly() internal pure virtual returns (bool) {
        return false;
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(handler);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_shorts_tracked() public view {
        assert(manager.vault().totalShorts() == manager.trackedShorts());
    }
}

/// BOUNDED: the vault takes increases from the manager only.
contract GmxManagerOnlyTest is GmxReentrancyTest {
    function managerOnly() internal pure override returns (bool) {
        return true;
    }
}

// Curve's pETH pool, July 2023, cut down to its root cause. Vyper 0.2.15 to 0.3.0 gave each
// function marked @nonreentrant('lock') a lock of its own, so add() and remove() each block
// only themselves. remove() pays out before it lowers the supply, and then writes the supply
// it read on entry, so shares minted by an add() inside its payout are lost from the supply.

contract SplitLockPool {
    bool internal adding;
    bool internal removing;
    uint256 public reserve;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;

    function add() external payable {
        enterAdd();
        uint256 minted = totalSupply == 0 ? msg.value : msg.value * totalSupply / reserve;
        balanceOf[msg.sender] += minted;
        totalSupply += minted;
        reserve += msg.value;
        exitAdd();
    }

    function remove(uint256 shares) external {
        enterRemove();
        uint256 supply = totalSupply;
        uint256 paid = shares * reserve / supply;
        reserve -= paid;
        balanceOf[msg.sender] -= shares;
        (bool ok,) = msg.sender.call{value: paid}("");
        require(ok);
        totalSupply = supply - shares;
        exitRemove();
    }

    function enterAdd() internal virtual {
        require(!adding);
        adding = true;
    }

    function exitAdd() internal virtual {
        adding = false;
    }

    function enterRemove() internal virtual {
        require(!removing);
        removing = true;
    }

    function exitRemove() internal virtual {
        removing = false;
    }
}

/// One lock for both, as Vyper 0.3.1 and later compile it.
contract SharedLockPool is SplitLockPool {
    function enterAdd() internal override {
        require(!adding);
        adding = true;
    }

    function exitAdd() internal override {
        adding = false;
    }

    function enterRemove() internal override {
        enterAdd();
    }

    function exitRemove() internal override {
        exitAdd();
    }
}

contract SplitLockPoolHandler is Cheats {
    SplitLockPool internal immutable pool;

    constructor(SplitLockPool pool_) {
        pool = pool_;
    }

    function addLiquidity() external {
        pool.add{value: 1 ether}();
    }

    function removeLiquidity() external {
        pool.remove(pool.balanceOf(address(this)));
    }

    receive() external payable {
        svm.executeFromHere();
    }
}

/// invariant_supply_is_held FAILs: removeLiquidity()'s payout runs addLiquidity(), whose
/// shares the outer remove() then drops from the supply.
contract SplitLockPoolTest is Cheats {
    SplitLockPool internal pool;
    SplitLockPoolHandler internal handler;

    function setUp() public {
        pool = pool_();
        vm.deal(address(this), 10 ether);
        pool.add{value: 10 ether}();
        handler = new SplitLockPoolHandler(pool);
        vm.deal(address(handler), 1 ether);
        handler.addLiquidity();
    }

    function pool_() internal virtual returns (SplitLockPool) {
        return new SplitLockPool();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(handler);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_supply_is_held() public view {
        assert(pool.totalSupply() == pool.balanceOf(address(this)) + pool.balanceOf(address(handler)));
    }
}

/// BOUNDED: with one lock, the payout's addLiquidity() reverts.
contract SharedLockPoolTest is SplitLockPoolTest {
    function pool_() internal override returns (SplitLockPool) {
        return new SharedLockPool();
    }
}

/// Asserts inside the payout callback that the pool's price hasn't risen since the removal
/// began, after running one of its own functions there.
contract PriceWatcher is Cheats {
    Pool internal immutable pool;
    uint256 internal priceBefore;

    constructor(Pool pool_) {
        pool = pool_;
    }

    function addLiquidity() external {
        pool.add{value: 1 ether}();
    }

    function removeAll() external {
        priceBefore = pool.price();
        pool.remove(pool.sharesOf(address(this)));
    }

    receive() external payable {
        svm.executeFromHere();
        assert(pool.price() <= priceBefore);
    }
}

/// The assertion in PriceWatcher's callback FAILs: while the payout runs, price() reads the
/// old reserve over fewer shares. With GuardedPool, price() reverts there instead.
contract CallbackAssertionTest is Cheats {
    PriceWatcher internal watcher;

    function setUp() public {
        Pool pool = pool_();
        vm.deal(address(this), 10 ether);
        pool.add{value: 10 ether}();
        watcher = new PriceWatcher(pool);
        vm.deal(address(watcher), 1 ether);
        watcher.addLiquidity();
    }

    function pool_() internal virtual returns (Pool) {
        return new Pool();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(watcher);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_true() public pure {}
}

contract CallbackAssertionGuardedTest is CallbackAssertionTest {
    function pool_() internal override returns (Pool) {
        return new GuardedPool();
    }
}

/// From withdraw()'s callback, calls the bank itself with calldata createCalldata makes for
/// any of its functions: the bank's own transfer() is the cross-function reentry.
contract BankCaller is Cheats {
    SplitLockBank internal immutable bank;

    constructor(SplitLockBank bank_) {
        bank = bank_;
    }

    function deposit() external {
        bank.deposit{value: 1 ether}();
    }

    function withdraw() external {
        bank.withdraw();
    }

    receive() external payable {
        (bool ok,) = address(bank).call(svm.createCalldata(address(bank)));
        ok;
    }
}

/// invariant_backed FAILs: in withdraw()'s callback, the call createCalldata makes is a
/// transfer() of the balance being paid out, to an account the invariant counts.
contract CreateCalldataReentrancyTest is Cheats {
    SplitLockBank internal bank;
    BankCaller internal caller;

    function setUp() public {
        bank = new SplitLockBank();
        vm.deal(address(this), 1 ether);
        bank.deposit{value: 1 ether}();
        caller = new BankCaller(bank);
        vm.deal(address(caller), 1 ether);
        caller.deposit();
    }

    function targetContracts() public view returns (address[] memory list) {
        list = new address[](1);
        list[0] = address(caller);
    }

    /// @custom:halmos --invariant-depth 1
    function invariant_backed() public view {
        assert(address(bank).balance >= bank.balances(address(this)) + bank.balances(address(caller)));
    }
}

/// Asserts in its constructor.
contract AssertsWhenMade {
    constructor(bool holds) {
        assert(holds);
    }
}

/// check_caught_constructor_assert PASSes, as in forge and halmos: a check_ test that
/// catches a failed assert passes. Only an invariant run's target calls fail on one.
contract NestedPanicTest {
    function check_caught_constructor_assert(bool holds) public {
        try new AssertsWhenMade(holds) {} catch {}
    }
}

contract Pokeable {
    uint256 public pokes;

    function poke() external {
        pokes += 1;
    }
}

/// invariant_catches_an_assert holds after one call, as in forge: an invariant function
/// that catches a failed assert passes, though target calls fail on one.
/// @custom:halmos --invariant-depth 1
contract CaughtAssertInvariantTest {
    Pokeable internal pokeable;

    function setUp() public {
        pokeable = new Pokeable();
    }

    function invariant_catches_an_assert() public {
        try new AssertsWhenMade(false) {} catch {}
    }
}
