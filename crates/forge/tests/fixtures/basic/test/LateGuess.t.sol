// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Cheats} from "./Cheats.sol";

/// Checks the selector where its ABI puts the bytes, and runs the bytes where their offset says.
contract Smuggled {
    uint256 public ran;

    function execute(address, bytes calldata data) external {
        bytes4 selector;
        assembly {
            selector := calldataload(100)
        }
        require(selector == 0x11223344);
        // Thousands of paths where the bytes are where they belong.
        for (uint256 i = 4; i < 18; i++) {
            if (uint8(data[i]) & 1 == 1) ran++;
        }
        if (bytes4(data[:4]) == 0x55667788) ran = 1000;
    }
}

contract LateGuessTest is Cheats {
    Smuggled smuggled = new Smuggled();

    /// FAIL: the bytes sit past where the check looks, which the search guesses last.
    function check_smuggled_bytes_are_reached() public {
        bytes memory raw = svm.createBytes(320, "raw");
        (bool ok,) = address(smuggled).call(abi.encodePacked(Smuggled.execute.selector, raw));
        ok;
        assert(smuggled.ran() < 1000);
    }

    /// FAIL: only 77 fails, which isn't the value the search first tries for the large term.
    function check_another_value_of_a_large_operand(uint256 x, uint256 y) public pure {
        uint256 term = x;
        unchecked {
            for (uint256 i = 1; i < 200; i++) {
                term = (term ^ (term >> i)) + (y ^ i);
            }
            term = term * (y | 1);
        }
        assert(x != 77 || term == 1);
    }
}

contract SymbolicSelectorTest is Cheats {
    /// PASS: the last byte of `assume(bool)`'s selector is one of three values.
    function check_a_cheat_with_a_symbolic_selector_byte() public {
        bytes memory last = svm.createBytes(1, "last");
        vm.assume(uint8(last[0]) >= 0x61 && uint8(last[0]) <= 0x63);
        (bool ok,) = address(vm).call(abi.encodePacked(hex"4c63e5", last, uint256(1)));
        assert(ok == (last[0] == 0x62));
    }
}

/// Its first function has more paths than any search ends; only `spot` can break it.
contract CrowdedFirst {
    uint256 public total;
    bool public broken;

    function crowd(uint256 bits) external virtual {
        for (uint256 i = 0; i < 64; i++) {
            if (bits >> i & 1 == 1) total += i;
        }
    }

    /// Needs both sides of a branch, so a search that has run out of paths misses it.
    function spot(uint256 bits) external virtual {
        uint256 seen = 1;
        for (uint256 i = 0; i < 4; i++) {
            if (bits >> i & 1 == 1) {
                total++;
                seen = seen * 2 + 1;
            } else {
                seen = seen * 2;
            }
        }
        if (seen == 21) broken = true;
    }
}

contract FairFunctionsTest is Cheats {
    CrowdedFirst target = new CrowdedFirst();

    /// FAIL: `spot` gets its turns while `crowd` goes on.
    function check_no_function_breaks_it() public {
        (bool ok,) = address(target).call(svm.createCalldata("CrowdedFirst"));
        ok;
        assert(!target.broken());
    }

    /// FAIL: as above, where only the target's own dispatcher tells the functions apart.
    function check_no_raw_call_breaks_it() public {
        (bool ok,) = address(target).call(svm.createBytes(36, "raw"));
        ok;
        assert(!target.broken());
    }
}

/// One call of thousands of paths, the first of which break the invariant.
contract ManyPaths {
    bool public broken;
    uint256 public total;

    function run(uint256 bits) external {
        broken = true;
        for (uint256 i = 0; i < 12; i++) {
            if (bits >> i & 1 == 1) total += 1 << i;
        }
    }
}

contract EarlyBatchInvariantTest {
    ManyPaths paths = new ManyPaths();

    function invariant_holds() public view {
        assert(!paths.broken());
    }
}

contract Switch {
    bool public on;

    function set(bool to) external {
        on = to;
    }
}

contract HuntSmallFailureTest {
    Switch target = new Switch();

    /// FAIL after one call, which has two paths.
    function invariant_off() public view {
        assert(!target.on());
    }

    /// Holds, but the other's failure ended the search before its second call.
    function invariant_there() public view {
        assert(address(target) != address(0));
    }
}

contract HuntOneFailureTest {
    ManyPaths paths = new ManyPaths();

    /// FAIL after one call.
    function invariant_not_broken() public view {
        assert(!paths.broken());
    }

    /// Holds at every depth, but none past the other's failure is searched.
    function invariant_bounded() public view {
        assert(paths.total() < type(uint128).max);
    }
}

/// `crowd` has more paths than any search ends, and only the call after `arm` breaks it.
contract PastTheCrowd {
    uint256 public total;
    uint256 public armed;
    bool public broken;

    function crowd(uint256 bits) external {
        for (uint256 i = 0; i < 64; i++) {
            if (bits >> i & 1 == 1) total += i;
        }
    }

    function arm(uint256 code) external {
        if (code == 0xc0de) armed = 1;
    }

    function fire(uint256 code) external {
        if (armed == 1 && code == 0xf12e) broken = true;
    }
}

contract HuntInvariantTest {
    PastTheCrowd target = new PastTheCrowd();

    /// FAIL under `--hunt`: `arm(0xc0de)`, then `fire(0xf12e)`.
    function invariant_not_broken() public view {
        assert(!target.broken());
    }

    /// Holds, which a hunt can't say.
    function invariant_armed_once() public view {
        assert(target.armed() <= 1);
    }
}

contract OneCall {
    bool public broken;
    uint256 public last;

    function set(uint256 code) external {
        if (code == 0xc0de) {
            broken = true;
            return;
        }
        // More than the round may hold, with nothing to go on from in between.
        for (uint256 i = 0; i < 3000; i++) {
            code = uint256(keccak256(abi.encode(code)));
        }
        if (code != 7) last = code;
    }
}

contract HuntCutShortTest {
    OneCall target = new OneCall();

    /// FAIL under `--hunt`, even if each round ends in the middle of the call.
    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}

/// Does more when it is left more than `transfer` and `send` leave.
contract GasWatcher {
    uint256 public seen;

    receive() external payable {
        if (gasleft() > 2300) seen = 1;
    }
}

/// Answers with the gas it has.
contract GasTeller {
    fallback(bytes calldata) external payable returns (bytes memory) {
        return abi.encode(gasleft());
    }
}

contract GasKeeper {
    uint256 public immutable left = gasleft();
}

contract NamedGasTest is Cheats {
    GasWatcher watcher = new GasWatcher();
    address teller = address(new GasTeller());

    /// BOUNDED: a transfer leaves 2300 gas, whatever it moves.
    function check_a_direct_transfer_leaves_little(uint64 value) public {
        payable(address(watcher)).transfer(value);
        assert(watcher.seen() == 0);
    }

    /// BOUNDED: so does one inside a call that names no gas.
    function check_a_transfer_leaves_little(uint64 value) public {
        (bool ok,) = address(this).call(abi.encodeCall(this.pay, (value)));
        ok;
        assert(watcher.seen() == 0);
    }

    /// FAIL.
    function check_a_call_leaves_more(uint64 value) public {
        (bool ok,) = address(watcher).call{value: value}("");
        ok;
        assert(watcher.seen() == 0);
    }

    /// FAIL: 60000 is more than `receive` asks for.
    function check_named_gas_is_not_all(uint64 value) public {
        (bool ok,) = address(watcher).call{value: value, gas: 60000}("");
        ok;
        assert(watcher.seen() == 0);
    }

    /// FAIL: moving value adds 2300 to the gas named.
    function check_the_stipend_is_left(uint64 value) public {
        vm.assume(value != 0);
        assert(this.told(value, 0) < 1000);
    }

    /// BOUNDED: without value nothing is added.
    function check_a_symbolic_amount_bounds(uint32 named) public {
        assert(this.told(0, named) <= named);
    }

    /// BOUNDED: a call can't leave more than the one around it did.
    function check_the_least_gas_named_bounds() public {
        assert(this.told{gas: 50000}(0, 60000) <= 50000);
    }

    /// BOUNDED: nor can a creation.
    function check_a_constructor_has_no_more() public {
        assert(this.kept{gas: 1000000}() <= 1000000);
    }

    function pay(uint64 value) external {
        payable(address(watcher)).transfer(value);
    }

    function told(uint256 value, uint256 named) external returns (uint256) {
        (bool ok, bytes memory answer) = teller.call{value: value, gas: named}("");
        return ok ? abi.decode(answer, (uint256)) : 0;
    }

    function kept() external returns (uint256) {
        return new GasKeeper().left();
    }
}

contract HuntCheckTest {
    /// Holds: PASS in a proof, NOT_FOUND in a hunt.
    function check_holds(uint8 x) public pure {
        assert(uint256(x) + 1 > x);
    }

    /// Every path reverts, which a hunt that leaves paths out can't tell.
    function check_reverts(uint8) public pure {
        revert();
    }

    /// FAIL.
    function check_fails(uint256 x) public pure {
        assert(x != 0xc0de);
    }
}

/// `run` calls the contract itself, whose `setUpOwner` takes lists.
contract Batcher {
    address public owner;

    function run(bytes calldata data) external {
        // Longer than `createCalldata`'s free bytes: only a call laid out inside gets past.
        require(data.length > 1024);
        (bool ok,) = address(this).call(data);
        require(ok);
    }

    function setUpOwner(address[] calldata owners, bytes calldata) external {
        require(msg.sender == address(this) && owners.length == 1);
        owner = owners[0];
    }
}

contract HuntNestedTest is Cheats {
    Batcher target = new Batcher();

    /// FAIL under `--hunt`, whose calls hold calls; BOUNDED without.
    function check_nobody_takes_it() public {
        (bool ok,) = address(target).call(svm.createCalldata("Batcher"));
        ok;
        assert(target.owner() == address(0));
    }
}

/// Only four calls in their order break it, among more that lead nowhere.
contract LongWay {
    uint256 public step;
    mapping(uint256 => uint256) public notes;

    function first() external {
        require(step == 0);
        step = 1;
    }

    function second(uint256 code) external {
        require(step == 1 && code == 0xc0de);
        step = 2;
    }

    function third(address who) external {
        require(step == 2 && who == msg.sender);
        step = 3;
    }

    function lend(bytes calldata data) external {
        notes[0]++;
        LongWayBorrower(msg.sender).onLoan(data);
    }

    /// Only from inside a loan, after the other three.
    function leap() external {
        require(step == 3 && notes[0] > notes[1]);
        step = 100;
    }

    function note(uint256 key, uint256 value) external {
        notes[key + 2] = value;
    }

    function erase(uint256 key) external {
        delete notes[key + 2];
    }

    function pay() external {
        notes[1] = notes[0];
    }

    function swap(uint256 a, uint256 b) external {
        (notes[a + 2], notes[b + 2]) = (notes[b + 2], notes[a + 2]);
    }
}

contract LongWayBorrower is Cheats {
    LongWay immutable way;

    constructor(LongWay target) {
        way = target;
    }

    function transact() public {
        (bool ok,) = address(way).call(svm.createCalldata("LongWay"));
        require(ok);
    }

    function onLoan(bytes calldata) external {
        svm.executeFromHere();
    }
}

contract HuntSequenceTest {
    LongWay target = new LongWay();
    LongWayBorrower borrower = new LongWayBorrower(target);

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(borrower);
    }

    /// FAIL under `--hunt`: `first`, `second`, `third`, then `leap` inside `lend`.
    function invariant_nobody_leaps() public view {
        assert(target.step() != 100);
    }
}

/// As `CrowdedFirst`, but `spot` needs a call before it.
contract CrowdedSecond is CrowdedFirst {
    bool public opened;

    function open() external {
        opened = true;
    }

    /// Leaves no states for the next call to start from.
    function crowd(uint256 bits) external override {
        for (uint256 i = 0; i < 64; i++) {
            if (bits >> i & 1 == 1) total += i;
        }
        revert();
    }

    /// Named to come after `crowd`, and to need both sides of a branch.
    function spotOpened(uint256 bits) external {
        require(opened);
        uint256 seen = 1;
        for (uint256 i = 0; i < 4; i++) {
            if (bits >> i & 1 == 1) {
                total++;
                seen = seen * 2 + 1;
            } else {
                seen = seen * 2;
            }
        }
        if (seen == 21) broken = true;
    }

    function spot(uint256) external pure override {}
}

contract CrowdCaller is Cheats {
    CrowdedSecond immutable target;

    constructor(CrowdedSecond called) {
        target = called;
    }

    function transact() external {
        (bool ok,) = address(target).call(svm.createCalldata("CrowdedSecond"));
        require(ok);
    }
}

contract FairSecondCallTest {
    CrowdedSecond target = new CrowdedSecond();
    CrowdCaller caller = new CrowdCaller(target);

    function targetContracts() public view returns (address[] memory targets) {
        targets = new address[](1);
        targets[0] = address(caller);
    }

    /// FAIL: `open`, then `spotOpened`, which gets its turns while `crowd` goes on.
    function invariant_not_broken() public view {
        assert(!target.broken());
    }
}

/// Its calldata takes many expressions to build.
contract WideFunctions {
    function first(bytes calldata, bytes calldata) external {}
    function second(bytes calldata, bytes calldata) external {}
    function third(bytes calldata, bytes calldata) external {}
}

contract Narrow {
    bool public broken;

    function poke(uint256 value) external {
        if (value == 7) broken = true;
    }
}

contract NarrowAfterWideTest is Cheats {
    address[3] targets = [address(new CrowdedFirst()), address(new WideFunctions()), address(new Narrow())];
    string[3] names = ["CrowdedFirst", "WideFunctions", "Narrow"];

    /// FAIL: `poke` takes few steps, and doesn't wait until `crowd` has cost as much as the
    /// calldata of `WideFunctions`, built between the two.
    function check_a_small_function_comes_early(uint256 which) public {
        for (uint256 i = 0; i < 3; i++) {
            if (which == i) {
                (bool ok,) = targets[i].call(svm.createCalldata(names[i]));
                vm.assume(ok);
                break;
            }
        }
        assert(!Narrow(targets[2]).broken());
    }
}
