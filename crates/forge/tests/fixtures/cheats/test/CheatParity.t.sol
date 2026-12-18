// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

interface Vm {
    function roll(uint256) external;
    function setBlockhash(uint256, bytes32) external;
    function fee(uint256) external;
    function chainId(uint256) external;
    function coinbase(address) external;
    function prevrandao(bytes32) external;
    function prevrandao(uint256) external;
    function getNonce(address) external view returns (uint64);
    function setNonce(address, uint64) external;
    function setNonceUnsafe(address, uint64) external;
    function resetNonce(address) external;
    function computeCreateAddress(address, uint256) external pure returns (address);
    function computeCreate2Address(bytes32, bytes32, address) external pure returns (address);
    function computeCreate2Address(bytes32, bytes32) external pure returns (address);
    function sign(uint256, bytes32) external pure returns (uint8, bytes32, bytes32);
    function signCompact(uint256, bytes32) external pure returns (bytes32, bytes32);
    function addr(uint256) external pure returns (address);
    function cloneAccount(address, address) external;
    function copyStorage(address, address) external;
    function load(address, bytes32) external view returns (bytes32);
    function deal(address, uint256) external;
    function etch(address, bytes calldata) external;
    function assertApproxEqAbs(uint256, uint256, uint256) external pure;
    function assertApproxEqAbs(int256, int256, uint256) external pure;
    function assertEq(bytes calldata, bytes calldata) external pure;
    function assertNotEq(bytes calldata, bytes calldata) external pure;
    function assertEq(string calldata, string calldata) external pure;
    function assertEq(uint256[] calldata, uint256[] calldata) external pure;
    function assertNotEq(uint256[] calldata, uint256[] calldata) external pure;
    function prank(address) external;
    function prank(address, address) external;
    function prank(address, bool) external;
    function prank(address, address, bool) external;
    function startPrank(address) external;
    function startPrank(address, address) external;
    function startPrank(address, bool) external;
    function startPrank(address, address, bool) external;
    function stopPrank() external;
    function readCallers() external returns (uint256, address, address);
    function isIsolateMode() external view returns (bool);
    function warp(uint256) external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256) external returns (bool);
    function revertToStateAndDelete(uint256) external returns (bool);
    function deleteStateSnapshot(uint256) external returns (bool);
    function deleteStateSnapshots() external;
    function snapshot() external returns (uint256);
    function revertTo(uint256) external returns (bool);
    function revertToAndDelete(uint256) external returns (bool);
    function deleteSnapshot(uint256) external returns (bool);
    function deleteSnapshots() external;
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }
    function record() external;
    function stopRecord() external;
    function accesses(address) external returns (bytes32[] memory, bytes32[] memory);
    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
    function getRecordedLogsJson() external returns (string memory);
    function mockCall(address, bytes calldata, bytes calldata) external;
    function mockCall(address, uint256, bytes calldata, bytes calldata) external;
    function mockCall(address, bytes4, bytes calldata) external;
    function mockCall(address, bytes calldata, bytes calldata, bool) external;
    function mockCalls(address, bytes calldata, bytes[] calldata) external;
    function mockCallRevert(address, bytes calldata, bytes calldata) external;
    function mockCallRevert(address, uint256, bytes calldata, bytes calldata) external;
    function clearMockedCalls() external;
    function mockFunction(address, address, bytes calldata) external;
    function toString(address) external pure returns (string memory);
    function expectRevert() external;
    function expectRevert(bytes calldata) external;
    function expectRevert(bytes4) external;
    function expectRevert(address) external;
    function expectRevert(bytes calldata, address) external;
    function expectRevert(bytes4, address) external;
    function expectPartialRevert(bytes4) external;
    function expectPartialRevert(bytes4, address) external;
    struct PotentialRevert {
        address reverter;
        bool partialMatch;
        bytes revertData;
    }
    function expectCall(address, bytes calldata) external;
    function expectCall(address, bytes calldata, uint64) external;
    function expectCall(address, uint256, bytes calldata) external;
    function expectCall(address, uint256, bytes calldata, uint64) external;
    function expectDelegateCall(address, bytes calldata) external;
    function expectCreate(bytes calldata, address) external;
    function getCode(string calldata) external view returns (bytes memory);
    function deployCode(string calldata) external returns (address);
    function deployCode(string calldata, bytes calldata) external returns (address);
    function deployCode(string calldata, bytes32) external returns (address);
    function deployCode(string calldata, bytes calldata, uint256) external returns (address);
    function deployCode(string calldata, bytes calldata, uint256, bytes32) external returns (address);
    function expectCreate2(bytes calldata, address) external;
    function expectEmit() external;
    function expectEmit(address) external;
    function expectEmit(bool, bool, bool, bool) external;
    function expectEmit(bool, bool, bool, bool, address) external;
    function assumeNoRevert() external pure;
    function assumeNoRevert(PotentialRevert calldata) external pure;
    function assumeNoRevert(PotentialRevert[] calldata) external pure;
    struct SignedDelegation { uint8 v; bytes32 r; bytes32 s; uint64 nonce; address implementation; }
    function signDelegation(address, uint256) external returns (SignedDelegation memory);
    function signDelegation(address, uint256, uint64) external returns (SignedDelegation memory);
    function signDelegation(address, uint256, bool) external returns (SignedDelegation memory);
    function attachDelegation(SignedDelegation calldata) external;
    function attachDelegation(SignedDelegation calldata, bool) external;
    function signAndAttachDelegation(address, uint256) external returns (SignedDelegation memory);
    function signAndAttachDelegation(address, uint256, uint64) external returns (SignedDelegation memory);
    function signAndAttachDelegation(address, uint256, bool) external returns (SignedDelegation memory);
}

contract Target {
    mapping(uint256 => uint256) public m;

    function set(uint256 k, uint256 v) external {
        m[k] = v;
    }

    function get(uint256 k) external view returns (uint256) {
        return m[k];
    }
}

/// Sets the base fee from inside a call, which forge's `isolate` runs as a transaction of its
/// own, and reads it there.
contract Feer {
    function setFee(uint256 v) external returns (uint256) {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).fee(v);
        return block.basefee;
    }
}

/// Copies storage and reads it back inside one call, which `isolate` runs as a transaction of
/// its own: a slot the caller loaded is cold there, and stays cold in the copy.
contract Copier {
    function copyAndRead(Target from, Target to) external returns (uint256) {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).copyStorage(address(from), address(to));
        return to.get(1);
    }
}

/// Reports who called it, and, run by `DELEGATECALL`, where it runs.
contract Who {
    uint256 public slot;

    function who() external view returns (address, address) {
        return (msg.sender, tx.origin);
    }

    function nested(Who other) external view returns (address, address, address, address) {
        (address sender, address origin) = other.who();
        return (msg.sender, tx.origin, sender, origin);
    }

    function here() external view returns (address, address, address) {
        return (address(this), msg.sender, tx.origin);
    }

    function write(uint256 v) external {
        slot = v;
    }

    function relay(address to, bytes calldata data) external returns (bytes memory out) {
        bool ok;
        (ok, out) = to.call(data);
        require(ok, "relay");
    }

    function callers() external returns (uint256, address, address) {
        return Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).readCallers();
    }

    function stop() external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).stopPrank();
    }

    receive() external payable {}
}

/// Pranks its own next call, one frame below the test.
contract Pranker {
    function go(Who w, address sender) external returns (address caller) {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).prank(sender);
        (caller,) = w.who();
    }
}

/// Starts a prank of its own, from inside a call another prank gave its sender.
contract Starter {
    function start(address sender) external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).startPrank(sender);
    }
}

contract Made {}

/// A create whose initcode reverts.
contract Plain {
    uint256 public x = 7;
}

contract Deployed {
    uint256 public x;
    address public by;

    constructor(uint256 v) payable {
        x = v;
        by = msg.sender;
    }
}

contract Unmade {
    constructor() {
        revert("unmade");
    }
}

/// What `expectCall` expects.
contract Callee {
    function pay() external payable {}

    function f(uint256 x) external pure returns (uint256) {
        return x;
    }

    function g() external {}

    function fail() external pure {
        revert();
    }

    /// Makes a `Made` from a frame below the test's.
    function make() external returns (address) {
        return address(new Made());
    }

    /// Runs `data` on `code` in this account.
    function delegate(address code, bytes calldata data) external {
        (bool ok,) = code.delegatecall(data);
        require(ok);
    }
}

/// Reverts to a snapshot from a frame below the test's.
contract Reverter {
    function revertTo(uint256 id) external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).revertToState(id);
    }
}

/// Takes a snapshot in a call, which `isolate` runs as a transaction of its own.
contract Snapper {
    function take() external returns (uint256) {
        return Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).snapshotState();
    }
}

/// Reads and writes storage in ways that fail: `record` notes an access before it runs.
contract Accessed {
    uint256 a;
    uint256 b;

    function write() external {
        a = 1;
    }

    function writeAndRevert() external {
        a = 2;
        revert();
    }

    function readB() external view returns (uint256) {
        return b;
    }

    /// A cold `BALANCE` charged after its segment's static gas, so that a call short of gas
    /// can run out at the `SLOAD`'s own static gas.
    function coldRead(address x) external view returns (uint256 v) {
        assembly {
            let ignored := balance(x)
            v := sload(1)
        }
    }
}

/// What an EIP-7702 delegation runs: its own immutable, and the account's storage.
contract DelegateImpl {
    uint256 public immutable id;
    uint256 public stored;

    constructor(uint256 _id) {
        id = _id;
    }

    function store(uint256 value) external {
        stored = value;
    }

    function self() external view returns (address) {
        return address(this);
    }
}

/// Writes its own storage with `Accessed`'s code.
contract Delegator {
    uint256 a;

    function run(Accessed code) external {
        (bool ok,) = address(code).delegatecall(abi.encodeCall(code.write, ()));
        require(ok);
    }

    function runShort(Accessed code, uint256 gas) external {
        (bool ok,) = address(code).delegatecall{gas: gas}(abi.encodeCall(code.readB, ()));
        ok;
    }
}

/// Emits logs, some in calls that revert, which take them back from `recordLogs`.
contract Logger {
    event E(uint256 indexed n, bytes data);

    function emitIt(uint256 n) external {
        emit E(n, "x");
    }

    function emitAndRevert(uint256 n) external {
        emit E(n, "y");
        revert();
    }

    function cheatAndRevert(bytes calldata cheat) external {
        emit E(10, "w");
        (bool ok,) = address(uint160(uint256(keccak256("hevm cheat code")))).call(cheat);
        require(ok);
        emit E(11, "w");
        revert();
    }

    function getAndRevert(uint256 n) external {
        emit E(n, "z");
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).getRecordedLogs();
        emit E(n + 1, "z");
        revert();
    }
}

/// What mocks answer for, and the code `mockFunction` runs in their place.
contract Mocked {
    uint256 immutable n;

    constructor(uint256 n_) {
        n = n_;
    }

    function f(uint256) external view returns (uint256) {
        return n;
    }

    function g() external payable returns (uint256) {
        return n + 1;
    }
}

error Custom(uint256 a);
error Bare();

/// Fails in the ways `expectRevert` and `assumeNoRevert` judge.
contract Thrower {
    uint256 public slot = 1;

    function fail(string memory why) external pure {
        revert(why);
    }

    function custom(uint256 a) external pure {
        revert Custom(a);
    }

    function empty() external pure {
        revert();
    }

    function bare() external pure {
        revert Bare();
    }

    function set(uint256 v) external returns (uint256) {
        slot = v;
        return 7;
    }

    /// Fails in `other`, so `other` is the first reverter.
    function nested(Thrower other) external pure {
        other.fail("inner");
    }

    /// A refund from a frame that then reverts.
    function clearAndRevert() external {
        slot = 0;
        revert("cleared");
    }

    function invalid() external pure {
        assembly {
            invalid()
        }
    }

    function burn() external pure {
        while (true) {}
    }

    function deploy() external returns (address) {
        return address(new Failing());
    }
}

contract Failing {
    constructor() {
        revert("no");
    }
}

/// Sets an expectation in a frame below the test's, which that frame's own end then meets.
contract Expecter {
    function expectThenReturn() external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).expectRevert();
    }

    /// A call to `console.log` doesn't go deeper.
    function expectThenLog() external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).expectRevert();
        (bool ok,) = CONSOLE.staticcall(abi.encodeWithSignature("log(string)", "hi"));
        require(ok, "console");
    }
}

/// Initcode that returns code no create may deploy (EIP-3541).
contract EfCode {
    constructor() {
        assembly {
            mstore8(0, 0xef)
            return(0, 1)
        }
    }
}

/// Emits what `expectEmit` expects, or doesn't.
contract Emitter {
    event Ping(uint256 indexed id, uint256 value);
    event Pong(uint256 value);

    function ping(uint256 id, uint256 value) external {
        emit Ping(id, value);
    }

    function pingTwice(uint256 id, uint256 value) external {
        emit Ping(id, value);
        emit Ping(id, value);
    }

    function pingPong(uint256 id, uint256 value, uint256 pong) external {
        emit Pong(0);
        emit Ping(id, value);
        emit Pong(pong);
    }

    /// A log no event in the project describes, so forge can't name it in messages.
    function raw(uint256 topic, uint256 value) external {
        assembly {
            mstore(0, value)
            log2(0, 32, 0xabcd, topic)
        }
    }

    function rawPair(uint256 topic, uint256 value, uint256 otherTopic, uint256 otherValue) external {
        assembly {
            mstore(0, value)
            log2(0, 32, 0xabcd, topic)
            mstore(0, otherValue)
            log2(0, 32, 0xabcd, otherTopic)
        }
    }

    /// Another event than `raw`'s: topic 0 differs.
    function rawOther(uint256 topic, uint256 value) external {
        assembly {
            mstore(0, value)
            log2(0, 32, 0xabce, topic)
        }
    }

    function rawLong(uint256 topic, uint256 value, uint256 more) external {
        assembly {
            mstore(0, value)
            mstore(32, more)
            log2(0, 64, 0xabcd, topic)
        }
    }

    function rawUnindexed(uint256 value) external {
        assembly {
            mstore(0, value)
            log1(0, 32, 0xabcd)
        }
    }

    function quiet() external {}

    function quietView() external view returns (uint256) {
        return address(this).balance;
    }

    function pingAndRevert(uint256 id, uint256 value) external {
        emit Ping(id, value);
        revert();
    }

    /// A log with no topics, then more work in the same block of code.
    function anon() external {
        assembly {
            log0(0, 0)
            mstore(0, add(mload(0), 1))
            sstore(7, mload(0))
        }
    }
}

/// Calls emitters from a frame below the test's.
contract Relay {
    function quietThenPing(Emitter e) external {
        e.quiet();
        e.ping(1, 2);
    }

    /// Expects a log in its own frame, which its caller emits.
    function expectOnly() external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).expectEmit();
    }

    /// Expects its own log from `e`, in its own frame.
    function expectAndPing(Emitter e) external {
        Vm(address(uint160(uint256(keccak256("hevm cheat code"))))).expectEmit();
        emit Emitter.Ping(5, 6);
        e.ping(5, 6);
    }
}

address constant CONSOLE = 0x000000000000000000636F6e736F6c652e6c6f67;

address constant HISTORY = 0x0000F90827F1C53a10cb7A02335B175320002935;
address constant CREATE2_DEPLOYER = 0x4e59b44847b379578588920cA78FbF26c0B4956C;

contract CheatParityTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    /// Which cheat calls of `test_cheat_calls_with_a_gas_allowance` succeeded, by bit.
    event CheatCalls(uint256 succeeded);

    Target early;
    Target spare;
    uint256 setUpSnapshot;
    Mocked coldMocked;

    function setUp() public {
        early = new Target();
        early.set(5, 55);
        spare = new Target();
        spare.set(9, 99);
        setUpSnapshot = vm.snapshotState();
        vm.record();
        spare.get(9);
        vm.stopRecord();
        vm.mockCall(address(0xC0FFEE), bytes(""), abi.encode(uint256(5)));
        coldMocked = new Mocked(97);
    }

    /// The call `data` to the cheat address fails with forge's `CheatcodeError(message)`.
    function refused(bytes memory data, string memory message) internal {
        (bool ok, bytes memory err) = address(vm).call(data);
        require(!ok, "accepted");
        bytes memory expected = abi.encodeWithSignature("CheatcodeError(string)", message);
        require(keccak256(err) == keccak256(expected), string(err));
    }

    function known(uint256 number) internal pure returns (bytes32) {
        return keccak256(bytes(toDecimal(number)));
    }

    function toDecimal(uint256 v) internal pure returns (string memory) {
        if (v == 0) return "0";
        bytes memory digits;
        while (v > 0) {
            digits = abi.encodePacked(bytes1(uint8(48 + (v % 10))), digits);
            v /= 10;
        }
        return string(digits);
    }

    function history(uint256 number) internal view returns (bytes32) {
        (bool ok, bytes memory data) = HISTORY.staticcall(abi.encode(number));
        require(ok, "history");
        return abi.decode(data, (bytes32));
    }

    function roll_and_blockhash() internal {
        vm.roll(1000);
        require(block.number == 1000, "roll");
        require(blockhash(999) == known(999), "known hash");
        require(blockhash(1000) == 0 && blockhash(743) == 0, "window");
        require(blockhash(744) == known(744), "window edge");
        require(history(500) == known(500), "history filled");
        vm.setBlockhash(990, bytes32(uint256(7)));
        require(blockhash(990) == bytes32(uint256(7)), "set hash");
        require(history(990) == bytes32(uint256(7)), "set history");
        refused(abi.encodeWithSignature("setBlockhash(uint256,bytes32)", 1001, bytes32(0)),
            "vm.setBlockhash: block number must be less than or equal to the current block number");
        // A later roll fills the history from the current block on, with the hash it was set.
        vm.setBlockhash(1000, bytes32(uint256(8)));
        vm.roll(1100);
        require(history(1000) == bytes32(uint256(8)), "rolled over a set hash");
        require(history(1050) == known(1050), "rolled history");
        // A roll past the window fills its last 8191 blocks only.
        vm.roll(20000);
        require(history(20000 - 8191) == known(20000 - 8191), "window's first block");
        vm.roll(3);
        require(block.number == 3, "roll back");
    }

    function block_cheats() internal {
        vm.fee(7);
        require(block.basefee == 7, "fee");
        vm.chainId(99);
        require(block.chainid == 99, "chainId");
        vm.coinbase(address(0xc0ffee));
        require(block.coinbase == address(0xc0ffee), "coinbase");
        vm.prevrandao(bytes32(uint256(5)));
        require(block.prevrandao == 5, "prevrandao bytes32");
        vm.prevrandao(uint256(6));
        require(block.prevrandao == 6, "prevrandao uint256");
        // Set inside an isolated call, it is what `BASEFEE` reads there and after.
        Feer feer = new Feer();
        require(feer.setFee(9) == 9, "fee inside");
        require(block.basefee == 9, "fee after");
        refused(abi.encodeWithSignature("fee(uint256)", uint256(1) << 64),
            "vm.fee: base fee must be less than 2^64");
        refused(abi.encodeWithSignature("chainId(uint256)", uint256(1) << 64),
            "vm.chainId: chain ID must be less than 2^64");
        refused(abi.encodeWithSignature("difficulty(uint256)", 1),
            "vm.difficulty: `difficulty` is not supported after the Paris hard fork, use `prevrandao` instead; see EIP-4399: https://eips.ethereum.org/EIPS/eip-4399");
    }

    function nonces() internal {
        address a = address(0xa11ce);
        require(vm.getNonce(a) == 0, "fresh nonce");
        vm.setNonce(a, 5);
        require(vm.getNonce(a) == 5, "setNonce");
        refused(abi.encodeWithSignature("setNonce(address,uint64)", a, uint64(4)),
            "vm.setNonce: new nonce (4) must be strictly equal to or higher than the account's current nonce (5)");
        vm.setNonceUnsafe(a, 2);
        require(vm.getNonce(a) == 2, "setNonceUnsafe");
        vm.resetNonce(a);
        require(vm.getNonce(a) == 0, "reset EOA");
        vm.resetNonce(address(early));
        require(vm.getNonce(address(early)) == 1, "reset contract");
        address delegating = address(0xde1e);
        vm.etch(delegating, abi.encodePacked(hex"ef0100", address(0xbeef)));
        vm.setNonce(delegating, 3);
        vm.resetNonce(delegating);
        require(vm.getNonce(delegating) == 0, "reset delegating EOA");
        // getNonce warmed it: this costs a warm account's read.
        require(address(0x5eed).balance == 0, "cold");
        vm.getNonce(address(0x5eed1));
        require(address(0x5eed1).balance == 0, "warm");
    }

    function create_addresses() internal {
        address predicted = vm.computeCreateAddress(address(this), vm.getNonce(address(this)));
        require(address(new Target()) == predicted, "create");
        bytes32 salt = bytes32(uint256(42));
        bytes32 hash = keccak256(type(Target).creationCode);
        predicted = vm.computeCreate2Address(salt, hash, address(this));
        require(address(new Target{salt: salt}()) == predicted, "create2");
        address viaDeployer = address(uint160(uint256(keccak256(
            abi.encodePacked(bytes1(0xff), CREATE2_DEPLOYER, salt, hash)))));
        require(vm.computeCreate2Address(salt, hash) == viaDeployer, "create2 deployer");
        refused(abi.encodeWithSignature("computeCreateAddress(address,uint256)", address(this), uint256(1) << 64),
            "vm.computeCreateAddress: nonce must be less than 2^64");
    }

    function sign() internal {
        uint256 key = 0xa11ce;
        bytes32 digest = keccak256("message");
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(key, digest);
        require(ecrecover(digest, v, r, s) == vm.addr(key), "sign");
        (bytes32 cr, bytes32 vs) = vm.signCompact(key, digest);
        require(cr == r, "compact r");
        require(vs == (s | bytes32(uint256(v - 27) << 255)), "compact vs");
        refused(abi.encodeWithSignature("sign(uint256,bytes32)", 0, digest),
            "vm.sign: private key cannot be 0");
        refused(abi.encodeWithSignature("signCompact(uint256,bytes32)", 0, digest),
            "vm.signCompact: private key cannot be 0");
    }

    function clone_and_copy() internal {
        Target t = new Target();
        t.set(1, 11);
        t.set(2, 22);
        vm.deal(address(t), 3);
        address clone = address(0xc10e);
        vm.cloneAccount(address(t), clone);
        require(Target(clone).get(1) == 11 && Target(clone).get(2) == 22, "cloned slots");
        require(clone.balance == 3, "cloned balance");
        require(vm.getNonce(clone) == vm.getNonce(address(t)), "cloned nonce");
        // The clone's slot 1 had nothing loaded, so its original is zero: this write to a
        // dirty slot costs a warm one's.
        Target(clone).set(1, 12);
        // `early`'s slot 5 was written in setUp and not loaded here, so it isn't cloned.
        address late = address(0xc10e2);
        vm.cloneAccount(address(early), late);
        require(Target(late).get(5) == 0, "unloaded slot not cloned");
        vm.copyStorage(address(t), address(spare));
        require(spare.get(1) == 11 && spare.get(2) == 22, "copied slots");
        Target other = new Target();
        // forge 1.10.1 copies nothing here with isolate on: the call, a transaction of its own,
        // hasn't loaded `t`'s slot. ouroboros keeps 1.9.0's copy, of every slot the test loaded.
        require(new Copier().copyAndRead(t, other) == 11, "copied inside a call");
    }

    function copy_keeps_other_slots() internal {
        Target t = new Target();
        t.set(1, 11);
        // `spare` writes slot 9, set in setUp, then takes `t`'s loaded slots, one by one: slot
        // 9, which `t` never loaded, keeps the write.
        spare.set(9, 100);
        vm.copyStorage(address(t), address(spare));
        require(spare.get(1) == 11, "copied slot");
        require(spare.get(9) == 100, "kept slot");
        // The copy is a write: slot 1's original stays what it was before the transaction,
        // which prices the store after it.
        spare.set(1, 12);
        require(spare.get(1) == 12, "stored over the copy");
    }

    function load_and_deal_warm() internal {
        require(vm.load(address(early), bytes32(uint256(5))) == 0, "load mapping slot");
        // `load` warms the slot, `spare`'s at slot 1 here, unread so far, and `getNonce`
        // the account.
        vm.load(address(this), bytes32(uint256(1)));
        require(address(spare) != address(0), "warm slot");
        vm.getNonce(address(spare));
        require(address(spare).balance == 0, "warm account");
        vm.load(address(0x10ad), bytes32(0));
        require(address(0x10ad).balance == 0, "load warmed");
        vm.deal(address(0xdea1), 1);
        require(address(0xdea1).balance == 1, "deal warmed");
    }

    address constant ALICE = address(0xA11CE);
    address constant BOB = address(0xB0B);

    function prank_sender_and_origin() internal {
        address origin = tx.origin;
        // `isolate` runs each call from the test as a transaction, with `tx.origin` kept.
        Who w = new Who();
        vm.prank(ALICE, BOB);
        (address s, address o) = w.who();
        require(s == ALICE, "sender");
        require(o == BOB, "origin");
        require(tx.origin == origin, "origin back");
        (s, o) = w.who();
        require(s == address(this), "prank over");
        require(o == origin, "origin over");
        vm.startPrank(ALICE, BOB);
        (s, o) = w.who();
        require(s == ALICE && o == BOB, "start");
        (address s1, address o1, address s2, address o2) = w.nested(w);
        require(s1 == ALICE && s2 == address(w), "nested sender");
        require(o1 == BOB && o2 == BOB, "nested origin");
        require(tx.origin == origin, "origin between calls");
        // A call from the test made deeper, through a re-entry, keeps its sender.
        bytes memory out = w.relay(address(this), abi.encodeCall(this.reenter, (w)));
        (s1, o1) = abi.decode(out, (address, address));
        require(s1 == address(this) && o1 == BOB, "deeper call from the setter");
        // A deeper frame sees the prank, and its `stopPrank` ends only its own.
        (uint256 mode, address s3, address o3) = w.callers();
        require(mode == 4 && s3 == ALICE && o3 == BOB, "callers deeper");
        w.stop();
        (s,) = w.who();
        require(s == ALICE, "an inner stopPrank leaves the outer prank");
        vm.stopPrank();
        (s,) = w.who();
        require(s == address(this), "stopped");
        Pranker p = new Pranker();
        require(p.go(w, ALICE) == ALICE, "inner prank");
        (s,) = w.who();
        require(s == address(this), "inner prank stays inside");
    }

    function reenter(Who w) external view returns (address, address) {
        return w.who();
    }

    function prank_spending() internal {
        Who w = new Who();
        vm.prank(ALICE);
        vm.getNonce(ALICE);
        (address s,) = w.who();
        require(s == ALICE, "a cheat call doesn't spend");
        vm.prank(ALICE);
        (bool ok,) = address(0x1234).call("");
        require(ok, "eoa");
        (s,) = w.who();
        require(s == address(this), "an EOA call spends");
        vm.prank(ALICE);
        bytes memory data = abi.encodeCall(Who.who, ());
        address coded;
        assembly {
            ok := callcode(gas(), w, 0, add(data, 32), mload(data), 0, 64)
            coded := mload(0)
        }
        require(ok && coded == ALICE, "callcode pranked");
        vm.prank(ALICE);
        (ok, data) = address(w).delegatecall(abi.encodeCall(Who.here, ()));
        (, s,) = abi.decode(data, (address, address, address));
        require(s == msg.sender, "delegatecall unpranked");
        (s,) = w.who();
        require(s == address(this), "a delegatecall spends");
        vm.deal(ALICE, 10);
        vm.prank(ALICE);
        (ok,) = address(w).call{value: 3}("");
        require(ok && ALICE.balance == 7 && address(w).balance == 3, "pranked value");
        uint64 nonce = vm.getNonce(ALICE);
        vm.prank(ALICE);
        Made made = new Made();
        require(address(made) == vm.computeCreateAddress(ALICE, nonce), "pranked create");
        // A create that fails before it runs, for want of value, still spends the prank.
        vm.prank(ALICE);
        bytes memory init = type(Made).creationCode;
        address failed;
        assembly {
            failed := create(100, add(init, 32), mload(init))
        }
        require(failed == address(0), "underfunded create");
        (s,) = w.who();
        require(s == address(this), "a failed create spends");
        // `isolate` runs each as a transaction. A call's bumps the nonce before its frame
        // fails; a create's would in its frame, after the check.
        require(vm.getNonce(ALICE) == nonce + 1, "underfunded create's nonce");
        vm.prank(ALICE);
        (ok,) = address(w).call{value: 100}("");
        uint256 bumps = vm.isIsolateMode() ? 1 : 0;
        require(!ok && vm.getNonce(ALICE) == nonce + 1 + bumps, "underfunded call");
        // A static call under `isolate` leaves every account cold; a pranked call, here a
        // `CALLCODE`, which isn't isolated, loads its sender again.
        vm.startPrank(ALICE);
        w.who();
        data = abi.encodeCall(Who.who, ());
        assembly {
            ok := callcode(gas(), w, 0, add(data, 32), mload(data), 0, 64)
        }
        vm.stopPrank();
        require(ok && ALICE.balance == 7, "warm again");
        // `prank` loads its sender, which warms it.
        vm.prank(address(0xc01d));
        require(address(0xc01d).balance == 0, "warm");
        w.who();
    }

    function prank_refusals() internal {
        Who w = new Who();
        vm.prank(ALICE);
        refused(abi.encodeWithSignature("prank(address)", BOB),
            "vm.prank: cannot overwrite a prank until it is applied at least once");
        w.who();
        vm.startPrank(ALICE);
        w.who();
        refused(abi.encodeWithSignature("prank(address)", BOB),
            "vm.prank: cannot override an ongoing prank with a single vm.prank; use vm.startPrank to override the current prank");
        vm.startPrank(BOB);
        (address s,) = w.who();
        require(s == BOB, "restarted");
        vm.stopPrank();
        refused(abi.encodeWithSignature("prank(address,bool)", ALICE, true),
            "vm.prank: cannot `prank` delegate call from an EOA");
        refused(abi.encodeWithSignature("startPrank(address,address,bool)", ALICE, BOB, true),
            "vm.startPrank: cannot `prank` delegate call from an EOA");
    }

    function prank_delegate() internal {
        Who w = new Who();
        address t = address(early);
        vm.startPrank(t, true);
        (bool ok, bytes memory data) = address(w).delegatecall(abi.encodeCall(Who.here, ()));
        (address self_, address s,) = abi.decode(data, (address, address, address));
        require(ok && self_ == t && s == t, "delegate pranked");
        (ok,) = address(w).delegatecall(abi.encodeCall(Who.write, (77)));
        require(ok && vm.load(t, 0) == bytes32(uint256(77)), "wrote the pranked account");
        (s,) = w.who();
        require(s == t, "pranks calls too");
        (address callee,,) = w.here();
        require(callee == address(w), "a call runs in its callee");
        vm.stopPrank();
        // The delegatecall alone applies it, so another prank may replace it.
        vm.startPrank(t, true);
        (ok,) = address(w).delegatecall(abi.encodeCall(Who.here, ()));
        vm.startPrank(ALICE);
        (s,) = w.who();
        require(s == ALICE, "replaced");
        vm.stopPrank();
        vm.prank(t, BOB, true);
        (ok, data) = address(w).delegatecall(abi.encodeCall(Who.here, ()));
        (self_, s,) = abi.decode(data, (address, address, address));
        (,, address o) = abi.decode(data, (address, address, address));
        require(self_ == t && s == t && o == BOB, "delegate origin");
        (s,) = w.who();
        require(s == address(this), "single delegate prank over");
    }

    function prank_in_flight() internal {
        Who w = new Who();
        // A `vm.prank` stays in force, used, until its call returns, so the callee sees it.
        vm.prank(ALICE);
        (uint256 mode, address s, address o) = w.callers();
        require(mode == 3 && s == ALICE && o == tx.origin, "callers inside the pranked call");
        (s,) = w.who();
        require(s == address(this), "over once the call returned");
        // Being used, it lets the callee make a `vm.prank` of its own, but not a `startPrank`.
        Pranker p = new Pranker();
        vm.prank(ALICE);
        require(p.go(w, BOB) == BOB, "a prank inside the pranked call");
        Starter starter = new Starter();
        vm.prank(ALICE);
        (bool ok, bytes memory err) = address(starter).call(abi.encodeCall(Starter.start, (BOB)));
        bytes memory refusal = abi.encodeWithSignature(
            "CheatcodeError(string)",
            "vm.startPrank: cannot override an ongoing prank with a single vm.prank; use vm.startPrank to override the current prank"
        );
        require(!ok && keccak256(err) == keccak256(refusal), "a startPrank inside the pranked call");
        (s,) = w.who();
        require(s == address(this), "over once the reverted call returned");
        // forge's cheats don't prank a call to `console.log`, nor end a prank there.
        vm.prank(ALICE);
        (ok,) = CONSOLE.staticcall(abi.encodeWithSignature("log(string)", "hi"));
        require(ok, "console");
        refused(abi.encodeWithSignature("prank(address)", BOB),
            "vm.prank: cannot overwrite a prank until it is applied at least once");
        (s,) = w.who();
        require(s == ALICE, "console.log leaves the prank");
        // A `deployCode`'s create ends it as a call does, though no call follows.
        vm.prank(ALICE);
        vm.deployCode("CheatParity.t.sol:Plain");
        (mode,,) = vm.readCallers();
        require(mode == 0, "deployCode ends the prank");
    }

    function cheat_account_hashes() internal view {
        // forge gives the cheatcode account code `0x00` but not that code's hash; svm's account
        // is one forge doesn't have.
        require(address(vm).codehash == 0xb0450508e5a2349057c3b4c9c84524d62be4bb17e565dbe2df34725a26872291, "cheatcodes");
        require(address(0xF3993A62377BCd56AE39D773740A5390411E8BC9).codehash == 0, "svm");
    }

    function read_callers() internal {
        address origin = tx.origin;
        (uint256 mode, address s, address o) = vm.readCallers();
        require(mode == 0 && s == origin && o == origin, "none");
        vm.prank(ALICE);
        (mode, s, o) = vm.readCallers();
        require(mode == 3 && s == ALICE && o == origin, "prank");
        vm.stopPrank();
        vm.startPrank(ALICE, BOB);
        (mode, s, o) = vm.readCallers();
        require(mode == 4 && s == ALICE && o == BOB, "recurrent");
        vm.stopPrank();
    }

    function snapshots() internal {
        vm.roll(500);
        vm.warp(1000);
        uint256 id = vm.snapshotState();
        require(setUpSnapshot == 0 && id == 1, "ids count up from 0");
        early.set(5, 66);
        vm.deal(address(early), 7);
        vm.setNonce(address(early), 9);
        vm.roll(600);
        vm.warp(2000);
        vm.fee(3);
        vm.setBlockhash(450, bytes32(uint256(4)));
        vm.etch(address(0xc0de), hex"00");
        require(vm.revertToState(id), "revert");
        require(early.get(5) == 55 && address(early).balance == 0, "storage and balance back");
        require(vm.getNonce(address(early)) == 1 && address(0xc0de).code.length == 0, "nonce and code back");
        require(block.number == 500 && block.timestamp == 1000 && block.basefee == 0, "block back");
        require(blockhash(450) == known(450), "block hash back");
        // `revertToState` keeps the snapshot.
        early.set(5, 77);
        require(vm.revertToState(id) && early.get(5) == 55, "kept");
        early.set(5, 88);
        require(vm.revertToStateAndDelete(id) && early.get(5) == 55, "deleted");
        require(!vm.revertToState(id), "gone");
        // Warm slots and accounts go back to cold.
        uint256 cold = vm.snapshotState();
        spare.get(9);
        vm.load(address(0xbeef), 0);
        require(vm.revertToState(cold), "revert warmth");
        require(spare.get(9) == 99 && address(0xbeef).balance == 0, "cold again");
        require(vm.deleteStateSnapshot(cold) && !vm.deleteStateSnapshot(cold), "delete");
        // The older names.
        early.set(1, 1);
        uint256 old = vm.snapshot();
        require(old == cold + 1, "old name id");
        early.set(1, 2);
        require(vm.revertTo(old) && early.get(1) == 1, "revertTo");
        early.set(1, 3);
        require(vm.revertToAndDelete(old) && early.get(1) == 1 && !vm.deleteSnapshot(old), "old delete");
        early.set(1, 4);
        uint256 last = vm.snapshotState();
        vm.deleteSnapshots();
        require(!vm.revertToState(last), "all deleted");
        early.set(1, 5);
        vm.snapshotState();
        vm.deleteStateSnapshots();
    }

    /// Not a test: what the concrete interpreter refuses (`setup_equality.rs`).
    function nested_snapshot_revert() public {
        uint256 id = vm.snapshotState();
        new Reverter().revertTo(id);
    }

    /// Not a test: refused under `isolate` (`setup_equality.rs`).
    /// Ends with an emit expected: forge fails the test.
    function unmet_root_emit() public {
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
    }

    /// Reverts with an emit expected, which forge keeps for the next transaction.
    function expect_emit_then_revert() public {
        vm.expectEmit();
        revert();
    }

    function quiet_root() public {}

    /// End with a call or a create expected: forge fails the test.
    function unmet_root_call() public {
        vm.expectCall(address(early), abi.encodeCall(Target.get, (5)));
    }

    function unmet_root_create() public {
        vm.expectCreate(type(Made).runtimeCode, address(this));
    }

    /// Meets a counted expectation, which forge keeps: another call in a later transaction
    /// exceeds its count.
    function counted_call() public {
        vm.expectCall(address(early), abi.encodeCall(Target.get, (5)), 1);
        early.get(5);
    }

    function call_early() public {
        early.get(5);
    }

    function expected_twice_called_once() public {
        vm.expectCall(address(early), abi.encodeCall(Target.get, (5)));
        vm.expectCall(address(early), abi.encodeCall(Target.get, (5)));
        early.get(5);
    }

    /// Only a DELEGATECALL meets `expectDelegateCall`, which stands apart from `expectCall`.
    function delegate_expected_called() public {
        vm.expectCall(address(early), abi.encodeCall(Target.get, (5)));
        vm.expectDelegateCall(address(early), abi.encodeCall(Target.get, (5)));
        early.get(5);
    }

    /// Creates that differ from the one expected in the deployer, the kind or the code.
    function create_by_another() public {
        vm.expectCreate(type(Made).runtimeCode, address(early));
        new Made();
    }

    function create_of_another_kind() public {
        vm.expectCreate2(type(Made).runtimeCode, address(this));
        new Made();
    }

    function create_of_other_code() public {
        vm.expectCreate(type(Made).runtimeCode, address(this));
        new Target();
    }

    function isolated_snapshot_revert() public {
        uint256 id = new Snapper().take();
        require(vm.revertToState(id), "revert");
    }

    function snapshot_from_set_up() internal {
        early.set(5, 1);
        spare.set(9, 2);
        Target made = new Target();
        require(vm.revertToState(setUpSnapshot), "revert");
        require(early.get(5) == 55 && spare.get(9) == 99, "set up's state");
        // setUp's writes are accepted: slot 5's original is 55 now, which prices this store.
        early.set(5, 56);
        require(early.get(5) == 56, "stored after the revert");
        require(address(made).code.length == 0, "created since gone");
    }

    function records() internal {
        Accessed r = new Accessed();
        vm.record();
        r.write();
        r.readB();
        (bytes32[] memory reads, bytes32[] memory writes) = vm.accesses(address(r));
        require(reads.length == 2 && writes.length == 1, "sstore reads and writes");
        require(reads[0] == 0 && writes[0] == 0 && reads[1] == bytes32(uint256(1)), "slots");
        try r.writeAndRevert() {} catch {}
        (bool ok,) = address(r).staticcall(abi.encodeCall(r.write, ()));
        require(!ok, "static write fails");
        (reads, writes) = vm.accesses(address(r));
        require(reads.length == 4 && writes.length == 3, "failed writes stay");
        Delegator d = new Delegator();
        d.run(r);
        (reads, writes) = vm.accesses(address(d));
        require(reads.length == 1 && writes.length == 1, "delegatecall: the storage's account");
        vm.stopRecord();
        r.write();
        (reads, writes) = vm.accesses(address(r));
        require(reads.length == 4 && writes.length == 3, "stopped");
        (reads,) = vm.accesses(address(this));
        require(reads.length == 0, "own storage untouched");
        vm.record();
        (reads, writes) = vm.accesses(address(r));
        require(reads.length == 0 && writes.length == 0, "record clears");
    }

    /// A cheat called with a gas allowance from none to more than the frame has: what each
    /// call is charged, and whether it succeeds, shows in the test's gas (argotorg/hevm#1281).
    /// Not run on the engine, which doesn't model gas.
    function test_cheat_calls_with_a_gas_allowance() public {
        bytes memory call = abi.encodeWithSignature("addr(uint256)", 1);
        uint256 succeeded;
        uint256[5] memory allowances = [uint256(0), 1, 50, 1_000_000, type(uint64).max];
        for (uint256 i = 0; i < allowances.length; i++) {
            (bool ok,) = address(vm).call{gas: allowances[i]}(call);
            if (ok) succeeded |= 1 << i;
        }
        (bool short,) =
            address(vm).staticcall{gas: 10}(abi.encodeWithSignature("getNonce(address)", address(this)));
        if (short) succeeded |= 1 << 5;
        emit CheatCalls(succeeded);
    }

    /// Not run on the engine, which doesn't model gas.
    function test_records_out_of_gas() public {
        Accessed fresh = new Accessed();
        Target t = new Target();
        vm.record();
        for (uint256 g = 0; g < 700; g++) {
            try fresh.readB{gas: g}() {} catch {}
            try t.get{gas: g}(7) {} catch {}
        }
        Accessed cold = new Accessed();
        for (uint256 g = 2600; g < 3400; g++) {
            try cold.coldRead{gas: g}(address(uint160(g))) {} catch {}
        }
        Delegator d = new Delegator();
        for (uint256 g = 0; g < 700; g++) {
            d.runShort(fresh, g);
        }
        (bytes32[] memory delegated,) = vm.accesses(address(d));
        (bytes32[] memory reads,) = vm.accesses(address(fresh));
        (bytes32[] memory mapped,) = vm.accesses(address(t));
        (bytes32[] memory late,) = vm.accesses(address(cold));
        // From forge: the reads start where the call's gas reaches the `SLOAD`, its static gas
        // left unpaid.
        require(reads.length == 517 && mapped.length == 208 && late.length == 354
                && delegated.length == 517, "reads out of gas");
    }

    /// The data a call to `target` with `data` fails with, which it must.
    function failure(address target, bytes memory data) internal returns (bytes memory) {
        (bool ok, bytes memory err) = target.call(data);
        require(!ok, "succeeded");
        return err;
    }

    /// The selector of what a call to `target` with `data` fails with, which it must, the
    /// rest left uncopied: forge names custom errors in its messages from the project's
    /// ABIs, which the interpreters show as hex, so their lengths differ.
    function failureSelector(address target, bytes memory data) internal returns (bytes4 selector) {
        bool ok;
        assembly {
            ok := call(gas(), target, 0, add(data, 32), mload(data), 0, 0)
            returndatacopy(0, 0, 4)
            selector := and(mload(0), shl(224, 0xffffffff))
        }
        require(!ok, "succeeded");
    }

    function cheatcodeError(string memory message) internal pure returns (bytes memory) {
        return abi.encodeWithSignature("CheatcodeError(string)", message);
    }

    function same(bytes memory a, bytes memory b) internal pure returns (bool) {
        return keccak256(a) == keccak256(b);
    }

    function expected_reverts() internal {
        Thrower t = new Thrower();
        Thrower u = new Thrower();
        vm.expectRevert();
        (bool ok, bytes memory out) = address(t).call(abi.encodeCall(Thrower.empty, ()));
        require(ok && out.length == 8192 && keccak256(out) == keccak256(new bytes(8192)), "any revert");
        vm.expectRevert(bytes("why"));
        t.fail("why");
        vm.expectRevert(abi.encodeWithSignature("Error(string)", "why"));
        t.fail("why");
        vm.expectRevert(abi.encodeWithSelector(Custom.selector, 5));
        t.custom(5);
        vm.expectPartialRevert(Custom.selector);
        t.custom(6);
        vm.expectRevert(Bare.selector);
        t.bare();
        vm.expectRevert(Custom.selector);
        bytes4 cheatcodeErrorSelector = bytes4(keccak256("CheatcodeError(string)"));
        require(failureSelector(address(t), abi.encodeCall(Thrower.custom, (6))) == cheatcodeErrorSelector,
            "selector only");
        bytes memory err;
        vm.expectRevert(bytes("why"));
        err = failure(address(t), abi.encodeCall(Thrower.fail, ("not")));
        require(same(err, cheatcodeError("Error != expected error: not != why")), string(err));
        vm.expectRevert(bytes("a"));
        err = failure(address(t), abi.encodeCall(Thrower.empty, ()));
        require(same(err, cheatcodeError("call reverted as expected, but without data")), string(err));
        // A success fails instead, and keeps what it did, but not its refund.
        vm.expectRevert();
        err = failure(address(t), abi.encodeCall(Thrower.set, (0)));
        require(same(err, cheatcodeError("next call did not revert as expected")), string(err));
        require(t.slot() == 0, "kept the success's write");
        t.set(1);
        // Set in a frame that then ends without a call of its own.
        Expecter e = new Expecter();
        err = failure(address(e), abi.encodeCall(Expecter.expectThenReturn, ()));
        require(same(err, cheatcodeError("call didn't revert at a lower depth than cheatcode call depth")),
            string(err));
        err = failure(address(e), abi.encodeCall(Expecter.expectThenLog, ()));
        require(same(err, cheatcodeError("call didn't revert at a lower depth than cheatcode call depth")),
            string(err));
        // The first account to fail is the reverter.
        vm.expectRevert(address(u));
        t.nested(u);
        vm.expectRevert(bytes("inner"), address(u));
        t.nested(u);
        vm.expectRevert(address(t));
        err = failure(address(t), abi.encodeCall(Thrower.nested, (u)));
        require(same(err, cheatcodeError(string.concat("Reverter != expected reverter: ",
            vm.toString(address(u)), " != ", vm.toString(address(t))))), string(err));
        vm.expectPartialRevert(Custom.selector, address(t));
        t.custom(1);
        vm.expectRevert(Custom.selector, address(t));
        require(failureSelector(address(t), abi.encodeCall(Thrower.custom, (1))) == cheatcodeErrorSelector,
            "selector and reverter");
        // Cheats and console.log don't meet it; the call after does.
        vm.expectRevert();
        refused(abi.encodeWithSignature("expectRevert()"),
            "vm.expectRevert: you must call another function prior to expecting a second revert");
        (ok,) = CONSOLE.staticcall(abi.encodeWithSignature("log(string)", "hi"));
        require(ok, "console");
        t.empty();
        // A mocked revert.
        vm.mockCallRevert(address(u), abi.encodeCall(Thrower.set, (3)), bytes("mocked"));
        vm.expectRevert(bytes("mocked"));
        u.set(3);
        // The refund of a frame that reverted as expected.
        vm.expectRevert(bytes("cleared"));
        t.clearAndRevert();
        require(t.slot() == 1, "reverted");
        // A create that reverts as expected returns address 1.
        vm.expectRevert(bytes("no"));
        Failing f = new Failing();
        require(address(f) == address(1), "dummy address");
        vm.expectRevert(bytes("no"));
        require(t.deploy() == address(0), "deeper create");
        // A create's reverter is the account its initcode ran at.
        address next = vm.computeCreateAddress(address(this), vm.getNonce(address(this)));
        vm.expectRevert(next);
        f = new Failing();
        require(address(f) == address(1), "create's reverter");
        next = vm.computeCreateAddress(address(this), vm.getNonce(address(this)));
        vm.expectRevert(address(t));
        try new Failing() {
            revert("deployed");
        } catch (bytes memory why) {
            require(same(why, cheatcodeError(string.concat("Reverter != expected reverter: ",
                vm.toString(next), " != ", vm.toString(address(t))))), string(why));
        }
        // A create whose code can't be deployed halts, with no data, so it doesn't meet an
        // expected reason. The message is read by its selector only, as forge names the
        // failure for both sides.
        vm.expectRevert(bytes(hex"ef"));
        bytes memory init = type(EfCode).creationCode;
        address made;
        bytes4 selector;
        assembly {
            made := create(0, add(init, 32), mload(init))
            if gt(returndatasize(), 3) {
                returndatacopy(0, 0, 4)
                selector := and(mload(0), shl(224, 0xffffffff))
            }
        }
        require(made == address(0) && selector == cheatcodeErrorSelector, "rejected code");
        vm.expectRevert();
        err = failure(address(this), abi.encodeCall(this.makeMade, ()));
        require(same(err, cheatcodeError("next call did not revert as expected")), string(err));
    }

    function makeMade() external returns (address) {
        return address(new Made());
    }

    function assumed_no_reverts() internal {
        Thrower t = new Thrower();
        Thrower u = new Thrower();
        bytes memory assumeMagic = bytes("FOUNDRY::ASSUME");
        vm.assumeNoRevert();
        require(t.set(1) == 7, "no revert");
        vm.assumeNoRevert();
        require(same(failure(address(t), abi.encodeCall(Thrower.fail, ("x"))), assumeMagic), "any revert");
        vm.assumeNoRevert();
        refused(abi.encodeWithSignature("assumeNoRevert()"),
            "vm.assumeNoRevert: you must make another external call prior to calling assumeNoRevert again");
        require(same(failure(address(t), abi.encodeCall(Thrower.empty, ())), assumeMagic), "empty revert");
        bytes memory x = abi.encodeWithSignature("Error(string)", "x");
        vm.assumeNoRevert(Vm.PotentialRevert(address(0), false, x));
        require(same(failure(address(t), abi.encodeCall(Thrower.fail, ("x"))), assumeMagic), "filtered");
        vm.assumeNoRevert(Vm.PotentialRevert(address(0), false, x));
        bytes memory y = abi.encodeWithSignature("Error(string)", "y");
        require(same(failure(address(t), abi.encodeCall(Thrower.fail, ("y"))), y), "not filtered");
        vm.assumeNoRevert(Vm.PotentialRevert(address(0), false, bytes("x")));
        require(same(failure(address(t), abi.encodeCall(Thrower.fail, ("x"))), assumeMagic), "unwrapped");
        vm.assumeNoRevert(Vm.PotentialRevert(address(0), true, abi.encodeWithSelector(Custom.selector)));
        require(same(failure(address(t), abi.encodeCall(Thrower.custom, (3))), assumeMagic), "partial");
        bytes memory inner = abi.encodeWithSignature("Error(string)", "inner");
        vm.assumeNoRevert(Vm.PotentialRevert(address(t), false, inner));
        require(same(failure(address(t), abi.encodeCall(Thrower.nested, (u))), inner), "other reverter");
        Vm.PotentialRevert[] memory reverts = new Vm.PotentialRevert[](2);
        reverts[0] = Vm.PotentialRevert(address(t), false, inner);
        reverts[1] = Vm.PotentialRevert(address(u), false, inner);
        vm.assumeNoRevert(reverts);
        require(same(failure(address(t), abi.encodeCall(Thrower.nested, (u))), assumeMagic), "either");
        // A call that fails for want of value counts as a revert.
        vm.assumeNoRevert();
        (bool ok, bytes memory out) = address(t).call{value: address(this).balance + 1}("");
        require(!ok && same(out, assumeMagic), "unpaid value");
        // Halts other than reverts aren't assumed away.
        vm.assumeNoRevert();
        require(failure(address(t), abi.encodeCall(Thrower.invalid, ())).length == 0, "a halt");
        // A create doesn't use it up; the next call does.
        vm.assumeNoRevert();
        try new Failing() {
            revert("deployed");
        } catch (bytes memory why) {
            require(same(why, abi.encodeWithSignature("Error(string)", "no")), "create judged");
        }
        require(same(failure(address(t), abi.encodeCall(Thrower.empty, ())), assumeMagic), "after a create");
    }

    function lowerHex(address a) internal pure returns (string memory) {
        bytes memory out = new bytes(42);
        out[0] = "0";
        out[1] = "x";
        uint160 v = uint160(a);
        for (uint256 i = 41; i > 1; i--) {
            out[i] = bytes("0123456789abcdef")[v & 15];
            v >>= 4;
        }
        return string(out);
    }

    function hexWord(uint256 v) internal pure returns (string memory) {
        bytes memory out = new bytes(66);
        out[0] = "0";
        out[1] = "x";
        for (uint256 i = 65; i > 1; i--) {
            out[i] = bytes("0123456789abcdef")[v & 15];
            v >>= 4;
        }
        return string(out);
    }

    /// Whether a call to `target` with `data` fails, its data left uncopied.
    function fails(address target, bytes memory data) internal returns (bool) {
        bool ok;
        assembly {
            ok := call(gas(), target, 0, add(data, 32), mload(data), 0, 0)
        }
        return !ok;
    }

    function expected_calls() internal {
        Callee c = new Callee();
        Callee other = new Callee();
        // A call whose input starts with the data meets it.
        vm.expectCall(address(c), abi.encodeCall(Callee.f, (1)));
        c.f(1);
        vm.expectCall(address(c), abi.encodeWithSelector(Callee.f.selector));
        c.f(2);
        vm.expectCall(address(c), "");
        c.g();
        // With a value, only a call with that value.
        vm.expectCall(address(c), 5, abi.encodeCall(Callee.pay, ()), 1);
        c.pay{value: 4}();
        c.pay{value: 5}();
        // Each expectation without a count wants one call more.
        vm.expectCall(address(other), abi.encodeCall(Callee.f, (7)));
        vm.expectCall(address(other), abi.encodeCall(Callee.f, (7)));
        other.f(7);
        other.f(7);
        // A count is exact, and can't be set again or overwritten.
        vm.expectCall(address(other), abi.encodeCall(Callee.g, ()), 2);
        refused(abi.encodeWithSignature("expectCall(address,bytes,uint64)", address(other),
            abi.encodeCall(Callee.g, ()), uint64(2)), "vm.expectCall: counted expected calls can only bet set once");
        refused(abi.encodeWithSignature("expectCall(address,bytes)", address(other), abi.encodeCall(Callee.g, ())),
            "vm.expectCall: cannot overwrite a counted expectCall with a non-counted expectCall");
        other.g();
        c.g();
        other.g();
        vm.expectCall(address(other), 3, abi.encodeCall(Callee.pay, ()));
        other.pay{value: 3}();
        // Calls that fail are counted, and mocked ones.
        vm.expectCall(address(c), abi.encodeCall(Callee.fail, ()));
        require(fails(address(c), abi.encodeCall(Callee.fail, ())), "failed");
        vm.mockCall(address(c), abi.encodeCall(Callee.f, (9)), abi.encode(uint256(10)));
        vm.expectCall(address(c), abi.encodeCall(Callee.f, (9)));
        require(c.f(9) == 10, "mocked");
        vm.clearMockedCalls();
        // Only a DELEGATECALL meets `expectDelegateCall`, counted at the code's account.
        vm.expectDelegateCall(address(other), abi.encodeCall(Callee.f, (8)));
        other.f(8);
        c.delegate(address(other), abi.encodeCall(Callee.f, (8)));
        // A call `mockFunction` runs other code for is counted at the code's account.
        Callee redirected = new Callee();
        vm.mockFunction(address(redirected), address(c), abi.encodeCall(Callee.f, (11)));
        vm.expectCall(address(c), abi.encodeCall(Callee.f, (11)));
        redirected.f(11);
        // Creates: by deployer, kind and the code deployed.
        vm.expectCreate(type(Made).runtimeCode, address(this));
        new Made();
        vm.expectCreate2(type(Made).runtimeCode, address(this));
        new Made{salt: bytes32(uint256(1))}();
        vm.expectCreate(type(Made).runtimeCode, address(c));
        c.make();
        vm.expectCreate(type(Made).runtimeCode, address(0xA11CE));
        vm.prank(address(0xA11CE));
        new Made();
        // A create that fails meets none: one that would leaves the test failing at its end,
        // which `setup_equality.rs` checks outside this fixture.
        vm.expectCreate(type(Made).runtimeCode, address(this));
        try new Unmade() {} catch {}
        new Made();
    }

    function expected_emits() internal {
        Emitter e = new Emitter();
        Emitter other = new Emitter();
        Relay relay = new Relay();
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
        e.ping(1, 2);
        // The call that met it cleared it: the next call that ends here isn't checked against
        // what a deeper frame expects.
        relay.expectOnly();
        emit Emitter.Ping(7, 7);
        emit Emitter.Ping(7, 7);
        // Only the checked parts must match.
        vm.expectEmit(true, false, false, false);
        emit Emitter.Ping(1, 999);
        e.ping(1, 2);
        vm.expectEmit(false, true, false, true);
        emit Emitter.Ping(8, 2);
        e.ping(1, 2);
        vm.expectEmit(address(e));
        emit Emitter.Ping(1, 2);
        e.ping(1, 2);
        vm.expectEmit(true, true, true, true, address(e));
        emit Emitter.Ping(1, 2);
        e.ping(1, 2);
        // In order, with other logs in between.
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
        vm.expectEmit();
        emit Emitter.Pong(3);
        e.pingPong(1, 2, 3);
        vm.expectEmit();
        emit Emitter.Ping(4, 4);
        vm.expectEmit();
        emit Emitter.Ping(4, 4);
        e.pingTwice(4, 4);
        // A log from the frame that expects it, after the one that says what.
        vm.expectEmit();
        emit Emitter.Pong(9);
        emit Emitter.Pong(9);
        e.quiet();
        // A call that ends with one unmet fails, and the expectation stays.
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
        require(same(failure(address(e), abi.encodeCall(Emitter.quiet, ())), bytes(abi.encode("log != expected log"))),
            "no log");
        e.ping(1, 2);
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
        require(fails(address(e), abi.encodeCall(Emitter.ping, (1, 3))), "other data");
        e.ping(1, 2);
        vm.expectEmit(address(other));
        emit Emitter.Ping(1, 2);
        bytes memory wrong = failure(address(e), abi.encodeCall(Emitter.ping, (1, 2)));
        require(same(wrong, bytes(abi.encode(string.concat("log emitter mismatch: expected=",
            lowerHex(address(other)), ", got=", lowerHex(address(e)))))), string(wrong));
        other.ping(1, 2);
        // How the log differs, for a log forge can't name.
        vm.expectEmit();
        assembly {
            mstore(0, 2)
            log2(0, 32, 0xabcd, 1)
        }
        bytes memory data = failure(address(e), abi.encodeCall(Emitter.raw, (1, 3)));
        require(same(data, bytes(abi.encode(string.concat("log mismatch at param 1: expected=",
            hexWord(2), ", got=", hexWord(3))))), string(data));
        data = failure(address(e), abi.encodeCall(Emitter.raw, (5, 2)));
        require(same(data, bytes(abi.encode(string.concat("log mismatch at param 0: expected=",
            hexWord(1), ", got=", hexWord(5))))), string(data));
        data = failure(address(e), abi.encodeCall(Emitter.rawUnindexed, (2)));
        require(same(data, bytes(abi.encode("log indexed topic count mismatch: expected 1, got 0"))), string(data));
        e.raw(1, 2);
        vm.expectEmit(address(e));
        assembly {
            mstore(0, 2)
            log2(0, 32, 0xabcd, 1)
        }
        data = failure(address(e), abi.encodeCall(Emitter.raw, (1, 3)));
        require(same(data, bytes(abi.encode(string.concat("log mismatch at param 1: expected=",
            hexWord(2), ", got=", hexWord(3))))), string(data));
        // Another event, or data of another length: forge says no more.
        data = failure(address(e), abi.encodeCall(Emitter.rawOther, (5, 3)));
        require(same(data, bytes(abi.encode("log != expected log"))), string(data));
        data = failure(address(e), abi.encodeCall(Emitter.rawLong, (1, 3, 0)));
        require(same(data, bytes(abi.encode("log != expected log"))), string(data));
        e.raw(1, 2);
        // Only the parts checked are described.
        vm.expectEmit(false, true, true, true);
        assembly {
            mstore(0, 2)
            log2(0, 32, 0xabcd, 1)
        }
        data = failure(address(e), abi.encodeCall(Emitter.raw, (5, 3)));
        require(same(data, bytes(abi.encode(string.concat("log mismatch at param 1: expected=",
            hexWord(2), ", got=", hexWord(3))))), string(data));
        e.raw(5, 2);
        vm.expectEmit(true, true, false, false);
        assembly {
            mstore(0, 2)
            log2(0, 32, 0xabcd, 1)
        }
        data = failure(address(e), abi.encodeCall(Emitter.raw, (5, 3)));
        require(same(data, bytes(abi.encode(string.concat("log mismatch at param 0: expected=",
            hexWord(1), ", got=", hexWord(5))))), string(data));
        e.raw(1, 3);
        // The first expectation unmet is the one checked.
        vm.expectEmit();
        assembly {
            mstore(0, 2)
            log2(0, 32, 0xabcd, 1)
        }
        vm.expectEmit();
        assembly {
            mstore(0, 4)
            log2(0, 32, 0xabcd, 3)
        }
        data = failure(address(e), abi.encodeCall(Emitter.raw, (3, 4)));
        require(same(data, bytes(abi.encode(string.concat("log mismatch at param 0: expected=",
            hexWord(1), ", got=", hexWord(3), ", param 1: expected=", hexWord(2), ", got=", hexWord(4))))),
            string(data));
        e.rawPair(1, 2, 3, 4);
        vm.expectEmit(true, true, false, false);
        assembly {
            mstore(0, 2)
            log2(0, 32, 0xabcd, 1)
        }
        e.raw(1, 3);
        e.raw(1, 2);
        // Static calls and calls that revert aren't checked.
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
        e.quietView();
        require(failure(address(e), abi.encodeCall(Emitter.pingAndRevert, (1, 3))).length == 0, "reverted");
        e.ping(1, 2);
        // Only a call that ends in the frame that expects it is checked.
        vm.expectEmit();
        emit Emitter.Ping(1, 2);
        relay.quietThenPing(e);
        relay.expectAndPing(e);
        // A log with no topics can't say what is expected: the frame that emits it reverts,
        // and the expectation is gone.
        vm.expectEmit();
        bytes memory anon = failure(address(e), abi.encodeCall(Emitter.anon, ()));
        require(same(anon, cheatcodeError("use vm.expectEmitAnonymous to match anonymous events")), string(anon));
        e.quiet();
        // Met ones go to the back, and new ones before them.
        vm.expectEmit();
        emit Emitter.Ping(1, 1);
        vm.expectEmit();
        emit Emitter.Ping(2, 2);
        emit Emitter.Ping(1, 1);
        vm.expectEmit();
        emit Emitter.Ping(3, 3);
        emit Emitter.Ping(2, 2);
        emit Emitter.Ping(3, 3);
    }

    function mocks() internal {
        require(Mocked(address(0xC0FFEE)).f(0) == 5, "set up's mock");
        Mocked m = new Mocked(7);
        address empty = address(0xBEEF01);
        vm.mockCall(empty, abi.encodeCall(Mocked.f, (1)), abi.encode(uint256(11)));
        require(empty.code.length == 1 && Mocked(empty).f(1) == 11, "a stop etched, then answered");
        address bare = address(0xBEEF02);
        vm.mockCall(bare, abi.encodeCall(Mocked.f, (1)), abi.encode(uint256(12)), false);
        (bool ok, bytes memory out) = bare.call(abi.encodeCall(Mocked.f, (1)));
        require(bare.code.length == 0 && ok && abi.decode(out, (uint256)) == 12, "no code injected");
        vm.mockCall(address(m), Mocked.f.selector, abi.encode(uint256(20)));
        vm.mockCall(address(m), abi.encodeCall(Mocked.f, (2)), abi.encode(uint256(22)));
        require(m.f(2) == 22 && m.f(type(uint256).max) == 20, "the longest data answers");
        vm.deal(address(this), 10);
        vm.mockCall(address(m), abi.encodeCall(Mocked.g, ()), abi.encode(uint256(30)));
        vm.mockCall(address(m), uint256(1), abi.encodeCall(Mocked.g, ()), abi.encode(uint256(31)));
        require(m.g{value: 1}() == 31 && m.g() == 30, "one naming the value first");
        require(address(m).balance == 1, "a mocked call moves its value");
        bytes[] memory answers = new bytes[](2);
        answers[0] = abi.encode(uint256(41));
        answers[1] = abi.encode(uint256(42));
        vm.mockCalls(address(m), abi.encodeCall(Mocked.f, (4)), answers);
        require(m.f(4) == 41 && m.f(4) == 42 && m.f(4) == 42, "answers in turn, the last kept");
        vm.mockCallRevert(address(m), abi.encodeCall(Mocked.f, (5)), abi.encodeWithSignature("Error(string)", "no"));
        try m.f(5) {
            revert("mocked revert returned");
        } catch Error(string memory reason) {
            require(keccak256(bytes(reason)) == keccak256("no"), "reason");
        }
        vm.mockCallRevert(address(m), uint256(2), abi.encodeCall(Mocked.g, ()), "");
        try m.g{value: 2}() {} catch {}
        require(address(m).balance == 1, "a reverting mock keeps the value");
        vm.mockCall(address(m), uint256(100), abi.encodeCall(Mocked.g, ()), abi.encode(uint256(32)));
        (ok,) = address(m).call{value: 100}(abi.encodeCall(Mocked.g, ()));
        require(!ok && address(this).balance == 9, "an unpaid value fails");
        address alice = address(0xA11CE);
        vm.deal(alice, 5);
        vm.mockCall(address(m), uint256(3), abi.encodeCall(Mocked.g, ()), abi.encode(uint256(33)));
        vm.prank(alice);
        require(m.g{value: 3}() == 33 && alice.balance == 2, "the prank's sender pays");
        (uint256 mode,,) = vm.readCallers();
        require(mode == 0, "the mocked call spent the prank");
        vm.mockCall(address(m), abi.encodeCall(Mocked.f, (2)), abi.encode(uint256(23)));
        require(m.f(2) == 23, "replaced");
        vm.mockCall(address(m), uint256(0), abi.encodeCall(Mocked.f, (10)), abi.encode(uint256(60)));
        (ok, out) = address(m).delegatecall(abi.encodeCall(Mocked.f, (10)));
        require(ok && abi.decode(out, (uint256)) == 20, "a delegatecall has no value");
        vm.mockCalls(address(m), abi.encodeCall(Mocked.f, (6)), new bytes[](0));
        require(m.f(6) == 7, "no answers runs the call");
        vm.clearMockedCalls();
        require(m.f(2) == 7, "cleared");
        Mocked other = new Mocked(99);
        Mocked third = new Mocked(98);
        vm.mockFunction(address(m), address(other), abi.encodePacked(Mocked.f.selector));
        vm.mockFunction(address(m), address(third), abi.encodeCall(Mocked.f, (8)));
        require(m.f(1) == 99 && m.f(8) == 98 && m.g() == 8, "redirected");
        vm.mockCall(address(other), abi.encodeCall(Mocked.f, (9)), abi.encode(uint256(50)));
        require(m.f(9) == 50, "mocks see the redirected code");
        // Cold since set up: forge 1.9.0 loads the account whose code runs, which warms it.
        // 1.10.1 leaves it cold; ouroboros keeps 1.9.0's warmth.
        vm.mockFunction(address(m), address(coldMocked), abi.encodeCall(Mocked.g, ()));
        require(m.g() == 98, "redirected to code set up");
        uint256 before = gasleft();
        coldMocked.f(0);
        uint256 spent = before - gasleft();
        require(vm.isIsolateMode() || spent < 2600, "the redirect warmed it");
    }

    function set_up_records() internal {
        (bytes32[] memory reads,) = vm.accesses(address(spare));
        require(reads.length == 1, "set up's read kept");
    }

    function recorded_logs() internal {
        Logger l = new Logger();
        l.emitIt(1);
        require(vm.getRecordedLogs().length == 0, "nothing before");
        l.emitIt(2);
        try l.emitAndRevert(3) {} catch {}
        l.emitIt(4);
        Vm.Log[] memory logs = vm.getRecordedLogs();
        require(logs.length == 2, "a reverted call's logs go");
        require(logs[0].topics.length == 2 && logs[0].topics[0] == Logger.E.selector, "topic 0");
        require(logs[0].topics[1] == bytes32(uint256(2)) && logs[1].topics[1] == bytes32(uint256(4)), "n");
        require(keccak256(logs[0].data) == keccak256(abi.encode(bytes("x"))), "data");
        require(logs[1].emitter == address(l), "emitter");
        require(vm.getRecordedLogs().length == 0, "taken");
        l.emitIt(5);
        try l.getAndRevert(6) {} catch {}
        require(vm.getRecordedLogs().length == 0, "taken inside a reverted call");
        l.emitIt(7);
        try l.cheatAndRevert(abi.encodeCall(vm.recordLogs, ())) {} catch {}
        require(vm.getRecordedLogs().length == 0, "replaced inside a reverted call");
        l.emitIt(7);
        try l.cheatAndRevert(abi.encodeCall(vm.getRecordedLogsJson, ())) {} catch {}
        require(vm.getRecordedLogs().length == 0, "json taken inside a reverted call");
        vm.recordLogs();
        l.emitIt(8);
        vm.recordLogs();
        l.emitIt(9);
        string memory json = string.concat(
            '[{"topics":["0xcadfe0c47204e6e929a44277e0b88a635a1753afb9e11e1882176e0aa9cab094",',
            '"0x0000000000000000000000000000000000000000000000000000000000000009"],"data":"0x',
            "0000000000000000000000000000000000000000000000000000000000000020",
            "0000000000000000000000000000000000000000000000000000000000000001",
            '7800000000000000000000000000000000000000000000000000000000000000","emitter":"',
            vm.toString(address(l)),
            '"}]'
        );
        require(keccak256(bytes(vm.getRecordedLogsJson())) == keccak256(bytes(json)), "json");
        require(vm.getRecordedLogs().length == 0, "json takes them");
    }

    function asserts() internal pure {
        vm.assertApproxEqAbs(uint256(100), uint256(103), 3);
        vm.assertApproxEqAbs(int256(-1), int256(2), 3);
        vm.assertEq(bytes("ab"), bytes("ab"));
        vm.assertNotEq(bytes("ab"), bytes("ac"));
        vm.assertEq(string("text"), string("text"));
        uint256[] memory a = new uint256[](2);
        a[0] = 1;
        a[1] = 2;
        vm.assertEq(a, a);
        uint256[] memory b = new uint256[](2);
        b[0] = 1;
        b[1] = 3;
        vm.assertNotEq(a, b);
    }

    function deploy_codes() internal {
        string memory plain = "CheatParity.t.sol:Plain";
        string memory deployed = "CheatParity.t.sol:Deployed";
        require(keccak256(vm.getCode(plain)) == keccak256(type(Plain).creationCode), "getCode");
        (, bytes memory raw) = address(vm).staticcall(abi.encodeWithSignature("getCode(string)", plain));
        require(raw.length == 64 + (type(Plain).creationCode.length + 31) / 32 * 32, "getCode padded");
        uint256 nonce = vm.getNonce(address(this));
        address a = vm.deployCode(plain);
        require(a == vm.computeCreateAddress(address(this), nonce), "address");
        require(vm.getNonce(address(this)) == nonce + 1, "nonce");
        require(Plain(a).x() == 7, "ran");
        address b = vm.deployCode(deployed, abi.encode(uint256(5)));
        require(Deployed(b).x() == 5 && Deployed(b).by() == address(this), "args");
        vm.deal(address(this), 10);
        address c = vm.deployCode(deployed, abi.encode(uint256(6)), 3);
        require(c.balance == 3 && Deployed(c).x() == 6, "value");
        bytes32 salt = bytes32(uint256(0x5a17));
        bytes memory init = abi.encodePacked(type(Deployed).creationCode, abi.encode(uint256(8)));
        address d = vm.deployCode(deployed, abi.encode(uint256(8)), 2, salt);
        require(d == vm.computeCreate2Address(salt, keccak256(init), address(this)), "create2");
        require(d.balance == 2, "create2 value");
        address e = vm.deployCode(plain, bytes32(uint256(1)));
        require(
            e == vm.computeCreate2Address(bytes32(uint256(1)), keccak256(type(Plain).creationCode), address(this)),
            "salt"
        );
        uint64 beef = vm.getNonce(address(0xbeef));
        vm.prank(address(0xbeef));
        address f = vm.deployCode(deployed, abi.encode(uint256(9)));
        require(Deployed(f).by() == address(0xbeef), "pranked");
        require(f == vm.computeCreateAddress(address(0xbeef), beef), "pranked address");
        address g = vm.deployCode(deployed, abi.encode(uint256(9)));
        require(Deployed(g).by() == address(this), "prank spent");
        vm.expectCreate(type(Plain).runtimeCode, address(this));
        vm.deployCode(plain);
        failed_deploy_codes(plain, deployed);
    }

    function failed_deploy_codes(string memory plain, string memory deployed) internal {
        (bool ok, bytes memory err) =
            address(vm).call(abi.encodeWithSignature("deployCode(string)", "CheatParity.t.sol:Unmade"));
        require(!ok && keccak256(err) == keccak256(abi.encodeWithSignature("Error(string)", "unmade")), "unmade");
        (ok, err) = address(vm).staticcall(abi.encodeWithSignature("deployCode(string)", plain));
        require(!ok && err.length == 0, "static");
        (ok, err) = address(vm).call(
            abi.encodeWithSignature("deployCode(string,bytes,uint256)", deployed, abi.encode(uint256(1)), 1000)
        );
        require(!ok && err.length == 0, "underfunded");
        vm.prank(address(0xbeef));
        (ok,) = address(vm).call(
            abi.encodeWithSignature("deployCode(string,bytes,uint256)", deployed, abi.encode(uint256(1)), 1)
        );
        require(!ok, "pranked underfunded");
        require(Deployed(vm.deployCode(deployed, abi.encode(uint256(1)))).by() == address(this), "refused spends");
        // forge's tests set no code size limit, so no initcode limit either.
        vm.deployCode(plain, new bytes(50000));
    }

    function failed_asserts() internal {
        refused(abi.encodeWithSignature("assertTrue(bool)", false), "assertion failed");
        refused(abi.encodeWithSignature("assertFalse(bool,string)", true, "mine"), "mine");
        refused(abi.encodeWithSignature("assertEq(uint256,uint256)", 1, 2), "assertion failed: 1 != 2");
        refused(abi.encodeWithSignature("assertNotEq(uint256,uint256,string)", 3, 3, "same"), "same: 3 == 3");
        refused(abi.encodeWithSignature("assertEq(int256,int256)", int256(-5), int256(5)), "assertion failed: -5 != 5");
        refused(abi.encodeWithSignature("assertEq(bool,bool)", true, false), "assertion failed: true != false");
        refused(
            abi.encodeWithSignature("assertEq(address,address)", address(0xabcde), address(0xbeef)),
            "assertion failed: 0x00000000000000000000000000000000000aBCdE != 0x000000000000000000000000000000000000bEEF"
        );
        refused(
            abi.encodeWithSignature("assertEq(bytes32,bytes32)", bytes32(uint256(0xab)), bytes32(0)),
            "assertion failed: 0x00000000000000000000000000000000000000000000000000000000000000ab != 0x0000000000000000000000000000000000000000000000000000000000000000"
        );
        refused(abi.encodeWithSignature("assertLt(uint256,uint256)", 2, 1), "assertion failed: 2 >= 1");
        refused(abi.encodeWithSignature("assertGt(int256,int256)", int256(-2), int256(1)), "assertion failed: -2 <= 1");
        refused(abi.encodeWithSignature("assertLe(uint256,uint256,string)", 2, 1, "le"), "le: 2 > 1");
        refused(abi.encodeWithSignature("assertGe(uint256,uint256)", 1, 2), "assertion failed: 1 < 2");
        refused(abi.encodeWithSignature("assertEq(bytes,bytes)", bytes("ab"), bytes("c")), "assertion failed: 0x6162 != 0x63");
        refused(abi.encodeWithSignature("assertEq(string,string)", "ab", "c"), "assertion failed: ab != c");
        uint256[] memory a = new uint256[](2);
        a[0] = 1;
        a[1] = 2;
        uint256[] memory b = new uint256[](1);
        b[0] = 1;
        refused(abi.encodeWithSignature("assertEq(uint256[],uint256[])", a, b), "assertion failed: [1, 2] != [1]");
        refused(abi.encodeWithSignature("assertNotEq(uint256[],uint256[],string)", a, a, "arr"), "arr: [1, 2] == [1, 2]");
        refused(
            abi.encodeWithSignature("assertApproxEqAbs(uint256,uint256,uint256)", 100, 104, 3),
            "assertion failed: 100 !~= 104 (max delta: 3, real delta: 4)"
        );
        refused(
            abi.encodeWithSignature("assertApproxEqAbs(int256,int256,uint256,string)", int256(-2), int256(3), 4, "near"),
            "near: -2 !~= 3 (max delta: 4, real delta: 5)"
        );
        refused(
            abi.encodeWithSignature("assertApproxEqAbsDecimal(uint256,uint256,uint256,uint256)", 1e18, 25e17, 1e17, 18),
            "assertion failed: 1.000000000000000000 !~= 2.500000000000000000 (max delta: 0.100000000000000000, real delta: 1.500000000000000000)"
        );
        refused(
            abi.encodeWithSignature("assertApproxEqAbsDecimal(int256,int256,uint256,uint256)", int256(-150), int256(50), 100, 2),
            "assertion failed: -1.50 !~= 0.50 (max delta: 1.00, real delta: 2.00)"
        );
        refused(
            abi.encodeWithSignature(
                "assertApproxEqAbs(int256,int256,uint256)", type(int256).min, type(int256).max, uint256(1) << 255
            ),
            "assertion failed: -57896044618658097711785492504343953926634992332820282019728792003956564819968 !~= 57896044618658097711785492504343953926634992332820282019728792003956564819967 (max delta: 57896044618658097711785492504343953926634992332820282019728792003956564819968, real delta: 115792089237316195423570985008687907853269984665640564039457584007913129639935)"
        );
    }

    /// A cross-chain delegation signs chain ID 0, and must be attached as one.
    function cross_chain_delegation(DelegateImpl one) internal {
        uint256 bobPk = 0x5de4111afa1a4b94908f83103eb1f1706367c2e68ca870fc3fb9a804cdab365a;
        address bob = vm.addr(bobPk);
        Vm.SignedDelegation memory anywhere = vm.signDelegation(address(one), bobPk, true);
        vm.attachDelegation(anywhere, true);
        require(DelegateImpl(bob).id() == 1, "cross-chain");
        Vm.SignedDelegation memory here = vm.signDelegation(address(one), bobPk, uint64(0));
        require(here.r != anywhere.r, "chain ID 0 signed");
    }

    function delegations() internal {
        uint256 pk = 0x59c6995e998f97a5a0044966f0945389dc9e86dae88c7a8412f4603b6b78690d;
        address alice = vm.addr(pk);
        DelegateImpl one = new DelegateImpl(1);
        DelegateImpl two = new DelegateImpl(2);

        // Signed with the account's nonce, 0; nothing is written until attached.
        Vm.SignedDelegation memory signed = vm.signDelegation(address(one), pk);
        require(signed.nonce == 0 && signed.v <= 1, "signed");
        require(signed.implementation == address(one), "implementation");
        require(alice.code.length == 0, "not attached yet");
        vm.attachDelegation(signed);
        require(keccak256(alice.code) == keccak256(abi.encodePacked(hex"ef0100", address(one))), "code");
        // The delegate's code runs in alice's account.
        DelegateImpl(alice).store(7);
        require(DelegateImpl(alice).stored() == 7 && one.stored() == 0, "storage");
        require(DelegateImpl(alice).self() == alice && DelegateImpl(alice).id() == 1, "runs as alice");

        // The next nonce is the last delegation's plus one, not the account's.
        Vm.SignedDelegation memory again = vm.signAndAttachDelegation(address(two), pk);
        require(again.nonce == 1 && vm.getNonce(alice) == 0, "nonce");
        require(DelegateImpl(alice).id() == 2 && DelegateImpl(alice).stored() == 7, "redelegated");
        refused(abi.encodeWithSignature("attachDelegation((uint8,bytes32,bytes32,uint64,address))", signed),
            "vm.attachDelegation: invalid nonce for 0x70997970c51812dc3a010c7d01b50e0d17dc79c8: expected 2, got 0");
        Vm.SignedDelegation memory ahead = vm.signDelegation(address(one), pk, uint64(11));
        require(ahead.nonce == 11, "given nonce");
        refused(abi.encodeWithSignature("signAndAttachDelegation(address,uint256,uint64)", address(one), pk, uint64(11)),
            "vm.signAndAttachDelegation: invalid nonce for 0x70997970c51812dc3a010c7d01b50e0d17dc79c8: expected 2, got 11");

        cross_chain_delegation(one);

        // Refusals, in forge's order and words.
        Vm.SignedDelegation memory odd = vm.signDelegation(address(one), pk, uint64(2));
        odd.v = 2;
        refused(abi.encodeWithSignature("attachDelegation((uint8,bytes32,bytes32,uint64,address))", odd),
            "vm.attachDelegation: invalid parity: 2");
        Vm.SignedDelegation memory high = vm.signDelegation(address(one), pk, uint64(2));
        uint256 n = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141;
        high.s = bytes32(n - uint256(high.s));
        high.v = 1 - high.v;
        refused(abi.encodeWithSignature("attachDelegation((uint8,bytes32,bytes32,uint64,address))", high),
            string.concat("vm.attachDelegation: invalid signature `s` value: ", toDecimal(uint256(high.s))));
        refused(abi.encodeWithSignature("signDelegation(address,uint256)", address(one), uint256(0)),
            "vm.signDelegation: signature error");

        // A delegation to the zero address clears the code.
        vm.signAndAttachDelegation(address(0), pk);
        require(alice.code.length == 0, "cleared");
    }

    // forge runs the `test_` functions and ouroboros the `check_` ones, on the same bodies.
    function test_roll_and_blockhash() public {
        roll_and_blockhash();
    }

    function check_roll_and_blockhash() public {
        roll_and_blockhash();
    }

    function test_block_cheats() public {
        block_cheats();
    }

    function check_block_cheats() public {
        block_cheats();
    }

    function test_nonces() public {
        nonces();
    }

    function check_nonces() public {
        nonces();
    }

    function test_create_addresses() public {
        create_addresses();
    }

    function check_create_addresses() public {
        create_addresses();
    }

    function test_sign() public {
        sign();
    }

    function check_sign() public {
        sign();
    }

    function test_copy_keeps_other_slots() public {
        copy_keeps_other_slots();
    }

    function check_copy_keeps_other_slots() public {
        copy_keeps_other_slots();
    }

    function test_clone_and_copy() public {
        clone_and_copy();
    }

    function check_clone_and_copy() public {
        clone_and_copy();
    }

    function test_load_and_deal_warm() public {
        load_and_deal_warm();
    }

    function check_load_and_deal_warm() public {
        load_and_deal_warm();
    }

    function test_asserts() public pure {
        asserts();
    }

    function check_asserts() public pure {
        asserts();
    }

    function test_prank_sender_and_origin() public {
        prank_sender_and_origin();
    }

    function check_prank_sender_and_origin() public {
        prank_sender_and_origin();
    }

    function test_prank_spending() public {
        prank_spending();
    }

    function check_prank_spending() public {
        prank_spending();
    }

    function test_prank_refusals() public {
        prank_refusals();
    }

    function check_prank_refusals() public {
        prank_refusals();
    }

    function test_prank_delegate() public {
        prank_delegate();
    }

    function check_prank_delegate() public {
        prank_delegate();
    }

    function test_prank_in_flight() public {
        prank_in_flight();
    }

    function check_prank_in_flight() public {
        prank_in_flight();
    }

    function test_cheat_account_hashes() public view {
        cheat_account_hashes();
    }

    function check_cheat_account_hashes() public view {
        cheat_account_hashes();
    }

    function test_read_callers() public {
        read_callers();
    }

    function check_read_callers() public {
        read_callers();
    }

    function test_snapshots() public {
        snapshots();
    }

    function check_snapshots() public {
        snapshots();
    }

    function test_records() public {
        records();
    }

    function check_records() public {
        records();
    }

    function test_expected_reverts() public {
        expected_reverts();
    }

    function check_expected_reverts() public {
        expected_reverts();
    }

    /// Halts meet an expected revert. Only a static call that halted at `INVALID` (or
    /// `RETURNDATACOPY`) and met it gives back the gas it had left; the engine doesn't count
    /// gas.
    function test_expected_revert_halts() public {
        Thrower t = new Thrower();
        vm.expectRevert();
        t.invalid{gas: 1_000_000}();
        vm.expectRevert(bytes("a"));
        (bool ok,) = address(t).call{gas: 1_000_000}(abi.encodeCall(Thrower.invalid, ()));
        require(!ok, "a halt for data");
        // A call that isn't static spends all it was given, though it meets the expectation.
        vm.expectRevert();
        (ok,) = address(t).call{gas: 1_000_000}(abi.encodeCall(Thrower.invalid, ()));
        require(ok, "a met halt");
        vm.expectRevert();
        t.burn{gas: 30000}();
    }

    /// The engine takes `assume(false)` as a path that ends, where forge's call reverts.
    function test_assume_false_reverts_with_the_marker() public {
        require(same(failure(address(vm), abi.encodeWithSignature("assume(bool)", false)),
            bytes("FOUNDRY::ASSUME")), "assume(false)");
    }

    function test_assumed_no_reverts() public {
        assumed_no_reverts();
    }

    function check_assumed_no_reverts() public {
        assumed_no_reverts();
    }

    function test_failed_asserts() public {
        failed_asserts();
    }

    function test_deploy_codes() public {
        deploy_codes();
    }

    function check_deploy_codes() public {
        deploy_codes();
    }

    /// A create refused before its initcode runs ends the expectation, as a `new` does: no
    /// frame ran below the test's, so the cheat call reverts with that, and the next revert
    /// is not expected.
    function test_refused_deploy_code_ends_expected() public {
        Thrower t = new Thrower();
        vm.expectRevert(bytes("x"));
        (bool ok, bytes memory err) = address(vm).call(
            abi.encodeWithSignature(
                "deployCode(string,bytes,uint256)", "CheatParity.t.sol:Deployed", abi.encode(uint256(1)), type(uint256).max
            )
        );
        require(!ok && same(err, cheatcodeError("call didn't revert at a lower depth than cheatcode call depth")),
            "refused");
        require(same(failure(address(t), abi.encodeCall(Thrower.fail, ("x"))),
            abi.encodeWithSignature("Error(string)", "x")), "not expected");
    }

    /// The engine models no gas, so this has no engine twin.
    function test_deploy_code_out_of_gas() public {
        (bool ok, bytes memory err) =
            address(vm).call{gas: 20000}(abi.encodeWithSignature("deployCode(string)", "CheatParity.t.sol:Plain"));
        require(!ok, "out of gas");
        require(
            keccak256(err) == keccak256(abi.encodeWithSignature("CheatcodeError(string)", "vm.deployCode: out of gas")),
            string(err)
        );
    }

    /// The create's revert meets the expectation as a `new`'s does: `deployCode` returns
    /// address 1.
    function test_deploy_code_revert_meets_expected() public {
        vm.expectRevert(bytes("unmade"));
        require(vm.deployCode("CheatParity.t.sol:Unmade") == address(1), "dummy address");
    }

    function test_expected_calls() public {
        expected_calls();
    }

    function check_expected_calls() public {
        expected_calls();
    }

    function test_expected_emits() public {
        expected_emits();
    }

    function check_expected_emits() public {
        expected_emits();
    }

    function test_mocks() public {
        mocks();
    }

    function check_mocks() public {
        mocks();
    }

    function test_set_up_records() public {
        set_up_records();
    }

    function check_set_up_records() public {
        set_up_records();
    }

    function test_recorded_logs() public {
        recorded_logs();
    }

    function check_recorded_logs() public {
        recorded_logs();
    }

    function test_snapshot_from_set_up() public {
        snapshot_from_set_up();
    }

    function check_snapshot_from_set_up() public {
        snapshot_from_set_up();
    }

    function test_delegations() public {
        delegations();
    }

    function check_delegations() public {
        delegations();
    }
}
