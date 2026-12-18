// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// The cheats these tests use, declared here rather than imported.
interface Vm {
    function assume(bool condition) external pure;
    function prank(address sender) external;
    function prank(address sender, address origin) external;
    function deal(address account, uint256 balance) external;
    function label(address account, string calldata newLabel) external;
    function warp(uint256 timestamp) external;
    function assertEq(uint256 left, uint256 right) external pure;
    function assertEq(bytes memory left, bytes memory right) external pure;
    function assertEq(string memory left, string memory right, string memory message) external pure;
    function assertEq(uint256[] memory left, uint256[] memory right) external pure;
    function assertNotEq(bytes memory left, bytes memory right) external pure;
    function assertNotEq(address[] memory left, address[] memory right) external pure;
    function assertTrue(bool condition) external pure;
    function assertApproxEqAbs(uint256 left, uint256 right, uint256 maxDelta) external pure;
    function assertApproxEqAbs(int256 left, int256 right, uint256 maxDelta, string calldata error) external pure;
    function assertApproxEqAbsDecimal(uint256 left, uint256 right, uint256 maxDelta, uint256 decimals) external pure;
    function expectRevert() external;
    function expectRevert(bytes calldata revertData) external;
    function expectRevert(bytes4 revertData) external;
    function expectPartialRevert(bytes4 revertData) external;
    function expectEmit() external;
    function expectEmit(address emitter) external;
    function expectEmit(bool checkTopic1, bool checkTopic2, bool checkTopic3, bool checkData) external;
    function expectEmit(bool checkTopic1, bool checkTopic2, bool checkTopic3, bool checkData, address emitter)
        external;
    function deployCode(string calldata artifact) external returns (address);
    function deployCode(string calldata artifact, bytes calldata constructorArgs) external returns (address);
    function deployCode(string calldata artifact, bytes calldata constructorArgs, bytes32 salt) external returns (address);
    function startPrank(address sender) external;
    function stopPrank() external;
    function load(address target, bytes32 slot) external view returns (bytes32);
    function addr(uint256 privateKey) external pure returns (address);
    function sign(uint256 privateKey, bytes32 digest) external pure returns (uint8 v, bytes32 r, bytes32 s);
    function signCompact(uint256 privateKey, bytes32 digest) external pure returns (bytes32 r, bytes32 vs);
    function envUint(string calldata name) external view returns (uint256);
    function envString(string calldata name) external view returns (string memory);
    function envOr(string calldata name, uint256 defaultValue) external view returns (uint256);
    function envOr(string calldata name, int256 defaultValue) external view returns (int256);
    function envOr(string calldata name, bool defaultValue) external view returns (bool);
    function envOr(string calldata name, address defaultValue) external view returns (address);
    function envOr(string calldata name, bytes32 defaultValue) external view returns (bytes32);
    function envOr(string calldata name, string calldata defaultValue) external view returns (string memory);
    function envOr(string calldata name, string calldata delim, uint256[] calldata defaultValue)
        external
        view
        returns (uint256[] memory);
    function envExists(string calldata name) external view returns (bool);
    function randomUint() external view returns (uint256);
    function randomUint(uint256 min, uint256 max) external view returns (uint256);
    function randomUint(uint256 bits) external view returns (uint256);
    function randomInt() external view returns (int256);
    function randomInt(uint256 bits) external view returns (int256);
    function randomAddress() external view returns (address);
    function randomBool() external view returns (bool);
    function randomBytes(uint256 len) external view returns (bytes memory);
    function randomBytes4() external view returns (bytes4);
    function randomBytes8() external view returns (bytes8);
    function unixTime() external view returns (uint256);
    function setSeed(uint256 seed) external;
    function roll(uint256 blockNumber) external;
    function store(address target, bytes32 slot, bytes32 value) external;
    function snapshotState() external returns (uint256);
    function revertToState(uint256 id) external returns (bool);
    function revertToStateAndDelete(uint256 id) external returns (bool);
    function deleteStateSnapshot(uint256 id) external returns (bool);
    function deleteStateSnapshots() external;
    function snapshot() external returns (uint256);
    function revertTo(uint256 id) external returns (bool);
    function revertToAndDelete(uint256 id) external returns (bool);
    function deleteSnapshot(uint256 id) external returns (bool);
    function deleteSnapshots() external;
    function startSnapshotGas(string calldata name) external;
    function coinbase(address newCoinbase) external;
    function fee(uint256 newBasefee) external;
    function chainId(uint256 newChainId) external;
    function prevrandao(bytes32 newPrevrandao) external;
    function prevrandao(uint256 newPrevrandao) external;
    function difficulty(uint256 newDifficulty) external;
    function getBlockNumber() external view returns (uint256);
    function getBlockTimestamp() external view returns (uint256);
    function blobBaseFee(uint256 newBlobBaseFee) external;
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function setArbitraryStorage(address target) external;
    function setArbitraryStorage(address target, bool overwrite) external;
}

interface SVM {
    function createUint256(string memory name) external pure returns (uint256);
    function createAddress(string memory name) external pure returns (address);
    function createBool(string memory name) external pure returns (bool);
    function createBytes32(string memory name) external pure returns (bytes32);
    function createBytes(uint256 size, string memory name) external pure returns (bytes memory);
    function createInt(uint256 bits, string memory name) external pure returns (int256);
    function enableSymbolicStorage(address target) external;
    function snapshotStorage(address target) external returns (uint256);
    function createCalldata(address target) external pure returns (bytes memory);
    function createCalldata(string memory name) external pure returns (bytes memory);
    function createCalldata(string memory name, bool includeViews) external pure returns (bytes memory);
    function createCalldata(string memory file, string memory name) external pure returns (bytes memory);
    function executeFromHere() external;
}

abstract contract Cheats {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    SVM internal constant svm = SVM(address(uint160(uint256(keccak256("svm cheat code")))));
}
