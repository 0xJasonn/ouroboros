// SPDX-License-Identifier: MIT
pragma solidity >=0.8.0 <0.9.0;

/// The halmos `svm` cheatcodes these examples call. halmos-cheatcodes (AGPL-3.0) declares the
/// full set; these declarations name the same functions at the same address, so the examples
/// need no dependency beyond forge-std.
interface Svm {
    function createAddress(string memory name) external pure returns (address value);
    function createBytes(uint256 byteSize, string memory name) external pure returns (bytes memory value);
    function createCalldata(string memory contractOrInterfaceName) external pure returns (bytes memory data);
    function snapshotStorage(address) external returns (uint256 id);
}

abstract contract SymTest {
    /// keccak256("svm cheat code"), as halmos defines it.
    Svm internal constant svm = Svm(address(uint160(uint256(keccak256("svm cheat code")))));
}
