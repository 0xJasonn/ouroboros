// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface DeployJsonVm {
    function deployCode(string calldata) external returns (address);
}

contract JsonCounter {
    uint256 public count;

    function set(uint256 x) external {
        count = x;
    }
}

/// `deployCode` of a path to an artifact file, checked against forge 1.8.6: the path is
/// relative to the project root, with or without `./`.
contract DeployJsonTest {
    DeployJsonVm internal constant vm =
        DeployJsonVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function check_a_relative_path(uint256 x) public {
        JsonCounter counter = JsonCounter(vm.deployCode("./out/DeployJson.t.sol/JsonCounter.json"));
        counter.set(x);
        assert(counter.count() == x);
    }

    function check_a_plain_path() public {
        JsonCounter counter = JsonCounter(vm.deployCode("out/DeployJson.t.sol/JsonCounter.json"));
        assert(counter.count() == 0);
    }

    function check_the_wrong_code(uint256 x) public {
        JsonCounter counter = JsonCounter(vm.deployCode("out/DeployJson.t.sol/JsonCounter.json"));
        counter.set(x);
        assert(counter.count() != 7);
    }

    /// solc's, Truffle's and combined JSON's shapes, each of a contract that answers 42.
    function check_other_compilers_files() public {
        string[3] memory files = ["Solc", "Truffle", "Combined"];
        for (uint256 i = 0; i < files.length; i++) {
            address made = vm.deployCode(string.concat("artifacts-files/", files[i], ".json"));
            (bool ok, bytes memory data) = made.call("");
            assert(ok && abi.decode(data, (uint256)) == 42);
        }
    }

    function check_a_missing_file() public {
        vm.deployCode("out/Nope.sol/Nope.json");
    }
}
