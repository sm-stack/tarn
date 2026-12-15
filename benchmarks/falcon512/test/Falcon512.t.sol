// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

import {Falcon512Deploy} from "../.adder/out/Falcon512Deploy.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function lastCallGas() external view returns (Gas memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseTomlBytes32Array(string calldata toml, string calldata key) external pure returns (bytes32[] memory);
}

contract Falcon512Test {
    event log_named_uint(string key, uint256 value);

    address immutable target;

    constructor() {
        target = address(Falcon512Deploy.deploy());
        require(target.code.length > 0 && target.code.length <= 24576);
    }

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function input(string memory key) internal view returns (bytes memory) {
        bytes32[] memory words = vm.parseTomlBytes32Array(vm.readFile("Adder.toml"), key);
        return abi.encodePacked(words);
    }

    function check(bytes memory data, uint256 expected) internal view {
        (bool ok, bytes memory result) = target.staticcall(data);
        require(ok && result.length == 32 && abi.decode(result, (uint256)) == expected);
    }

    function testKat16() public {
        check(input(".test[0].args"), 1);
        emit log_named_uint("Verifier execution gas", vm.lastCallGas().gasTotalUsed);
    }

    function testChangedMessage() public view {
        bytes memory data = input(".test[0].args");
        data[1068] ^= 0x01;
        check(data, 0);
    }

    function testNoncanonicalKey() public view {
        bytes memory data = input(".test[0].args");
        data[4] = 0xff;
        (bool ok,) = target.staticcall(data);
        require(!ok);
    }
}
