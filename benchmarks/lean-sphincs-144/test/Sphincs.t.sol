// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

import {SphincsDeploy} from "../.adder/out/SphincsDeploy.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function lastCallGas() external view returns (Gas memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract SphincsTest {
    event log_named_uint(string key, uint256 value);

    address immutable target;

    constructor() {
        target = address(SphincsDeploy.deploy());
        require(target.code.length > 0 && target.code.length <= 24576);
    }

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function check(bytes memory data, uint256 expected) internal view {
        (bool ok, bytes memory result) = target.staticcall(data);
        require(ok && result.length == 32 && abi.decode(result, (uint256)) == expected);
    }

    function testKey() public {
        check(vm.readFileBinary("fixtures/key0_0.bin"), 1);
        emit log_named_uint("Verifier execution gas", vm.lastCallGas().gasTotalUsed);
    }

    function testKat() public {
        check(vm.readFileBinary("fixtures/kat.bin"), 1);
        emit log_named_uint("Verifier execution gas", vm.lastCallGas().gasTotalUsed);
    }

    function testChangedMessage() public view {
        bytes memory data = vm.readFileBinary("fixtures/key0_0.bin");
        data[68] ^= 0x01;
        check(data, 0);
    }

    function testShortInput() public view {
        (bool ok,) = target.staticcall(hex"f2fd7e98");
        require(!ok);
    }
}
