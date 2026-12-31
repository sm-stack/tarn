// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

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
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function parseBytes(string calldata hexString) external pure returns (bytes memory);
}

contract ZkLighterTest {
    event log_named_uint(string key, uint256 value);
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint256 constant R = 52435875175126190479447740508185965837690552500527637822603658699938581184513;
    uint256 constant PROOF = 100;
    uint256 constant INPUT = 1316;
    bytes4 constant SELECTOR = bytes4(keccak256("Verify(bytes,uint256[])"));

    address immutable pinned = deploy(".tarn/reference/ZkLighterVerifier.bin");
    address immutable deployedKey = deploy(".tarn/reference/mainnet/ZkLighterVerifier.bin");
    address immutable tarn = deployRuntime("out/Witness.hex");
    address immutable tarnMainnet = deployRuntime(".tarn/mainnet/out/Witness.hex");

    function deployRuntime(string memory path) private returns (address target) {
        bytes memory code = vm.parseBytes(string.concat("0x", vm.readFile(path)));
        require(code.length < 24576, path);
        target = createContract(abi.encodePacked(hex"61", uint16(code.length), hex"80600a5f395ff3", code), path);
        require(target.codehash == keccak256(code), path);
    }

    function deploy(string memory path) private returns (address) {
        return createContract(vm.parseBytes(string.concat("0x", vm.readFile(path))), path);
    }

    function createContract(bytes memory init, string memory path) private returns (address target) {
        assembly {
            target := create(0, add(init, 32), mload(init))
        }
        require(target.code.length > 0, path);
    }

    function input() private view returns (bytes memory) {
        return vm.readFileBinary("fixtures/batch-293213.bin");
    }

    function overwrite(bytes memory data, uint256 offset, uint256 value) private pure {
        require(offset + 32 <= data.length);
        assembly {
            mstore(add(add(data, 32), offset), value)
        }
    }

    function check(address target, bytes memory data, bool success, bytes memory expected) private view {
        // Malformed points consume all gas forwarded to the precompile.
        (bool ok, bytes memory out) = target.staticcall{gas: 5_000_000}(data);
        require(ok == success, "unexpected status");
        require(keccak256(out) == keccak256(expected), "unexpected return or revert bytes");
    }

    function all(bytes memory data, bool success, bytes memory expected) private view {
        check(pinned, data, success, expected);
        check(tarn, data, success, expected);
        check(deployedKey, data, success, expected);
        check(tarnMainnet, data, success, expected);
    }

    function failure(bytes memory data, string memory reason) private view {
        all(data, false, abi.encodeWithSignature("Error(string)", reason));
    }

    function measure(address target, bytes memory data, bool expected, string memory label) private {
        (bool ok, bytes memory out) = target.staticcall(data);
        uint256 gasUsed = vm.lastCallGas().gasTotalUsed;
        require(ok && keccak256(out) == keccak256(abi.encode(expected)), label);
        emit log_named_uint(label, gasUsed);
    }

    function compare(bytes memory data) private {
        measure(pinned, data, false, "GitHub Solidity gas");
        measure(tarn, data, false, "GitHub Tarn gas");
        measure(deployedKey, data, true, "Mainnet Solidity gas");
        measure(tarnMainnet, data, true, "Mainnet Tarn gas");
    }

    function testBatch293213() public {
        emit log_named_uint("GitHub Solidity bytes", pinned.code.length);
        emit log_named_uint("GitHub Tarn bytes", tarn.code.length);
        emit log_named_uint("Mainnet Solidity bytes", deployedKey.code.length);
        emit log_named_uint("Mainnet Tarn bytes", tarnMainnet.code.length);
        compare(input());
    }

    function testBatch293211() public {
        compare(vm.readFileBinary("fixtures/batch-293211.bin"));
    }

    function testInputRangeAndCount() public view {
        bytes memory data = input();
        overwrite(data, INPUT, R - 1);
        all(data, true, abi.encode(false));
        overwrite(data, INPUT, R);
        failure(data, "inputs are bigger than r");
        overwrite(data, INPUT - 32, 0);
        failure(data, "wrong number of public inputs");
        failure(abi.encodeWithSelector(SELECTOR, new bytes(1184), new uint256[](2)), "wrong number of public inputs");
    }

    function testAliasedTails() public view {
        // The one-element input array doubles as a one-byte proof.
        bytes memory data = input();
        overwrite(data, 4, 1280);
        failure(data, "wrong proof size");
    }

    function testInfinityCommitments() public view {
        bytes memory data = abi.encodeWithSelector(SELECTOR, new bytes(1184), new uint256[](1));
        all(data, true, abi.encode(false));
    }

    function testProofSize() public view {
        bytes memory data = input();
        overwrite(data, PROOF - 32, 1183);
        failure(data, "wrong proof size");
        overwrite(data, PROOF - 32, 1185);
        failure(data, "wrong proof size");
    }

    function testOpenings() public view {
        uint256[7] memory offsets = [uint256(0x240), 0x260, 0x280, 0x2a0, 0x2c0, 0x340, 0x420];
        for (uint256 i; i < offsets.length; ++i) {
            bytes memory data = input();
            overwrite(data, PROOF + offsets[i], R);
            failure(data, "openings bigger than r");
        }
    }

    function testPairingFailure() public view {
        bytes memory data = input();
        data[PROOF + 0x25f] ^= 0x01;
        all(data, true, abi.encode(false));
        data = input();
        // Replace the opening with another valid point, L.
        assembly {
            let proof := add(data, 132)
            mcopy(add(proof, 0x360), proof, 96)
        }
        all(data, true, abi.encode(false));
    }

    function testInvalidPoint() public view {
        bytes memory data = input();
        overwrite(data, PROOF, type(uint256).max);
        failure(data, "error ec operation");
        data = input();
        overwrite(data, PROOF + 0x120, type(uint256).max);
        failure(data, "error ec operation");
        data = input();
        overwrite(data, PROOF + 0x3c0, type(uint256).max);
        failure(data, "error ec operation");
    }

    function testMalformedAbi() public view {
        all(hex"", false, "");
        all(abi.encodePacked(SELECTOR, uint256(64)), false, "");
        all(abi.encodePacked(SELECTOR, abi.encode(64, 96, 1184, 1, 0)), false, "");
        bytes memory data = input();
        data[0] ^= 0x01;
        all(data, false, "");
        data = input();
        overwrite(data, 4, type(uint256).max);
        all(data, false, "");
        data = input();
        overwrite(data, 36, 1 << 64);
        all(data, false, "");
        data = input();
        overwrite(data, PROOF - 32, 1 << 64);
        all(data, false, "");
        data = input();
        assembly {
            mstore(data, sub(mload(data), 1))
        }
        all(data, false, "");
    }

    function testUnalignedTails() public {
        bytes memory data = bytes.concat(input(), hex"00");
        assembly {
            mcopy(add(data, 101), add(data, 100), sub(mload(data), 69))
        }
        overwrite(data, 4, 65);
        overwrite(data, 36, 1281);
        compare(data);
    }

    function testNonpayable() public {
        bytes memory data = input();
        address[4] memory targets = [pinned, tarn, deployedKey, tarnMainnet];
        for (uint256 i; i < targets.length; ++i) {
            (bool ok, bytes memory out) = targets[i].call{value: 1}(data);
            require(!ok && out.length == 0);
        }
    }
}
