// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {ZeroRuns} from "./ZeroRuns.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function parseAddress(string calldata) external pure returns (address);
    function parseJsonString(string calldata, string calldata) external pure returns (string memory);
    function keyExistsJson(string calldata, string calldata) external view returns (bool);
    function parseTomlBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function toString(uint256) external pure returns (string memory);
    function lastCallGas() external view returns (Gas memory);
    function etch(address, bytes calldata) external;
    function cool(address) external;
}

contract ZirenTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant PROXY = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    event log_named_uint(string key, uint256 value);

    address[] satellites;
    address main;
    address mode3;
    uint256 bundleGas;
    uint256 wrapperGas;

    function artifact(string memory name) internal view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(string.concat(".adder/out/", name, ".hex"))));
    }

    function rawCall() internal view returns (bytes memory) {
        bytes32[] memory args = vm.parseTomlBytes32Array(vm.readFile("Adder.toml"), ".test[0].args");
        bytes memory data = abi.encodePacked(hex"6b406341", args);
        require(sha256(data) == 0xb751006a076add2f541de6e265cf2f7e845e11641c385bbc927dba2c53623361);
        return data;
    }

    function compressedCall() internal view returns (bytes memory) {
        bytes memory data = vm.readFileBinary("test/mode3.abi");
        require(sha256(data) == 0xf953e380eb33c96d1150cf29bda5145f3765d16a1a002eee77d7958f95ff02af);
        return data;
    }

    // The code deposit alone exceeds the calldata floor for these deployments.
    function intrinsic(bytes memory data) internal pure returns (uint256 gas) {
        gas = 21000;
        for (uint256 i; i < data.length; ++i) {
            gas += data[i] == 0 ? 4 : 16;
        }
    }

    function install(string memory name, address expected) internal {
        bytes memory input = bytes.concat(bytes32(0), artifact(string.concat(name, ".creation")));
        (bool ok, bytes memory result) = PROXY.call(input);
        require(ok && keccak256(result) == keccak256(abi.encodePacked(expected)), "CREATE2 failed");
        bundleGas += vm.lastCallGas().gasTotalUsed + intrinsic(input);
        require(expected.code.length > 0 && expected.code.length <= 24576, "size");
        require(expected.codehash == keccak256(artifact(name)), "runtime mismatch");
    }

    // Ordinary nested calls keep --gas-report isolation from charging a
    // second transaction's intrinsic gas for each deployment.
    function setUp() public {
        this.deployBundle();
    }

    function deployBundle() external {
        // Same preinstalled deterministic deployer as Anvil and Adder.
        bytes memory proxy =
            hex"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3";
        if (PROXY.code.length == 0) vm.etch(PROXY, proxy);
        require(PROXY.codehash == keccak256(proxy));
        string memory bundle = vm.readFile(".adder/out/bundle.json");
        for (uint256 i;; ++i) {
            string memory key = string.concat(".satellites[", vm.toString(i), "]");
            if (!vm.keyExistsJson(bundle, key)) break;
            string memory pin = vm.parseJsonString(bundle, string.concat(key, ".address"));
            satellites.push(vm.parseAddress(string.concat("0x", pin)));
        }
        require(satellites.length != 0);
        for (uint256 i = satellites.length; i > 0;) {
            --i;
            install(string.concat("sat_", vm.toString(i)), satellites[i]);
        }
        main = vm.parseAddress(string.concat("0x", vm.parseJsonString(bundle, ".main.address")));
        install("ziren", main);
        // CREATE2 warmed each satellite in this setup transaction. Separate
        // deployment transactions pay a cold EXTCODEHASH for every Main pin.
        bundleGas += (2600 - 100) * satellites.length;
        bytes memory init = bytes.concat(type(ZeroRuns).creationCode, abi.encode(main));
        // Subtract identical measurement overhead using an empty CREATE.
        // The nonempty CREATE includes initcode metering and code deposit.
        (, uint256 base) = deploy(new bytes(0));
        (address wrapper, uint256 cost) = deploy(init);
        require(wrapper.code.length != 0);
        mode3 = wrapper;
        wrapperGas = intrinsic(init) + 32000 + cost - base;
    }

    function deploy(bytes memory init) internal returns (address addr, uint256 used) {
        assembly ("memory-safe") {
            let before := gas()
            addr := create(0, add(init, 32), mload(init))
            used := sub(before, gas())
        }
        require(addr != address(0));
    }

    function accepts(address target, bytes memory data) internal returns (uint256) {
        for (uint256 i; i < satellites.length; ++i) {
            vm.cool(satellites[i]);
        }
        vm.cool(main);
        (bool ok, bytes memory result) = target.staticcall(data);
        require(ok && result.length == 32 && abi.decode(result, (uint256)) == 1, "valid proof rejected");
        return vm.lastCallGas().gasTotalUsed;
    }

    function testRaw() public {
        emit log_named_uint("Raw execution gas", accepts(main, rawCall()));
        emit log_named_uint("Bundle deploy gas", bundleGas);
    }

    function testMode3() public {
        emit log_named_uint("Mode 3 execution gas", accepts(mode3, compressedCall()));
        emit log_named_uint("Bundle + wrapper deploy gas", bundleGas + wrapperGas);
    }

    function rejects(address target, bytes memory data) internal view {
        (bool ok,) = target.staticcall(data);
        require(!ok, "mutation accepted");
    }

    function flip(address target, bytes memory data, uint256 pos) internal view {
        data[pos] ^= 0x01;
        rejects(target, data);
        data[pos] ^= 0x01;
    }

    function truncate(address target, bytes memory data) internal view {
        assembly ("memory-safe") { mstore(data, sub(mload(data), 32)) }
        rejects(target, data);
    }

    function testRawMutations() public view {
        bytes memory data = rawCall();
        // Selector, output digest, header, mode, profile, last root, public
        // output, fraction, GKR, opening, reduction, WHIR and two path nodes.
        uint256[14] memory offsets =
            [uint256(0), 36, 100, 105, 106, 206825, 138, 1062, 9302, 46298, 60298, 80786, 100000, 206730];
        for (uint256 i; i < offsets.length; ++i) {
            flip(main, data, offsets[i]);
        }
        truncate(main, data);
        data = rawCall();
        // Exactly p in little-endian form.
        data[1062] = 0x01;
        data[1063] = 0;
        data[1064] = 0;
        data[1065] = 0x7f;
        rejects(main, data);
    }

    function testMode3Mutations() public view {
        bytes memory data = compressedCall();
        uint256[7] memory offsets = [uint256(0), 36, 100, 105, 106, 181613, 138];
        for (uint256 i; i < offsets.length; ++i) {
            flip(mode3, data, offsets[i]);
        }
        truncate(mode3, data);
    }

    function createMain(bytes memory init) internal returns (address deployed) {
        assembly ("memory-safe") { deployed := create(0, add(init, 32), mload(init)) }
    }

    function testConstructorChecksEveryPin() public {
        bytes memory init = artifact("ziren.creation");
        // A fresh CREATE avoids mistaking a CREATE2 collision for a failed pin.
        require(createMain(init).codehash == main.codehash, "control");
        for (uint256 i; i < satellites.length; ++i) {
            address sat = satellites[i];
            bytes memory original = sat.code;
            vm.etch(sat, hex"00");
            require(createMain(init) == address(0), "bad pin accepted");
            vm.etch(sat, original);
        }
    }
}
