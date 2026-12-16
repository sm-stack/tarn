// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

import {LeanXmss} from "../.upstream/contracts/src/LeanXmss.sol";
import {LeanXmssReference} from "../.upstream/contracts/test/helpers/LeanXmssReference.sol";

// Give each internal library the same raw API as leanxmss_test. Slicing
// calldata leaves Solidity's free memory pointer alone until after verify.
contract Reference {
    fallback(bytes calldata input) external returns (bytes memory) {
        require(input.length == 1966);
        require(LeanXmssReference.verify(input[:36], input[36:72], input[72:]));
        return abi.encode(true);
    }
}

contract Unrolled {
    fallback(bytes calldata input) external returns (bytes memory) {
        require(input.length == 1966);
        require(LeanXmss.verify(input[:36], input[36:72], input[72:]));
        return abi.encode(true);
    }
}

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function lastCallGas() external view returns (Gas memory);
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function trim(string calldata) external pure returns (string memory);
    function envOr(string calldata, string calldata) external view returns (string memory);
    function getEvmVersion() external pure returns (string memory);
}

contract LeanXmssTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 constant DOMAIN = keccak256("leanXMSS registration proof of possession v1");
    event log_named_uint(string key, uint256 value);
    error Disagreement(uint256 row, uint256 implementation);

    address[4] targets;
    uint256[4] costs;

    function runtime(string memory file) private view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.trim(vm.readFile(file))));
    }

    // Same 10-byte init program for all runtimes, including the geas hex.
    function deploy(bytes memory code) private returns (address target, uint256 used) {
        require(code.length > 0 && code.length <= 24576);
        bytes memory init = bytes.concat(hex"61", bytes2(uint16(code.length)), hex"80600a5f395ff3", code);
        assembly ("memory-safe") {
            let n := mload(init)
            let ptr := add(init, 32)
            let before := gas()
            target := create(0, ptr, n)
            used := sub(before, gas())
        }
        require(target.codehash == keccak256(code));
        // solc 0.8.38 emits DUP3 DUP3 PUSH0, then SWAP6 POP GAS around CREATE.
        used -= 15;
        uint256 words = (code.length + 31) / 32;
        uint256 initWords = (init.length + 31) / 32;
        // Base + init metering + init opcodes + copy + memory + code deposit.
        require(used == 32000 + 2 * initWords + 16 + 6 * words + words * words / 512 + 200 * code.length);
    }

    function setUp() public {
        require(keccak256(bytes(vm.getEvmVersion())) == keccak256("osaka"));
        string memory dir = vm.envOr("XMSS_DIR", string("out"));
        (targets[0], costs[0]) = deploy(runtime(string.concat(".adder/", dir, "/xmss.hex")));
        (targets[1], costs[1]) = deploy(type(Reference).runtimeCode);
        (targets[2], costs[2]) = deploy(type(Unrolled).runtimeCode);
        (targets[3], costs[3]) = deploy(runtime(".upstream/contracts/test/sys-asm/leanxmss_test/main.hex"));
    }

    function name(uint256 i) private pure returns (string memory) {
        return ["Adder", "Reference", "Unrolled", "sys-asm"][i];
    }

    function testDeployment() public {
        for (uint256 i; i < 4; ++i) {
            emit log_named_uint(string.concat(name(i), " bytes"), targets[i].code.length);
            emit log_named_uint(string.concat(name(i), " CREATE"), costs[i]);
        }
    }

    function check(uint256 row, uint256 i, bytes memory data, bool expected) private view returns (uint256) {
        (bool ok, bytes memory result) = targets[i].staticcall{gas: 2_000_000}(data);
        Vm.Gas memory g = vm.lastCallGas();
        if (ok != expected || g.gasRemaining == 0) revert Disagreement(row, i);
        if (ok ? (result.length != 32 || abi.decode(result, (uint256)) != 1) : result.length != 0) {
            revert Disagreement(row, i);
        }
        return g.gasTotalUsed;
    }

    function testVectors() public {
        this.replay(vm.readFileBinary(".upstream/vectors.bin"));
    }

    function replay(bytes calldata records) external {
        uint256 cursor;
        uint256 accepted;
        uint256 registered;
        uint256[4] memory validGas;
        uint256[4] memory rejectedGas;
        for (uint256 row; row < 762; ++row) {
            uint256 size = uint16(bytes2(records[cursor:cursor + 2]));
            bool expected = records[cursor + 2] == 0x01;
            cursor += 3;
            bytes calldata data = records[cursor:cursor + size];
            cursor += size;
            if (expected) ++accepted;
            for (uint256 i; i < 4; ++i) {
                uint256 g = check(row, i, data, expected);
                if (row == 0) emit log_named_uint(string.concat(name(i), " leanVM"), g);
                if (row == 134) emit log_named_uint(string.concat(name(i), " leaf zero"), g);
                if (row == 135) emit log_named_uint(string.concat(name(i), " last leaf"), g);
                if (expected) validGas[i] += g;
                else rejectedGas[i] += g;
            }
            if (row >= 733) {
                bool registers = records[cursor] == 0x01;
                bytes calldata bls = records[cursor + 1:cursor + 49];
                cursor += 49;
                bytes32 m = keccak256(abi.encodePacked(DOMAIN, uint256(31337), bls, data[:36]));
                bytes memory request = bytes.concat(data[:36], m, bytes4(0), data[72:]);
                if (registers) ++registered;
                for (uint256 i; i < 4; ++i) {
                    check(row + 29, i, request, registers);
                }
            }
        }
        require(cursor == records.length && accepted == 234 && registered == 4);
        for (uint256 i; i < 4; ++i) {
            emit log_named_uint(string.concat(name(i), " accepted total"), validGas[i]);
            emit log_named_uint(string.concat(name(i), " rejected total"), rejectedGas[i]);
        }
    }
}
