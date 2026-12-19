// SPDX-License-Identifier: MIT
pragma solidity 0.8.38;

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
    function toString(uint256) external pure returns (string memory);
    function getEvmVersion() external pure returns (string memory);
}

contract LeanXmssTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string key, uint256 value);
    error Disagreement(uint256 row, uint256 implementation);

    address[2] targets;
    uint256[2] costs;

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
        (targets[0], costs[0]) = deploy(runtime(string.concat(".tarn/", dir, "/xmss160.hex")));
        (targets[1], costs[1]) = deploy(runtime(".upstream/evm/bytecode/leanxmss.hex"));
    }

    function name(uint256 i) private pure returns (string memory) {
        return i == 0 ? "Tarn" : "Geas";
    }

    function testDeployment() public {
        for (uint256 i; i < 2; ++i) {
            emit log_named_uint(string.concat(name(i), " bytes"), targets[i].code.length);
            emit log_named_uint(string.concat(name(i), " CREATE"), costs[i]);
        }
    }

    function vector(uint256 row) private view returns (bytes memory) {
        return vm.readFileBinary(string.concat(".upstream/inputs/", vm.toString(row), ".bin"));
    }

    function check(uint256 row, bytes memory data, bool expected) private {
        uint256 tarnGas;
        for (uint256 i; i < 2; ++i) {
            (bool ok, bytes memory result) = targets[i].staticcall(data);
            uint256 used = vm.lastCallGas().gasTotalUsed;
            if (!ok || result.length != 32 || abi.decode(result, (bool)) != expected) {
                revert Disagreement(row, i);
            }
            if (expected) {
                emit log_named_uint(string.concat(name(i), " vector ", vm.toString(row)), used);
                if (i == 0) tarnGas = used;
                else require(tarnGas < used && tarnGas < 19_635, "Tarn gas regression");
            }
        }
    }

    function testUpstream() public {
        for (uint256 row; row < 33; ++row) {
            check(row, vector(row), row < 6);
        }
    }

    function testTampering() public {
        bytes memory data = vector(0);
        for (uint256 j; j < 2344; ++j) {
            uint256 offset = j < 40 ? 132 + j : j < 80 ? 228 + j - 40 : 324 + j - 80;
            bytes1 bit = bytes1(uint8(1 << (j % 8)));
            data[offset] ^= bit;
            check(j, data, false);
            data[offset] ^= bit;
        }
    }

    function malformed(bytes memory data, uint256 value) private {
        for (uint256 i; i < 2; ++i) {
            (bool ok, bytes memory out) = targets[i].call{value: value}(data);
            require(!ok && out.length == 0, "expected empty revert");
        }
    }

    function testABI() public {
        bytes memory data = vector(0);
        malformed(data, 1);
        malformed(bytes.concat(data, hex"00"), 0);
        uint256[13] memory positions = [uint256(0), 35, 67, 99, 131, 227, 323, 172, 195, 268, 291, 2588, 2595];
        for (uint256 j; j < positions.length; ++j) {
            data[positions[j]] ^= 0x01;
            malformed(data, 0);
            data[positions[j]] ^= 0x01;
        }
        assembly ("memory-safe") { mstore(data, 2595) }
        malformed(data, 0);
    }
}
