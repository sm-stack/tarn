// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanSphincs} from "./LeanSphincs.sol";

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
    function parseBytes(string calldata text) external pure returns (bytes memory);
    function trim(string calldata text) external pure returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract LeanSphincs160Test {
    event log_named_uint(string key, uint256 value);
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address immutable sol = address(new LeanSphincs());
    address immutable tarn;

    constructor() {
        bytes memory code = vm.parseBytes(string.concat("0x", vm.trim(vm.readFile("out/Witness.hex"))));
        require(code.length > 0 && code.length < 24576);
        bytes memory init = abi.encodePacked(hex"61", uint16(code.length), hex"80600a5f395ff3", code);
        address target;
        assembly ("memory-safe") {
            target := create(0, add(init, 32), mload(init))
        }
        require(target.codehash == keccak256(code));
        tarn = target;
    }
    uint256 constant SIZE = 6980;
    uint256 constant SIG = 6772;

    function vector(uint256 i) internal view returns (bytes memory cd) {
        return vector(vm.readFileBinary("test/vectors.bin"), i);
    }

    function vector(bytes memory all, uint256 i) internal pure returns (bytes memory cd) {
        require(all.length == 37 * SIZE && i < 37);
        cd = new bytes(SIZE);
        assembly ("memory-safe") {
            mcopy(add(cd, 32), add(add(all, 32), mul(i, SIZE)), SIZE)
        }
    }

    function check(address impl, bytes memory cd, bool expected) internal view {
        bool ok;
        uint256 size;
        uint256 result;
        assembly ("memory-safe") {
            ok := staticcall(gas(), impl, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            result := mload(0)
        }
        require(ok && size == 32 && result == (expected ? 1 : 0), "wrong verification result");
    }

    function both(bytes memory cd, bool expected) internal view {
        check(sol, cd, expected);
        check(tarn, cd, expected);
    }

    function testVectors() public {
        emit log_named_uint("Solidity bytes", sol.code.length);
        emit log_named_uint("Tarn bytes", tarn.code.length);
        require(tarn.code.length > 0 && tarn.code.length < 24576);
        // Ten positives, then six bad sums and 21 bad roots.
        bytes memory all = vm.readFileBinary("test/vectors.bin");
        for (uint256 i; i < 37; ++i) {
            bytes memory cd = vector(all, i);
            check(sol, cd, i < 10);
            uint256 baseline = vm.lastCallGas().gasTotalUsed;
            check(tarn, cd, i < 10);
            uint256 used = vm.lastCallGas().gasTotalUsed;
            emit log_named_uint("Vector", i);
            emit log_named_uint("Solidity gas", baseline);
            emit log_named_uint("Tarn gas", used);
            if (i < 10) require(used <= 180_000, "ordered gas regression");
        }
    }

    function flip(bytes memory cd, uint256 pos, uint256 bit) internal view {
        cd[pos] ^= bytes1(uint8(1 << bit));
        both(cd, false);
        cd[pos] ^= bytes1(uint8(1 << bit));
    }

    function mutations(uint256 v) internal view {
        bytes memory cd = vector(v);
        for (uint256 i; i < 1024; ++i) flip(cd, 4 + i / 8, i % 8);
        // Sweep the entire signature, including all three WOTS+C counters.
        for (uint256 i; i < 8 * SIG; ++i) flip(cd, 196 + i / 8, i % 8);
        for (uint256 mask = 1; mask < 8; ++mask) {
            for (uint256 i = 8; i <= 32; ++i) {
                if (mask & 4 == 0 && i < 20) continue;
                bytes memory changed = bytes.concat(cd);
                for (uint256 k; k < 3; ++k) {
                    if (mask & (1 << k) == 0) continue;
                    uint256 start = k == 2 ? 8 : 20;
                    uint256 off = k == 2 ? 100 : 4 + k * 32;
                    if (i == 32) {
                        for (uint256 j = start; j < 32; ++j) changed[off + j] = 0xff;
                    } else if (i >= start) changed[off + i] = 0x5a;
                }
                both(changed, false);
            }
        }
        both(cd, true);
    }

    function testKey00() public view { mutations(0); }
    function testKey01() public view { mutations(1); }
    function testKey12() public view { mutations(2); }
    function testKey13() public view { mutations(3); }
    function testSecondCounter() public view { mutations(4); }
    function testCounterFedcc9c1() public view { mutations(5); }
    function testLeafFFFFF() public view { mutations(6); }
    function testLeafAA555() public view { mutations(7); }
    function testLeaf55AAA() public view { mutations(8); }
    function testLeaf80000() public view { mutations(9); }

    function testEncodings() public view {
        bytes memory all = vm.readFileBinary("test/vectors.bin");
        for (uint256 i; i < 10; ++i) {
            bytes memory cd = vector(all, i);
            both(bytes.concat(cd, hex"01"), true);
            cd[196 + SIG] = 0x01;
            both(cd, true);
            cd[196 + SIG] = 0x00;
            bytes memory moved = bytes.concat(cd, new bytes(32));
            assembly ("memory-safe") {
                mcopy(add(moved, 228), add(moved, 196), sub(SIZE, 164))
                mstore(add(moved, 164), 192)
                mstore(add(moved, 196), not(0))
            }
            both(moved, true);
            // Offset 161 is unaligned. End immediately after the signature.
            assembly ("memory-safe") {
                mcopy(add(moved, 197), add(moved, 228), add(32, SIG))
                mstore(add(moved, 164), 161)
                mstore(moved, add(197, SIG))
            }
            both(moved, true);
            moved[197] ^= 0x01;
            both(moved, false);
            // Both adjacent signature lengths have the same ABI padded length.
            assembly ("memory-safe") { mstore(add(cd, 196), add(SIG, 1)) }
            both(cd, false);
            assembly ("memory-safe") { mstore(add(cd, 196), sub(SIG, 1)) }
            both(cd, false);
            cd[195 + SIG] = 0;
            both(cd, false);
            assembly ("memory-safe") { mstore(add(cd, 196), SIG) }
            uint256[5] memory sizes = [uint256(196 + SIG - 1), 195, 163, 4, 0];
            for (uint256 j; j < sizes.length; ++j) {
                uint256 size = sizes[j];
                assembly ("memory-safe") { mstore(cd, size) }
                (bool a, bytes memory x) = sol.staticcall(cd);
                (bool b, bytes memory y) = tarn.staticcall(cd);
                require(!a && !b && x.length == 0 && y.length == 0, "expected empty revert");
            }
        }
    }
}
