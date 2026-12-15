// SPDX-License-Identifier: MIT
pragma solidity ^0.8.25;

import {MLDSA44Verifier} from "../fireblocks/MLDSA44Verifier.sol";
import {AdderVerifier} from "../AdderVerifier.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function lastCallGas() external view returns (Gas memory);
    function etch(address target, bytes calldata code) external;
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function parseTomlBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function toString(uint256) external pure returns (string memory);
}

contract MlDsaTest {
    event log_named_uint(string key, uint256 value);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    uint256 constant KEY = 20544;
    uint256 constant SIG = 2420;
    uint256 constant HINT = 2336;
    MLDSA44Verifier fireblocks;
    AdderVerifier adder;
    address kernel;
    address helper;
    address seedKey;
    bytes message;
    bytes signature;

    function deploy(bytes memory init) internal returns (address target) {
        assembly ("memory-safe") {
            target := create(0, add(init, 32), mload(init))
        }
        require(target.code.length != 0 && target.code.length <= 24576, "deployment");
    }

    function deployCode(bytes memory runtime) internal returns (address target) {
        target = deploy(abi.encodePacked(hex"61", uint16(runtime.length), hex"80600a5f395ff3", runtime));
        require(target.codehash == keccak256(runtime), "runtime mismatch");
    }

    function split(bytes calldata data) external returns (address, bytes memory, bytes memory) {
        address pk = deployCode(bytes.concat(hex"00", data[:KEY]));
        return (pk, data[KEY + SIG:], data[KEY:KEY + SIG]);
    }

    function readHex(string memory path) internal view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.readFile(path)));
    }

    function setUp() public {
        helper = deployCode(readHex("fireblocks/f1600_170.hex"));
        fireblocks = new MLDSA44Verifier(helper);
        kernel = deploy(readHex(".adder/out/mldsa.creation.hex"));
        require(kernel.codehash == keccak256(readHex(".adder/out/mldsa.hex")), "wrong kernel");
        adder = new AdderVerifier(kernel);
        (seedKey, message, signature) = this.split(vm.readFileBinary("test/vectors/seed.bin"));
    }

    function parity(address pk, bytes memory msg_, bytes memory sig, bool expected) internal view {
        require(fireblocks.verify(pk, msg_, sig) == expected, "Fireblocks verdict");
        require(adder.verify(pk, msg_, sig) == expected, "Adder verdict");
    }

    function check(bytes memory data, bool expected) internal {
        (address pk, bytes memory msg_, bytes memory sig) = this.split(data);
        parity(pk, msg_, sig, expected);
    }

    function testSeedGas() public {
        // Touch both sets of accounts symmetrically. Forge gas reporting
        // can reset warmth. lastCallGas includes nested calls and excludes
        // caller-side ABI encoding, transaction base gas and calldata gas.
        address pk = seedKey;
        bytes memory sig = signature;
        bytes memory msg_ = message;
        emit log_named_uint("Key bytes", pk.code.length);
        emit log_named_uint("Fireblocks helper bytes", helper.code.length);
        emit log_named_uint("Fireblocks verifier bytes", address(fireblocks).code.length);
        emit log_named_uint("Adder kernel bytes", kernel.code.length);
        emit log_named_uint("Adder adapter bytes", address(adder).code.length);
        require(fireblocks.verify(pk, msg_, sig), "Fireblocks seed");
        emit log_named_uint("Fireblocks execution gas", vm.lastCallGas().gasTotalUsed);
        require(adder.verify(pk, msg_, sig), "Adder seed");
        emit log_named_uint("Adder execution gas including adapter", vm.lastCallGas().gasTotalUsed);
        bytes memory raw = vm.readFileBinary("test/vectors/seed.bin");
        (bool ok, bytes memory result) = kernel.staticcall(raw);
        require(ok && abi.decode(result, (bool)), "raw seed");
        emit log_named_uint("Adder kernel execution gas", vm.lastCallGas().gasTotalUsed);
    }

    function testManifestKats() public {
        string memory manifest = vm.readFile("Adder.toml");
        check(abi.encodePacked(vm.parseTomlBytes32Array(manifest, ".test[0].args")), true);
        check(abi.encodePacked(vm.parseTomlBytes32Array(manifest, ".test[1].args")), true);
    }

    function testAcvpSigGen() public {
        string[8] memory names =
            ["sigGen-5", "sigGen-8", "sigGen-189", "tr1-6", "tr1-13", "tr1-45", "tr1-362", "tr1-403"];
        for (uint256 i; i < names.length; ++i) {
            check(vm.readFileBinary(string.concat("test/vectors/", names[i], ".bin")), true);
        }
    }

    // The same well-formed signature reaches the final comparison for
    // both wrong messages. The second length needs one extra SHAKE block.
    function messageGas(uint256 n) internal view returns (uint256 baseline, uint256 candidate) {
        bytes memory m = new bytes(n);
        bytes memory sig = signature;
        require(!fireblocks.verify(seedKey, m, sig));
        baseline = vm.lastCallGas().gasTotalUsed;
        require(!adder.verify(seedKey, m, sig));
        candidate = vm.lastCallGas().gasTotalUsed;
    }

    function testShakePadding() public {
        uint256[4] memory lengths = [uint256(0), 69, 70, 71];
        for (uint256 i; i < lengths.length; ++i) {
            uint256 n = lengths[i];
            bytes memory sig = vm.readFileBinary(string.concat("test/vectors/zero-", vm.toString(n), ".sig"));
            parity(seedKey, new bytes(n), sig, true);
            parity(seedKey, new bytes(n + 1), sig, false);
        }
        (uint256 f1, uint256 a1) = messageGas(69);
        (uint256 f2, uint256 a2) = messageGas(70);
        emit log_named_uint("Fireblocks extra message block", f2 - f1);
        emit log_named_uint("Adder extra message block", a2 - a1);
    }

    // Confirm a decode guard fired. A final digest mismatch also rejects
    // the mutation, but would return a zero word from the raw kernel.
    function malformed(bytes memory sig) internal view {
        parity(seedKey, message, sig, false);
        bytes memory blob = seedKey.code;
        bytes memory raw = new bytes(KEY);
        assembly ("memory-safe") {
            mcopy(add(raw, 32), add(blob, 33), KEY)
        }
        (bool ok,) = kernel.staticcall(bytes.concat(raw, sig, message));
        require(!ok, "missed decode guard");
    }

    function testChangedChallenge() public view {
        bytes memory sig = signature;
        sig[0] ^= 0x01;
        parity(seedKey, message, sig, false);
    }

    function testBadHints() public view {
        bytes memory sig = signature;
        sig[HINT + 80] = 0x51;
        malformed(sig);
        sig = signature;
        require(uint8(sig[HINT + 80]) >= 2);
        sig[HINT + 1] = sig[HINT];
        malformed(sig);
        sig = signature;
        sig[HINT + 81] = 0;
        malformed(sig);
        sig = signature;
        require(uint8(sig[SIG - 1]) < 80);
        sig[HINT + 79] = 0x01;
        malformed(sig);
    }

    // Replace just one 18-bit little-endian coefficient in the seed.
    function normBoundary(uint256 index, uint256 v) internal view {
        bytes memory sig = signature;
        uint256 offset = 32 + (18 * index) / 8;
        uint256 shift = (18 * index) % 8;
        uint256 mask = 0x3ffff << shift;
        for (uint256 i; i < 3; ++i) {
            sig[offset + i] =
                (sig[offset + i] & ~bytes1(uint8(mask >> (8 * i)))) | bytes1(uint8((v << shift) >> (8 * i)));
        }
        malformed(sig);
    }

    function testStrictNorm() public view {
        // Exercise both halves of both window alignments in every row.
        // v = beta and 2 * gamma1 - beta give z = ±(gamma1 - beta).
        for (uint256 row; row < 4; ++row) {
            for (uint256 i; i < 4; ++i) {
                normBoundary(row * 256 + i, 78);
                normBoundary(row * 256 + i, 262144 - 78);
            }
        }
    }

    function testChangedMessage() public view {
        bytes memory other = message;
        other[1] ^= 0x80;
        parity(seedKey, other, signature, false);
    }

    function testOtherRegisteredKey() public {
        (address other,,) = this.split(vm.readFileBinary("test/vectors/tr1-6.bin"));
        parity(other, message, signature, false);
    }

    function testLengthsAndKernelPin() public {
        parity(address(0), message, signature, false);
        parity(seedKey, message, new bytes(SIG - 1), false);
        parity(seedKey, message, bytes.concat(signature, hex"00"), false);

        // A replacement kernel returning true must fail the adapter's pin.
        vm.etch(kernel, hex"60015f5260205ff3");
        (bool ok,) = address(adder).staticcall(abi.encodeCall(adder.verify, (seedKey, message, signature)));
        require(!ok, "missed kernel substitution");
    }

    // Shard the large corpus to keep key deployment and memory expansion
    // within Foundry's per-test limit. Only the two verifier calls are timed.
    function runCorpus(bytes calldata data, uint256 count, bool expected) external {
        uint256 baseline;
        uint256 candidate;
        uint256 wins;
        uint256 offset;
        for (uint256 i; i < count; ++i) {
            uint256 length = uint16(bytes2(data[offset:offset + 2]));
            offset += 2;
            (address pk, bytes memory msg_, bytes memory sig) = this.split(data[offset:offset + length]);
            offset += length;
            require(fireblocks.verify(pk, msg_, sig) == expected, "Fireblocks corpus");
            uint256 f = vm.lastCallGas().gasTotalUsed;
            require(adder.verify(pk, msg_, sig) == expected, "Adder corpus");
            uint256 a = vm.lastCallGas().gasTotalUsed;
            baseline += f;
            candidate += a;
            if (a < f) ++wins;
        }
        require(offset == data.length, "trailing data");
        if (expected) {
            emit log_named_uint("Fireblocks 25 KATs", baseline);
            emit log_named_uint("Adder 25 KATs including adapter", candidate);
            emit log_named_uint("KATs cheaper with Adder", wins);
        }
    }

    function corpus(uint256 start) internal {
        this.runCorpus(vm.readFileBinary(string.concat("test/vectors/kat", vm.toString(start), ".bin")), 25, true);
    }

    function testCorpus00() public {
        corpus(0);
    }

    function testCorpus25() public {
        corpus(25);
    }

    function testCorpus50() public {
        corpus(50);
    }

    function testCorpus75() public {
        corpus(75);
    }

    function testAcvpSigVer() public {
        this.runCorpus(vm.readFileBinary("test/vectors/sigVer.bin"), 15, false);
    }
}
