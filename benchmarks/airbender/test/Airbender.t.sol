// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {AirbenderAdapter} from "../adapter/AirbenderAdapter.sol";
import {Pins} from "../adapter/Pins.sol";
import {Registry, RefusingRegistry} from "./Registry.sol";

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
    function parseJsonBytes(string calldata, string calldata) external pure returns (bytes memory);
    function parseJsonString(string calldata, string calldata) external pure returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function parseAddress(string calldata) external pure returns (address);
    function keyExistsJson(string calldata, string calldata) external view returns (bool);
    function toString(uint256) external pure returns (string memory);
    function lastCallGas() external view returns (Gas memory);
    function etch(address, bytes calldata) external;
    function cool(address) external;
}

contract AirbenderTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant PROXY = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    bytes32 constant SETUP_HASH = 0x0e6b2c3178d3cbbefec96074e4ad3a4092c58dde7baa8e3ded4cc29b04012bf6;

    event log_named_uint(string key, uint256 value);
    address setup;
    address published;
    address wrapped;
    address[] satellites;
    Registry registry;
    Registry referenceRegistry;

    function create(bytes memory init) internal returns (address deployed) {
        assembly ("memory-safe") {
            deployed := create(0, add(init, 32), mload(init))
        }
        require(deployed.code.length != 0 && deployed.code.length <= 24576, "deployment failed");
    }

    function baseline(uint32 pc, address reporterRegistry) internal returns (address) {
        bytes memory init = vm.parseJsonBytes(vm.readFile("fixtures/verifier.json"), ".creation_code");
        require(keccak256(init) == 0xc5c184d1ff651cb9947f96ea465f65fa97dbea9c9a816428b98cf482db0b5d62);
        return create(bytes.concat(init, abi.encode(reporterRegistry, setup, SETUP_HASH, pc)));
    }

    function install(string memory name, address expected) internal {
        string memory path = string.concat(".adder/out/", name);
        bytes memory init = vm.parseBytes(string.concat("0x", vm.readFile(string.concat(path, ".creation.hex"))));
        (bool ok, bytes memory ret) = PROXY.call(bytes.concat(bytes32(0), init));
        require(ok && keccak256(ret) == keccak256(abi.encodePacked(expected)), "wrong CREATE2 address");
        bytes memory runtime = vm.parseBytes(string.concat("0x", vm.readFile(string.concat(path, ".hex"))));
        require(expected.codehash == keccak256(runtime) && runtime.length <= 24576);
    }

    function setUp() public {
        registry = new Registry();
        referenceRegistry = new Registry();
        setup = create(vm.parseJsonBytes(vm.readFile("fixtures/setup.json"), ".contract.initcode"));
        require(setup.codehash == SETUP_HASH);
        published = baseline(278032, address(referenceRegistry));
        bytes memory proxy =
            hex"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3";
        if (PROXY.code.length == 0) vm.etch(PROXY, proxy);
        require(PROXY.codehash == keccak256(proxy));
        string memory bundle = vm.readFile(".adder/out/bundle.json");
        for (uint256 i;; ++i) {
            string memory key = string.concat(".satellites[", vm.toString(i), "]");
            if (!vm.keyExistsJson(bundle, key)) break;
            string memory raw = vm.parseJsonString(bundle, string.concat(key, ".address"));
            satellites.push(vm.parseAddress(string.concat("0x", raw)));
        }
        for (uint256 i = satellites.length; i > 0;) {
            --i;
            install(string.concat("sat_", vm.toString(i)), satellites[i]);
        }
        install("airbender", Pins.MAIN);
        wrapped = address(new AirbenderAdapter(registry));
    }

    function packet() internal view returns (bytes memory data) {
        data = vm.readFileBinary("fixtures/proof.bin");
        require(sha256(data) == 0xbb57e38a5f282cbb64fba1c035b4a7aef73e98110f1b5a07a9903a41ebb53ce1);
    }

    function accept(address target, string memory label) internal returns (bytes memory) {
        bytes memory data = packet();
        for (uint256 i; i < satellites.length; ++i) vm.cool(satellites[i]);
        vm.cool(Pins.MAIN);
        vm.cool(setup);
        vm.cool(address(registry));
        vm.cool(address(referenceRegistry));
        (bool ok, bytes memory out) = target.call(data);
        uint256 gas = vm.lastCallGas().gasTotalUsed;
        require(ok && out.length == 64 && keccak256(out) == keccak256(vm.readFileBinary("fixtures/mark.bin")));
        emit log_named_uint(label, gas);
        return out;
    }

    function checkMark(Registry r, address who, bytes memory out) internal view {
        require(r.count() == 1 && r.reporter() == who);
        require(keccak256(abi.encode(r.publicInput(), r.auxInput())) == keccak256(out));
        require(r.verified(keccak256(bytes.concat(abi.encode(who), out))));
    }

    // Run each first mark in its own transaction. Every path compares
    // all 64 bytes with the same upstream statement fixture in accept().
    function testCanonicalPublished() public {
        bytes memory expected = accept(published, "Published with registry");
        checkMark(referenceRegistry, published, expected);
    }

    function testCanonicalRaw() public {
        accept(Pins.MAIN, "Adder raw");
        require(registry.count() == 0);
    }

    function testCanonicalWrapped() public {
        bytes memory actual = accept(wrapped, "Adder with registry");
        checkMark(registry, wrapped, actual);
    }

    function rejects(address target, bytes memory data) internal {
        (bool ok, bytes memory result) = target.call(data);
        require(!ok && result.length == 0, "expected empty revert");
    }

    function rejectBoth(bytes memory data) internal {
        rejects(published, data);
        rejects(Pins.MAIN, data);
        rejects(wrapped, data);
        require(registry.count() == 0 && referenceRegistry.count() == 0);
    }

    function flip(uint256 offset) internal {
        bytes memory data = packet();
        data[offset] ^= 0x01;
        rejectBoth(data);
    }

    // Byte offsets follow upstream single_tx_calldata_fields.json.
    function testMilestones() public { flip(117); }
    function testCompressionCount() public { flip(112); }
    function testRecursionDepth() public { flip(105); }
    function testSecondCounter() public { flip(109); }
    function testRegister() public { flip(40); }
    function testChainHash() public { flip(72); }
    function testTimestampPadding() public { flip(284); }
    function testMemoryCap() public { flip(285); }
    function testInitialNonce() public { flip(685); }
    function testGkrOutput() public { flip(693); }
    function testFactoredRound() public { flip(1309); }
    function testRunPadding() public { flip(1369); }
    function testReductionLine() public { flip(1371); }
    function testLayer4Evaluation() public { flip(15225); }
    function testLayer3Evaluation() public { flip(16087); }
    function testLayer2Evaluation() public { flip(17041); }
    function testLayer1Evaluation() public { flip(18118); }
    function testBaseColumn() public { flip(19933); }
    function testBatchNonce() public { flip(21563); }
    function testFoldPolynomial() public { flip(21571); }
    function testFoldNonce() public { flip(21602); }
    function testCap() public { flip(21610); }
    function testOodNonce() public { flip(22010); }
    function testOodValue() public { flip(22018); }
    function testQueryNonce() public { flip(22034); }
    function testMemoryLeaf() public { flip(22042); }
    function testMemoryPath() public { flip(22411); }
    function testSetupLeaf() public { flip(23086); }
    function testSetupPath() public { flip(23148); }
    function testRound1Leaf() public { flip(57405); }
    function testRound1Path() public { flip(57651); }
    function testRound2Sumcheck() public { flip(73500); }
    function testRound2Leaf() public { flip(74105); }
    function testRound2Path() public { flip(74597); }
    function testRound3Leaf() public { flip(89986); }
    function testRound3Path() public { flip(90478); }
    function testMonomials() public { flip(101445); }
    function testFinalNonce() public { flip(102429); }
    function testFinalLeaf() public { flip(102437); }
    function testLastSibling() public { flip(109267); }

    function testNoncanonical() public {
        bytes memory data = packet();
        data[693] = 0xff;
        rejectBoth(data);
    }

    function testSwappedPaths() public {
        bytes memory data = packet();
        for (uint256 i; i < 550; ++i) {
            (data[22411+i], data[23148+i]) = (data[23148+i], data[22411+i]);
        }
        rejectBoth(data);
    }

    function testLengths() public {
        bytes memory data = packet();
        rejectBoth(bytes.concat(data, hex"00"));
        rejectBoth(bytes.concat(data, bytes12(0)));
        assembly ("memory-safe") { mstore(data, sub(mload(data), 1)) }
        rejectBoth(data);
        assembly ("memory-safe") { mstore(data, 21571) }
        rejectBoth(data);
        rejectBoth("");
    }

    // Locate the literals by content, independent of the selected split.
    // For the frontier change one byte in every node so a query must see it.
    function changeLiteral(bytes memory literal, uint256 entries) internal {
        bytes32 mask = bytes32(type(uint256).max << (8 * (32 - literal.length)));
        bool found;
        for (uint256 k; k <= satellites.length; ++k) {
            address target = k == 0 ? Pins.MAIN : satellites[k-1];
            // Leave room for the final unaligned word load.
            bytes memory code = bytes.concat(target.code, bytes32(0));
            uint256 length = code.length - 32;
            bool dirty;
            for (uint256 i; i + literal.length <= length; ++i) {
                bytes32 candidate;
                assembly ("memory-safe") { candidate := mload(add(add(code, 32), i)) }
                if ((candidate & mask) != bytes32(literal)) continue;
                for (uint256 j; j < entries; ++j) {
                    code[i + 32*j + literal.length-1] ^= 0x01;
                }
                dirty = true;
            }
            if (dirty) {
                assembly ("memory-safe") { mstore(code, length) }
                vm.etch(target, code);
                found = true;
            }
        }
        require(found, "missing embedded literal");
        rejects(Pins.MAIN, packet());
        rejects(wrapped, packet());
        require(registry.count() == 0);
    }

    function testWrongFinalPc() public {
        rejects(baseline(278033, address(referenceRegistry)), packet());
        changeLiteral(hex"62043e10", 1); // PUSH3 278032 in both PC checks
    }

    function setupWord(uint256 offset) internal view returns (bytes32 word) {
        address source = setup;
        assembly ("memory-safe") {
            extcodecopy(source, 0, offset, 32)
            word := mload(0)
        }
    }

    function testFrontierRom() public {
        changeLiteral(abi.encodePacked(bytes25(setupWord(1))), 512);
    }

    function testCapRom() public {
        changeLiteral(abi.encodePacked(setupWord(12801)), 1);
    }

    function testTermRom() public {
        changeLiteral(abi.encodePacked(setupWord(13313)), 1);
    }

    function corrupt(address target, uint256 offset) internal {
        bytes memory code = target.code;
        code[offset] ^= 0x01;
        vm.etch(target, code);
    }

    function testSetupReplacement() public {
        corrupt(setup, 1);
        rejects(published, packet());
        corrupt(setup, 1);
        corrupt(setup, 12801);
        rejects(published, packet());
        corrupt(setup, 12801);
        corrupt(setup, 13313);
        rejects(published, packet());
    }

    function rejectAdapterDeployment() internal {
        try new AirbenderAdapter(registry) {
            revert("accepted changed code");
        } catch (bytes memory reason) {
            require(reason.length == 0);
        }
    }

    function testRuntimePins() public {
        bytes memory data = packet();
        for (uint256 i; i < satellites.length; ++i) {
            corrupt(satellites[i], satellites[i].code.length-1);
            rejects(wrapped, data);
            rejectAdapterDeployment();
            corrupt(satellites[i], satellites[i].code.length-1);
        }
        corrupt(Pins.MAIN, 1);
        rejectAdapterDeployment();
        rejects(wrapped, data);
        require(registry.count() == 0);
    }

    function testRegistryRejection() public {
        RefusingRegistry refusing = new RefusingRegistry();
        address target = address(new AirbenderAdapter(refusing));
        address original = baseline(278032, address(refusing));
        bytes memory data = packet();
        (bool ok, bytes memory reason) = original.call(data);
        require(!ok && keccak256(reason) == keccak256(abi.encodeWithSignature("Error(string)", "refused")));
        (bool accepted, bytes memory actual) = target.call(data);
        require(!accepted && keccak256(actual) == keccak256(reason));
    }

    function testNonzeroValue() public {
        bytes memory data = packet();
        require(address(this).balance > 0);
        address[3] memory targets = [published, Pins.MAIN, wrapped];
        for (uint256 i; i < targets.length; ++i) {
            (bool ok, bytes memory reason) = targets[i].call{value: 1}(data);
            require(!ok && reason.length == 0);
        }
        require(registry.count() == 0 && referenceRegistry.count() == 0);
    }
}
