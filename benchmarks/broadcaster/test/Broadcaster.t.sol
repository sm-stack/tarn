// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

import {BroadcasterDeploy} from "../.adder/out/BroadcasterDeploy.sol";
import {IBroadcaster} from "../.adder/out/IBroadcaster.sol";

interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
    }

    function readFile(string calldata path) external view returns (string memory);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
    function parseJsonAddress(string calldata json, string calldata key) external pure returns (address);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonBytesArray(string calldata json, string calldata key) external pure returns (bytes[] memory);
    function lastCallGas() external view returns (Gas memory);
}

contract BroadcasterTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 value);

    address immutable target;

    constructor() {
        target = address(BroadcasterDeploy.deploy());
        require(target.code.length > 0 && target.code.length <= 24576);
    }

    // Each RPC proof is an RLP list of byte strings containing encoded trie nodes.
    // The fixture has no single-byte strings and all lengths fit in two bytes.
    function prefix(uint8 tag, uint256 size) internal pure returns (bytes memory) {
        require(size > 1 && size <= type(uint16).max);
        if (size <= 55) return abi.encodePacked(tag + uint8(size));
        if (size <= 255) return abi.encodePacked(tag + 56, uint8(size));
        return abi.encodePacked(tag + 57, uint16(size));
    }

    function encodeProof(bytes[] memory nodes) internal pure returns (bytes memory) {
        bytes memory payload;
        for (uint256 i; i < nodes.length; ++i) {
            payload = bytes.concat(payload, prefix(0x80, nodes[i].length), nodes[i]);
        }
        return bytes.concat(prefix(0xc0, payload.length), payload);
    }

    function proof(string memory path) internal view returns (bytes memory) {
        string memory json = vm.readFile("mainnet.json");
        return abi.encodeCall(
            IBroadcaster.getSlotFromBlockHeader,
            (
                vm.parseJsonBytes32(json, ".hash"),
                vm.parseJsonBytes(json, ".header"),
                vm.parseJsonAddress(json, ".address"),
                vm.parseJsonUint(json, string.concat(path, ".key")),
                encodeProof(vm.parseJsonBytesArray(json, ".accountProof")),
                encodeProof(vm.parseJsonBytesArray(json, string.concat(path, ".proof")))
            )
        );
    }

    function testMainnetSlot2() public {
        (bool ok, bytes memory result) = target.staticcall(proof(".storageProof[0]"));
        require(ok && result.length == 32 && abi.decode(result, (uint256)) == 18);
        emit log_named_uint("Verifier execution gas", vm.lastCallGas().gasTotalUsed);
    }

    function testMainnetSlot5() public view {
        (bool ok, bytes memory result) = target.staticcall(proof(".storageProof[1]"));
        require(ok && result.length == 32 && abi.decode(result, (uint256)) == 0);
    }

    function testWrongHeader() public view {
        bytes memory data = proof(".storageProof[0]");
        data[4] ^= 0x01;
        (bool ok, bytes memory reason) = target.staticcall(data);
        require(!ok && bytes4(reason) == IBroadcaster.WrongHeader.selector);
    }
}
