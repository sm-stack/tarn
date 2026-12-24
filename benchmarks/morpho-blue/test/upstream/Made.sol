// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// What `make suite` puts into its copy of the original's own tests: Morpho is
// made of the bytes in the file that the environment names, in place of `new
// Morpho(owner)`, and storage is read by the cheat code, in place of
// `extSloads`.
interface Cheats {
    function envString(string calldata) external view returns (string memory);
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
    function load(address, bytes32) external view returns (bytes32);
}

library Made {
    Cheats constant vm = Cheats(address(uint160(uint256(keccak256("hevm cheat code")))));

    function morpho(address owner) internal returns (address at) {
        bytes memory code = vm.parseBytes(string.concat("0x", vm.readFile(vm.envString("CREATION"))));
        code = bytes.concat(code, abi.encode(owner));
        assembly {
            at := create(0, add(code, 32), mload(code))
            if iszero(at) {
                returndatacopy(0, 0, returndatasize())
                revert(0, returndatasize())
            }
        }
    }

    function load(address at, bytes32[] memory slots) internal view returns (bytes32[] memory words) {
        words = new bytes32[](slots.length);
        for (uint256 i; i < slots.length; ++i) words[i] = vm.load(at, slots[i]);
    }
}
