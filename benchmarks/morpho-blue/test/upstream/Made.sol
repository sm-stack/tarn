// SPDX-License-Identifier: GPL-2.0-or-later
pragma solidity ^0.8.20;

// What `make suite` puts into its copy of the original's own tests: Morpho is
// made of the bytes in the file that the environment names, in place of `new
// Morpho(owner)`.
interface Cheats {
    function envString(string calldata) external view returns (string memory);
    function readFile(string calldata) external view returns (string memory);
    function parseBytes(string calldata) external pure returns (bytes memory);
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
}
