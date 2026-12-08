// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The hasher's interface, as circomlibjs's generator gives its ABI.
interface IHasher {
    function MiMCSponge(uint256 xL_in, uint256 xR_in, uint256 k) external pure returns (uint256 xL, uint256 xR);
}

/// A contract that hashes as protocols do: by a call of the hasher at
/// another address. The EVM comparison puts the generator's code at the
/// one address and Adder's at the other.
contract AsksGenerated {
    function MiMCSponge(uint256 xL_in, uint256 xR_in, uint256 k) external pure returns (uint256 xL, uint256 xR) {
        return IHasher(0x00000000000000000000000000000000000B1B00).MiMCSponge(xL_in, xR_in, k);
    }
}

contract AsksCompiled {
    function MiMCSponge(uint256 xL_in, uint256 xR_in, uint256 k) external pure returns (uint256 xL, uint256 xR) {
        return IHasher(0x00000000000000000000000000000000000A11b5).MiMCSponge(xL_in, xR_in, k);
    }
}
