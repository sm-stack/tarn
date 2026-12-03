// SPDX-License-Identifier: MIT
pragma solidity >=0.7.0;

import "./PoseidonT3.sol";
import "./PoseidonT4.sol";

/// A contract that hashes as protocols do: through the library, linked at
/// the address `foundry.toml` gives it. The EVM comparison puts Adder's
/// bytecode at that address.
contract Caller3 {
    function hash(uint256[2] memory inputs) external pure returns (uint256) {
        return PoseidonT3.hash(inputs);
    }
}

contract Caller4 {
    function hash(uint256[3] memory inputs) external pure returns (uint256) {
        return PoseidonT4.hash(inputs);
    }
}
