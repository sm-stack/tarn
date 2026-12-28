// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// MerkleProofLib of Solady as a contract, for `make compare`. The library is
// fetched and is not part of this repository.
import {MerkleProofLib as Lib} from "solady/utils/MerkleProofLib.sol";

contract Merkle {
    function verify(bytes32[] memory proof, bytes32 root, bytes32 leaf) external pure returns (bool) {
        return Lib.verify(proof, root, leaf);
    }

    function verifyCalldata(bytes32[] calldata proof, bytes32 root, bytes32 leaf) external pure returns (bool) {
        return Lib.verifyCalldata(proof, root, leaf);
    }
}
