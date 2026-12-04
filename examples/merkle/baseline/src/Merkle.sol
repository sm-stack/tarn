// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

import {MerkleProofLib} from "./solady/MerkleProofLib.sol";
import {MerkleProof} from "./openzeppelin/MerkleProof.sol";
import {Hashes} from "./openzeppelin/Hashes.sol";

/// Solady's check of a Merkle path in calldata, behind the call the kernels
/// answer.
contract Solady {
    function verify(bytes32[] calldata proof, bytes32 root, bytes32 leaf) external pure returns (bool) {
        return MerkleProofLib.verifyCalldata(proof, root, leaf);
    }
}

/// OpenZeppelin's, behind the same call.
contract OpenZeppelin {
    function verify(bytes32[] calldata proof, bytes32 root, bytes32 leaf) external pure returns (bool) {
        return MerkleProof.verifyCalldata(proof, root, leaf);
    }
}

/// One step of a path: the hash of two words, the smaller first.
contract Pair {
    function pair(bytes32 a, bytes32 b) external pure returns (bytes32) {
        return Hashes.commutativeKeccak256(a, b);
    }
}
