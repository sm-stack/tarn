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

/// A path by the place of its leaf, as a verifier that draws its queries
/// walks it: at each level the lowest bit of the index says which side the
/// node is on. Written here: neither library has it.
contract Indexed {
    function verifyAt(bytes32[] calldata proof, bytes32 root, bytes32 leaf, uint256 index) external pure returns (bool) {
        bytes32 node = leaf;
        for (uint256 i = 0; i < proof.length; i++) {
            node = index & 1 == 0 ? Hashes.efficientKeccak256(node, proof[i]) : Hashes.efficientKeccak256(proof[i], node);
            index >>= 1;
        }
        return node == root;
    }

    function stepAt(bytes32 node, bytes32 sibling, uint256 index) external pure returns (bytes32) {
        return index & 1 == 0 ? Hashes.efficientKeccak256(node, sibling) : Hashes.efficientKeccak256(sibling, node);
    }
}
