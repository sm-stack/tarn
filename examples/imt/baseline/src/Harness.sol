// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {InternalBinaryIMT, BinaryIMTData} from "./zk-kit/InternalBinaryIMT.sol";

/// What the code compiled from Lean answers to.
interface IVerify {
    function verify(
        uint256 root,
        uint256 depth,
        uint256 leaf,
        uint256[] calldata proofSiblings,
        uint8[] calldata proofPathIndices
    ) external view returns (bool);
}

/// zk-kit's `_verify` is internal and reads its tree's depth and root from
/// storage. `Library` is a contract that holds a tree and asks the library
/// as it is: a call first puts the root and the depth it is given where the
/// library reads them, so that one contract answers for any tree.
contract Library {
    BinaryIMTData internal tree;

    function verify(
        uint256 root,
        uint256 depth,
        uint256 leaf,
        uint256[] calldata proofSiblings,
        uint8[] calldata proofPathIndices
    ) external returns (bool) {
        tree.depth = depth;
        tree.root = root;
        return InternalBinaryIMT._verify(tree, leaf, proofSiblings, proofPathIndices);
    }
}

/// The same with no call of the library: what a call of `Library` pays
/// before the library's first line.
contract Entry {
    BinaryIMTData internal tree;

    function verify(uint256 root, uint256 depth, uint256 leaf, uint256[] calldata, uint8[] calldata)
        external
        returns (bool)
    {
        tree.depth = depth;
        tree.root = root;
        return leaf == root;
    }
}

/// The same contract asking the code compiled from Lean at another address
/// in the library's place, with the root and the depth it holds.
contract Asks {
    BinaryIMTData internal tree;

    function verify(
        uint256 root,
        uint256 depth,
        uint256 leaf,
        uint256[] calldata proofSiblings,
        uint8[] calldata proofPathIndices
    ) external returns (bool) {
        tree.depth = depth;
        tree.root = root;
        return IVerify(0x00000000000000000000000000000000000A11b5).verify(
            tree.root, tree.depth, leaf, proofSiblings, proofPathIndices
        );
    }
}
