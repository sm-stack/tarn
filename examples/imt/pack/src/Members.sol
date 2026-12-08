// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {IImtVerify, IMT_VERIFY, checkImtVerify} from "./IImtVerify.sol";

/// A contract that holds a tree's root and depth, as a user's would, and
/// asks the code compiled from Lean whether a leaf is in the tree: when it
/// is made it requires the code at the address to be the code proved.
contract Members {
    uint256 public root;
    uint256 public depth;

    constructor(uint256 root_, uint256 depth_) {
        checkImtVerify();
        root = root_;
        depth = depth_;
    }

    function has(uint256 leaf, uint256[] calldata siblings, uint8[] calldata indices) external view returns (bool) {
        return IImtVerify(IMT_VERIFY).verify(root, depth, leaf, siblings, indices);
    }
}
