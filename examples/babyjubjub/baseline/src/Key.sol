// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

import {LibBabyJubJub} from "src/auth/LibBabyJubJub.sol";

/// The library's check behind an external function, to compare the `key`
/// kernel with.
contract Key {
    function isValidPublicKey(uint256 x, uint256 y) external pure returns (bool) {
        return LibBabyJubJub.isValidPublicKey(x, y);
    }
}
