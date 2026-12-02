// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

import {LibBabyJubJub} from "src/auth/LibBabyJubJub.sol";

/// The library's check behind external functions, to compare the kernels with.
contract Key {
    function isValidPublicKey(uint256 x, uint256 y) external pure returns (bool) {
        return LibBabyJubJub.isValidPublicKey(x, y);
    }

    function requireValidPublicKey(uint256 x, uint256 y) external pure {
        require(LibBabyJubJub.isValidPublicKey(x, y));
    }
}
