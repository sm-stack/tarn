// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {KoalaBearExt4} from "./whir/KoalaBearExt4.sol";
import {KoalaBearExt5} from "./whir/KoalaBearExt5.sol";

/// sol-whir-p3's products of packed elements, each behind one external
/// function, for measuring them as they are.
contract Packed4 {
    function mul(uint256 a, uint256 b) external pure returns (uint256) {
        return KoalaBearExt4.mul(a, b);
    }
}

contract Packed5 {
    function mul(uint256 a, uint256 b) external pure returns (uint256) {
        return KoalaBearExt5.mul(a, b);
    }
}
