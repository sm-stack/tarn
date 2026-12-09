// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.34;

import {IExp64Pow, EXP64_POW, checkExp64Pow} from "./IExp64Pow.sol";
import "./Exp64x64.sol";

/// Calls the code compiled from Lean through its interface, after checking
/// the code at its address once.
contract AsksCompiled {
    constructor() {
        checkExp64Pow();
    }

    function pow(uint128 x, uint128 y, uint128 z) external pure returns (uint128) {
        return IExp64Pow(EXP64_POW).pow(x, y, z);
    }
}

/// The library itself, compiled into the contract (`make pack` copies its
/// two files here from `baseline/src`).
contract AsksLibrary {
    function pow(uint128 x, uint128 y, uint128 z) external pure returns (uint128) {
        return Exp64x64.pow(x, y, z);
    }
}
