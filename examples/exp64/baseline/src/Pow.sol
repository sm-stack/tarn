// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.34;

import "./Exp64x64.sol";

/// `Exp64x64.pow(uint128,uint128,uint128)` behind one external function:
/// the library compiled into the contract that calls it, which is how a
/// library of internal functions is used.
contract Pow {
    function pow(uint128 x, uint128 y, uint128 z) external pure returns (uint128) {
        return Exp64x64.pow(x, y, z);
    }
}

interface IPow {
    function pow(uint128 x, uint128 y, uint128 z) external pure returns (uint128);
}

/// The same function asked of the code at another address, where the EVM
/// comparison puts Adder's.
contract Asks {
    function pow(uint128 x, uint128 y, uint128 z) external pure returns (uint128) {
        return IPow(0x00000000000000000000000000000000000A11b5).pow(x, y, z);
    }
}
