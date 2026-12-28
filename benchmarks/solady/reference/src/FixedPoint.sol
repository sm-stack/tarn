// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// FixedPointMathLib of Solady, each function as a method of a contract, for
// `make compare`. The library is fetched and is not part of this repository.
import {FixedPointMathLib as Lib} from "solady/utils/FixedPointMathLib.sol";

contract FixedPoint {
    function mulWad(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.mulWad(x, y);
    }

    function mulWadUp(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.mulWadUp(x, y);
    }

    function divWad(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.divWad(x, y);
    }

    function divWadUp(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.divWadUp(x, y);
    }

    function fullMulDiv(uint256 x, uint256 y, uint256 d) external pure returns (uint256) {
        return Lib.fullMulDiv(x, y, d);
    }

    function fullMulDivUp(uint256 x, uint256 y, uint256 d) external pure returns (uint256) {
        return Lib.fullMulDivUp(x, y, d);
    }

    function sqrt(uint256 x) external pure returns (uint256) {
        return Lib.sqrt(x);
    }

    function cbrt(uint256 x) external pure returns (uint256) {
        return Lib.cbrt(x);
    }

    function expWad(int256 x) external pure returns (int256) {
        return Lib.expWad(x);
    }

    function lnWad(int256 x) external pure returns (int256) {
        return Lib.lnWad(x);
    }

    function rpow(uint256 x, uint256 y, uint256 b) external pure returns (uint256) {
        return Lib.rpow(x, y, b);
    }
}
