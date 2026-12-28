// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// LibBit of Solady, each function on words as a method of a contract, for
// `make compare`. The library is fetched and is not part of this repository.
import {LibBit as Lib} from "solady/utils/LibBit.sol";

contract Bit {
    function fls(uint256 x) external pure returns (uint256) {
        return Lib.fls(x);
    }

    function clz(uint256 x) external pure returns (uint256) {
        return Lib.clz(x);
    }

    function ffs(uint256 x) external pure returns (uint256) {
        return Lib.ffs(x);
    }

    function popCount(uint256 x) external pure returns (uint256) {
        return Lib.popCount(x);
    }

    function countZeroBytes(uint256 x) external pure returns (uint256) {
        return Lib.countZeroBytes(x);
    }

    function isPo2(uint256 x) external pure returns (bool) {
        return Lib.isPo2(x);
    }

    function reverseBits(uint256 x) external pure returns (uint256) {
        return Lib.reverseBits(x);
    }

    function reverseBytes(uint256 x) external pure returns (uint256) {
        return Lib.reverseBytes(x);
    }

    function commonBitPrefix(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.commonBitPrefix(x, y);
    }

    function commonNibblePrefix(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.commonNibblePrefix(x, y);
    }

    function commonBytePrefix(uint256 x, uint256 y) external pure returns (uint256) {
        return Lib.commonBytePrefix(x, y);
    }
}
