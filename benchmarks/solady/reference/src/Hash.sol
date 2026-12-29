// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// EfficientHashLib of Solady as a contract, for `make compare`. The library is
// fetched and is not part of this repository.
import {EfficientHashLib as Lib} from "solady/utils/EfficientHashLib.sol";

contract Hash {
    /// Argument `i`. With names for the arguments solc finds the stack too deep
    /// from fewer words on. For 13 and 14 it does so without the IR even with
    /// this, and `make reference` leaves the lines marked `IR` out of those builds.
    function _w(uint256 i) private pure returns (bytes32 x) {
        assembly {
            x := calldataload(add(4, shl(5, i)))
        }
    }

    function hash(bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0));
    }

    function hash(bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1));
    }

    function hash(bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2));
    }

    function hash(bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7), _w(8));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7), _w(8), _w(9));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7), _w(8), _w(9), _w(10));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) {
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7), _w(8), _w(9), _w(10), _w(11));
    }

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) { // IR
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7), _w(8), _w(9), _w(10), _w(11), _w(12)); // IR
    } // IR

    function hash(bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32, bytes32) external pure returns (bytes32) { // IR
        return Lib.hash(_w(0), _w(1), _w(2), _w(3), _w(4), _w(5), _w(6), _w(7), _w(8), _w(9), _w(10), _w(11), _w(12), _w(13)); // IR
    } // IR

    function hash(bytes32[] memory buffer) external pure returns (bytes32) {
        return Lib.hash(buffer);
    }

    function eq(bytes32 a, bytes memory b) external pure returns (bool) {
        return Lib.eq(a, b);
    }

    function eq(bytes memory a, bytes32 b) external pure returns (bool) {
        return Lib.eq(a, b);
    }

    function hash(bytes memory b, uint256 start, uint256 end) external pure returns (bytes32) {
        return Lib.hash(b, start, end);
    }

    function hash(bytes memory b, uint256 start) external pure returns (bytes32) {
        return Lib.hash(b, start);
    }

    function hash(bytes memory b) external pure returns (bytes32) {
        return Lib.hash(b);
    }

    function hashCalldata(bytes calldata b, uint256 start, uint256 end) external pure returns (bytes32) {
        return Lib.hashCalldata(b, start, end);
    }

    function hashCalldata(bytes calldata b, uint256 start) external pure returns (bytes32) {
        return Lib.hashCalldata(b, start);
    }

    function hashCalldata(bytes calldata b) external pure returns (bytes32) {
        return Lib.hashCalldata(b);
    }
}
