// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// LibSort of Solady as a contract, for `make compare`. The library is fetched
// and is not part of this repository. What it changes in place is returned.
import {LibSort as Lib} from "solady/utils/LibSort.sol";

contract Sort {
    function isSorted(uint256[] memory a) external pure returns (bool) {
        return Lib.isSorted(a);
    }

    function isSortedAndUniquified(uint256[] memory a) external pure returns (bool) {
        return Lib.isSortedAndUniquified(a);
    }

    function searchSorted(uint256[] memory a, uint256 needle) external pure returns (bool, uint256) {
        return Lib.searchSorted(a, needle);
    }

    function inSorted(uint256[] memory a, uint256 needle) external pure returns (bool) {
        return Lib.inSorted(a, needle);
    }

    function reverse(uint256[] memory a) external pure returns (uint256[] memory) {
        Lib.reverse(a);
        return a;
    }

    function uniquifySorted(uint256[] memory a) external pure returns (uint256[] memory) {
        Lib.uniquifySorted(a);
        return a;
    }

    function difference(uint256[] memory a, uint256[] memory b) external pure returns (uint256[] memory) {
        return Lib.difference(a, b);
    }

    function intersection(uint256[] memory a, uint256[] memory b) external pure returns (uint256[] memory) {
        return Lib.intersection(a, b);
    }

    function union(uint256[] memory a, uint256[] memory b) external pure returns (uint256[] memory) {
        return Lib.union(a, b);
    }

    function insertionSort(uint256[] memory a) external pure returns (uint256[] memory) {
        Lib.insertionSort(a);
        return a;
    }

    function sort(uint256[] memory a) external pure returns (uint256[] memory) {
        Lib.sort(a);
        return a;
    }

    function hasDuplicate(uint256[] memory a) external pure returns (bool) {
        return Lib.hasDuplicate(a);
    }

    function copy(uint256[] memory a) external pure returns (uint256[] memory) {
        return Lib.copy(a);
    }
}
