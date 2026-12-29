// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// Base64 of Solady as a contract, for `make compare`.
import {Base64 as Lib} from "solady/utils/Base64.sol";

contract Codec {
    function encode(bytes memory data) external pure returns (string memory) {
        return Lib.encode(data);
    }

    function encode(bytes memory data, bool fileSafe) external pure returns (string memory) {
        return Lib.encode(data, fileSafe);
    }

    function encode(bytes memory data, bool fileSafe, bool noPadding) external pure returns (string memory) {
        return Lib.encode(data, fileSafe, noPadding);
    }

    function decode(string memory data) external pure returns (bytes memory) {
        return Lib.decode(data);
    }
}
