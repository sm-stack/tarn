// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// The SHA2-256 helpers of EfficientHashLib of Solady as contracts, for
// `make compare`. The library is fetched and is not part of this repository.
import {EfficientHashLib as Lib} from "solady/utils/EfficientHashLib.sol";

/// With those that read the calldata, which cost less.
contract Sha {
    function sha2(bytes32 b) external view returns (bytes32) {
        return Lib.sha2(b);
    }

    function sha2(bytes calldata b, uint256 start, uint256 end) external view returns (bytes32) {
        return Lib.sha2Calldata(b, start, end);
    }

    function sha2(bytes calldata b, uint256 start) external view returns (bytes32) {
        return Lib.sha2Calldata(b, start);
    }

    function sha2(bytes calldata b) external view returns (bytes32) {
        return Lib.sha2Calldata(b);
    }
}

/// With those that read the memory.
contract ShaMemory {
    function sha2(bytes32 b) external view returns (bytes32) {
        return Lib.sha2(b);
    }

    function sha2(bytes memory b, uint256 start, uint256 end) external view returns (bytes32) {
        return Lib.sha2(b, start, end);
    }

    function sha2(bytes memory b, uint256 start) external view returns (bytes32) {
        return Lib.sha2(b, start);
    }

    function sha2(bytes memory b) external view returns (bytes32) {
        return Lib.sha2(b);
    }
}
