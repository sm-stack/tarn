// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {f1600} from "./ZKNOX_shake.sol";
import {hashToPointNIST} from "./ZKNOX_HashToPoint.sol";

// Gas probes for the upstream SHAKE implementation only. Return the full
// output so the harness can check it independently of the metering.
contract Measure {
    fallback(bytes calldata input) external returns (bytes memory) {
        if (input.length == 0) {
            uint64[25] memory st;
            uint256 g = gasleft();
            st = f1600(st);
            uint256 delta = g - gasleft();
            return abi.encode(delta, st);
        }
        bytes memory salt = input[:40];
        bytes memory message = input[40:];
        uint256 beforeHash = gasleft();
        uint256[] memory c = hashToPointNIST(salt, message);
        uint256 cost = beforeHash - gasleft();
        return abi.encode(cost, c);
    }
}
