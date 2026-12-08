// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {IPoseidonT3, POSEIDON_T3, checkPoseidonT3} from "./IPoseidonT3.sol";

/// A contract that hashes two words with the code compiled from Lean, as a
/// user's would: when it is made it requires the code at the address to be
/// the code proved, and from then on it calls through the interface.
contract Pairs {
    constructor() {
        checkPoseidonT3();
    }

    function pair(uint256 left, uint256 right) external pure returns (uint256) {
        return IPoseidonT3(POSEIDON_T3).hash([left, right]);
    }
}
