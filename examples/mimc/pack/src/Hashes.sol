// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {IMimcSponge, MIMC_SPONGE, checkMimcSponge} from "./IMimcSponge.sol";

/// A contract that hashes with the code compiled from Lean, as a user's
/// would: when it is made it requires the code at the address to be the
/// code proved, and from then on it calls through the interface.
contract Hashes {
    constructor() {
        checkMimcSponge();
    }

    function sponge(uint256 xL, uint256 xR, uint256 k) external pure returns (uint256, uint256) {
        return IMimcSponge(MIMC_SPONGE).MiMCSponge(xL, xR, k);
    }
}
