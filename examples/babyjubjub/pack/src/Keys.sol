// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {IBabyJubJub, BABY_JUB_JUB, checkBabyJubJub} from "./IBabyJubJub.sol";

/// A contract that asks the code compiled from Lean about a public key, as
/// a user's would: when it is made it requires the code at the address to
/// be the code proved, and from then on it calls through the interface,
/// each function under its own selector.
contract Keys {
    constructor() {
        checkBabyJubJub();
    }

    function usable(uint256 x, uint256 y) external pure returns (bool) {
        return IBabyJubJub(BABY_JUB_JUB).isValidPublicKey(x, y);
    }

    function demand(uint256 x, uint256 y) external pure {
        IBabyJubJub(BABY_JUB_JUB).requireValidPublicKey(x, y);
    }
}
