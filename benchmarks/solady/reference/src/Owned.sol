// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// Ownable of Solady as a contract, for `make compare`. The original is fetched
// and is not part of this repository.
import {Ownable} from "solady/auth/Ownable.sol";

contract Owned is Ownable {
    constructor(address first) {
        _initializeOwner(first);
    }
}
