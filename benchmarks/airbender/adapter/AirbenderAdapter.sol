// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {IVerificationRegistry} from "./IVerificationRegistry.sol";
import {Pins} from "./Pins.sol";

/// The program PC and setup are part of the pinned verifier code.
/// The registry is responsible for authorizing this reporter and chain.
contract AirbenderAdapter {
    IVerificationRegistry immutable registry;

    constructor(IVerificationRegistry target) {
        require(address(target) != address(0));
        Pins.check();
        registry = target;
    }

    fallback(bytes calldata proof) external returns (bytes memory) {
        Pins.check();
        (bool ok, bytes memory statement) = Pins.MAIN.staticcall(proof);
        require(ok && statement.length == 64);
        (bytes32 publicInput, bytes32 auxInput) = abi.decode(statement, (bytes32, bytes32));
        registry.markVerified(publicInput, auxInput);
        return statement;
    }
}
