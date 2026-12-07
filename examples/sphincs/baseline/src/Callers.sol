// SPDX-License-Identifier: MIT

pragma solidity ^0.8.20;

import {ILeanSphincsLayered} from "./ILeanSphincsLayered.sol";

// Not the verifier's: two contracts written here that ask a verifier deployed
// elsewhere, as an account that checks a signature would. They differ in the
// address alone, so that the verifier's own code can lie at one and the code
// compiled from `Sphincs/Verify.lean` at the other, and the two are run on the
// same calls behind the same caller.

/// Asks the verifier's own code.
contract VerifierCaller {
    ILeanSphincsLayered internal constant VERIFIER = ILeanSphincsLayered(0x00000000000000000000000000000000005E4F1e);

    function check(bytes32 pkSeed, bytes32 pkRoot, bytes32 message, bytes calldata sig) external pure returns (bool) {
        return VERIFIER.verify(pkSeed, pkRoot, message, sig);
    }
}

/// Asks the code compiled here.
contract KernelCaller {
    ILeanSphincsLayered internal constant KERNEL = ILeanSphincsLayered(0x00000000000000000000000000000000000A11b5);

    function check(bytes32 pkSeed, bytes32 pkRoot, bytes32 message, bytes calldata sig) external pure returns (bool) {
        return KERNEL.verify(pkSeed, pkRoot, message, sig);
    }
}
