// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {IVerificationRegistry} from "../adapter/IVerificationRegistry.sol";

/// Match the five storage writes and event of the upstream test registry.
contract Registry is IVerificationRegistry {
    uint256 public count;
    bytes32 public publicInput;
    bytes32 public auxInput;
    address public reporter;
    mapping(bytes32 => bool) public verified;

    event MarkedVerified(address indexed verifier, bytes32 publicInput, bytes32 auxInput);

    function markVerified(bytes32 first, bytes32 second) external {
        ++count;
        publicInput = first;
        auxInput = second;
        reporter = msg.sender;
        verified[keccak256(abi.encode(msg.sender, first, second))] = true;
        emit MarkedVerified(msg.sender, first, second);
    }
}

contract RefusingRegistry is IVerificationRegistry {
    function markVerified(bytes32, bytes32) external pure {
        revert("refused");
    }
}
