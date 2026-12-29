// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// OwnableRoles of Solady as a contract, for `make compare`. The original is
// fetched and is not part of this repository. The last three methods are there
// for its modifiers.
import {OwnableRoles} from "solady/auth/OwnableRoles.sol";

contract Roles is OwnableRoles {
    constructor(address first) {
        _initializeOwner(first);
    }

    function checkRoles(uint256 roles) external view onlyRoles(roles) {}

    function checkOwnerOrRoles(uint256 roles) external view onlyOwnerOrRoles(roles) {}

    function checkRolesOrOwner(uint256 roles) external view onlyRolesOrOwner(roles) {}
}
