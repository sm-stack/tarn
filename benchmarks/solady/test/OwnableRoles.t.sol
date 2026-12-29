// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Stateful} from "./Stateful.sol";

/// ownable-roles/ beside a contract that inherits OwnableRoles of Solady. What
/// it has from Ownable is the source of ownable/, tested in Ownable.t.sol.
contract OwnableRolesTest is Stateful {
    bytes32 constant OWNER = ~bytes32(uint256(0x8b78c6d8));
    address constant FIRST = address(0xF1);
    address constant USER = address(0xF2);

    function setUp() public {
        install("ownable-roles", "Roles");
        vm.warp(1_800_000_000);
        vm.store(HERE, OWNER, bytes32(uint256(uint160(FIRST))));
    }

    function testConstructor() public {
        bytes32[] memory slots = new bytes32[](1);
        slots[0] = OWNER;
        creates("ownable-roles", "Roles", abi.encode(FIRST), slots);
    }

    function testRoles() public {
        gives(FIRST, "grantRoles(address,uint256)", abi.encode(USER, 6), "");
        gives(FIRST, "rolesOf(address)", abi.encode(USER), abi.encode(6));
        gives(FIRST, "grantRoles(address,uint256)", abi.encode(USER, 9), "");
        gives(FIRST, "rolesOf(address)", abi.encode(USER), abi.encode(15));
        gives(FIRST, "revokeRoles(address,uint256)", abi.encode(USER, 18), "");
        gives(FIRST, "rolesOf(address)", abi.encode(USER), abi.encode(13));
        gives(USER, "renounceRoles(uint256)", abi.encode(1), "");
        gives(FIRST, "rolesOf(address)", abi.encode(USER), abi.encode(12));
        gives(USER, "hasAnyRole(address,uint256)", abi.encode(USER, 5), abi.encode(true));
        gives(USER, "hasAnyRole(address,uint256)", abi.encode(USER, 3), abi.encode(false));
        gives(USER, "hasAnyRole(address,uint256)", abi.encode(USER, 0), abi.encode(false));
        gives(USER, "hasAllRoles(address,uint256)", abi.encode(USER, 12), abi.encode(true));
        gives(USER, "hasAllRoles(address,uint256)", abi.encode(USER, 13), abi.encode(false));
        gives(USER, "hasAllRoles(address,uint256)", abi.encode(USER, 0), abi.encode(true));
        fails(USER, "grantRoles(address,uint256)", abi.encode(USER, 1), "Unauthorized()");
        fails(USER, "revokeRoles(address,uint256)", abi.encode(USER, 4), "Unauthorized()");
    }

    function testModifiers() public {
        same(FIRST, "grantRoles(address,uint256)", abi.encode(USER, 4));
        string[3] memory methods = ["checkRoles(uint256)", "checkOwnerOrRoles(uint256)", "checkRolesOrOwner(uint256)"];
        for (uint256 i = 0; i < 3; i++) {
            gives(USER, methods[i], abi.encode(6), "");
            fails(USER, methods[i], abi.encode(3), "Unauthorized()");
            fails(address(0xF3), methods[i], abi.encode(MAX), "Unauthorized()");
        }
        fails(FIRST, methods[0], abi.encode(MAX), "Unauthorized()");
        gives(FIRST, methods[1], abi.encode(0), "");
        gives(FIRST, methods[2], abi.encode(0), "");
    }

    function methods16() private pure returns (string[16] memory) {
        return [
            "grantRoles(address,uint256)", "revokeRoles(address,uint256)", "rolesOf(address)",
            "hasAnyRole(address,uint256)", "hasAllRoles(address,uint256)", "transferOwnership(address)",
            "completeOwnershipHandover(address)", "ownershipHandoverExpiresAt(address)", "renounceRoles(uint256)",
            "checkRoles(uint256)", "checkOwnerOrRoles(uint256)", "checkRolesOrOwner(uint256)",
            "requestOwnershipHandover()", "cancelOwnershipHandover()", "owner()", "renounceOwnership()"
        ];
    }

    function testMalformed() public {
        for (uint256 i = 0; i < 16; i++) {
            malformed(FIRST, methods16()[i], abi.encode(USER, 5));
            same(FIRST, methods16()[i], abi.encode(uint256(1) << 160, 1));
            same(FIRST, methods16()[i], abi.encode(MAX, MAX));
        }
        sameCall(FIRST, 0, "another selector", hex"deadbeef");
    }

    /// Eight calls in a row by three accounts. Roles are of a few bits, so that
    /// tests of them end both ways.
    function testFuzz_Calls(uint256 seed) public {
        uint256 time = block.timestamp;
        for (uint256 i = 0; i < 8; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            uint256 pick = seed % 64;
            // Renouncing ends the run for the owner, so it is rare.
            pick = pick == 63 ? 15 : pick % 15;
            uint256 roles = seed >> 200;
            roles = roles % 4 == 0 ? uint256(keccak256(abi.encode(seed, roles))) : (roles >> 2) % 16;
            bytes memory args =
                pick >= 8 && pick <= 11 ? abi.encode(roles) : abi.encode(address(uint160(0xF1 + (seed >> 16) % 3)), roles);
            same(address(uint160(0xF1 + (seed >> 8) % 3)), methods16()[pick], args);
            time += (seed >> 32) % 90_000;
            vm.warp(time);
        }
    }

    function testGas() public {
        bytes memory few = abi.encode(USER, 5);
        head();
        row("grantRoles, the first", FIRST, 0, data("grantRoles(address,uint256)", few));
        row("grantRoles, by another, reverts", USER, 0, data("grantRoles(address,uint256)", few));
        same(FIRST, "grantRoles(address,uint256)", abi.encode(USER, 6));
        row("grantRoles, more", FIRST, 0, data("grantRoles(address,uint256)", few));
        row("revokeRoles", FIRST, 0, data("revokeRoles(address,uint256)", few));
        row("renounceRoles", USER, 0, data("renounceRoles(uint256)", abi.encode(4)));
        row("rolesOf", USER, 0, data("rolesOf(address)", few));
        row("hasAnyRole", USER, 0, data("hasAnyRole(address,uint256)", few));
        row("hasAllRoles, no", USER, 0, data("hasAllRoles(address,uint256)", few));
        row("onlyRoles", USER, 0, data("checkRoles(uint256)", abi.encode(2)));
        row("onlyRoles, reverts", FIRST, 0, data("checkRoles(uint256)", abi.encode(2)));
        row("onlyOwnerOrRoles, the owner", FIRST, 0, data("checkOwnerOrRoles(uint256)", abi.encode(2)));
        row("onlyOwnerOrRoles, a role", USER, 0, data("checkOwnerOrRoles(uint256)", abi.encode(2)));
        row("onlyRolesOrOwner, a role", USER, 0, data("checkRolesOrOwner(uint256)", abi.encode(2)));
        row("onlyRolesOrOwner, the owner", FIRST, 0, data("checkRolesOrOwner(uint256)", abi.encode(2)));
        row("owner", USER, 0, data("owner()", ""));
        row("transferOwnership", FIRST, 0, data("transferOwnership(address)", few));
        row("requestOwnershipHandover", USER, 0, data("requestOwnershipHandover()", ""));
        same(USER, "requestOwnershipHandover()", "");
        row("completeOwnershipHandover", FIRST, 0, data("completeOwnershipHandover(address)", few));
    }
}
