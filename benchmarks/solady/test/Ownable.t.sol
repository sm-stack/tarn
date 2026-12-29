// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Stateful} from "./Stateful.sol";

/// ownable/ beside a contract that inherits Ownable of Solady.
contract OwnableTest is Stateful {
    bytes32 constant OWNER = ~bytes32(uint256(0x8b78c6d8));
    address constant FIRST = address(0xF1);

    function setUp() public virtual {
        install("ownable", "Owned");
        vm.warp(1_800_000_000);
        vm.store(HERE, OWNER, bytes32(uint256(uint160(FIRST))));
    }

    function testConstructor() public virtual {
        bytes32[] memory slots = new bytes32[](1);
        slots[0] = OWNER;
        creates("ownable", "Owned", abi.encode(FIRST), slots);
        creates("ownable", "Owned", abi.encode(address(0)), slots);
    }

    function testHandover() public {
        address next = address(0xBEEF);
        bytes memory who = abi.encode(next);
        gives(next, "owner()", "", abi.encode(FIRST));
        gives(next, "ownershipHandoverExpiresAt(address)", who, abi.encode(0));
        fails(FIRST, "completeOwnershipHandover(address)", who, "NoHandoverRequest()");
        gives(next, "requestOwnershipHandover()", "", "");
        gives(next, "ownershipHandoverExpiresAt(address)", who, abi.encode(1_800_172_800));
        fails(next, "completeOwnershipHandover(address)", who, "Unauthorized()");
        vm.warp(1_800_172_801);
        fails(FIRST, "completeOwnershipHandover(address)", who, "NoHandoverRequest()");
        vm.warp(1_800_172_800);
        gives(FIRST, "completeOwnershipHandover(address)", who, "");
        gives(next, "owner()", "", abi.encode(next));
        fails(next, "completeOwnershipHandover(address)", who, "NoHandoverRequest()");
        gives(FIRST, "requestOwnershipHandover()", "", "");
        gives(FIRST, "cancelOwnershipHandover()", "", "");
        fails(next, "completeOwnershipHandover(address)", abi.encode(FIRST), "NoHandoverRequest()");
        fails(next, "transferOwnership(address)", abi.encode(0), "NewOwnerIsZeroAddress()");
        fails(FIRST, "transferOwnership(address)", abi.encode(0), "Unauthorized()");
        gives(next, "transferOwnership(address)", abi.encode(FIRST), "");
        gives(FIRST, "renounceOwnership()", "", "");
        fails(FIRST, "transferOwnership(address)", abi.encode(FIRST), "Unauthorized()");
        // Nobody can send from it, but the check reads as it does.
        gives(address(0), "transferOwnership(address)", abi.encode(FIRST), "");
    }

    function testMalformed() public virtual {
        string[7] memory methods = [
            "transferOwnership(address)", "renounceOwnership()", "requestOwnershipHandover()",
            "cancelOwnershipHandover()", "completeOwnershipHandover(address)", "owner()",
            "ownershipHandoverExpiresAt(address)"
        ];
        for (uint256 i = 0; i < methods.length; i++) {
            malformed(FIRST, methods[i], abi.encode(address(0xBEEF)));
            same(FIRST, methods[i], abi.encode(uint256(1) << 160));
            same(FIRST, methods[i], abi.encode(MAX));
        }
        sameCall(FIRST, 0, "another selector", hex"deadbeef");
        sameCall(FIRST, 0, "no calldata", "");
    }

    /// Six calls in a row by three accounts, with the time between them.
    function testFuzz_Calls(uint256 seed, uint32 step) public virtual {
        string[7] memory methods = [
            "transferOwnership(address)", "completeOwnershipHandover(address)", "requestOwnershipHandover()",
            "cancelOwnershipHandover()", "renounceOwnership()", "owner()", "ownershipHandoverExpiresAt(address)"
        ];
        uint256 time = block.timestamp;
        for (uint256 i = 0; i < 6; i++) {
            seed = uint256(keccak256(abi.encode(seed)));
            // Renouncing ends the run for most calls, so it is rare.
            uint256 pick = seed % 32;
            pick = pick == 31 ? 4 : pick % 7 == 4 ? 1 : pick % 7;
            same(party(seed >> 8), methods[pick], abi.encode(party(seed >> 16)));
            time += step % 90_000;
            vm.warp(time);
        }
    }

    function party(uint256 x) internal pure returns (address) {
        return x % 8 == 7 ? address(uint160(x >> 8)) : address(uint160(0xF1 + x % 3));
    }

    function testGas() public virtual {
        bytes memory next = abi.encode(address(0xBEEF));
        head();
        row("owner", FIRST, 0, data("owner()", ""));
        row("ownershipHandoverExpiresAt", FIRST, 0, data("ownershipHandoverExpiresAt(address)", next));
        row("transferOwnership", FIRST, 0, data("transferOwnership(address)", next));
        row("transferOwnership, by another, reverts", HERE, 0, data("transferOwnership(address)", next));
        row("transferOwnership to zero, reverts", FIRST, 0, data("transferOwnership(address)", abi.encode(0)));
        row("renounceOwnership", FIRST, 0, data("renounceOwnership()", ""));
        row("requestOwnershipHandover", address(0xBEEF), 0, data("requestOwnershipHandover()", ""));
        row("completeOwnershipHandover, no request, reverts", FIRST, 0, data("completeOwnershipHandover(address)", next));
        same(address(0xBEEF), "requestOwnershipHandover()", "");
        row("cancelOwnershipHandover", address(0xBEEF), 0, data("cancelOwnershipHandover()", ""));
        row("completeOwnershipHandover", FIRST, 0, data("completeOwnershipHandover(address)", next));
    }
}
