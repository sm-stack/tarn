// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

interface Guard {
    function check(address who, bytes calldata a, bytes calldata b) external;
}

/// What tests/dynamic/formal/Main.lean says, as one would write it here.
contract Dynamic {
    address internal constant SENTINEL = address(1);
    mapping(address => address) internal owners;
    uint256 internal ownerCount;

    event Announced(address[] who);
    event Note(bytes data);

    function read(bytes32 slot) private view returns (bytes32 x) {
        assembly { x := sload(slot) }
    }

    function total(bytes32[] calldata slots) external view returns (uint256 sum) {
        for (uint256 i; i < slots.length; ++i) sum += uint256(read(slots[i]));
    }

    function fill(bytes32[] calldata slots, uint256 x) external {
        for (uint256 i; i < slots.length; ++i) {
            bytes32 slot = slots[i];
            assembly { sstore(slot, x) }
        }
    }

    function extSloads(bytes32[] calldata slots) external view returns (bytes32[] memory out) {
        out = new bytes32[](slots.length);
        for (uint256 i; i < slots.length; ++i) out[i] = read(slots[i]);
    }

    function getOwners() external view returns (address[] memory out) {
        out = new address[](ownerCount);
        uint256 i;
        address cur = owners[SENTINEL];
        while (cur != SENTINEL) {
            out[i] = cur;
            cur = owners[cur];
            ++i;
        }
    }

    function balances(address[] calldata who) external view returns (uint256[] memory out) {
        out = new uint256[](who.length);
        for (uint256 i; i < who.length; ++i) out[i] = who[i].balance;
    }

    function announce(address[] calldata who) external {
        emit Announced(who);
    }

    function note(bytes calldata data) external {
        emit Note(data);
    }

    function digest(bytes calldata data) external pure returns (bytes32) {
        return keccak256(data);
    }

    function digestPart(bytes calldata data, uint256 i, uint256 n) external pure returns (bytes32) {
        require(i <= data.length && n <= data.length - i);
        return keccak256(data[i:i + n]);
    }

    function part(bytes calldata data, uint256 i, uint256 n) external pure returns (bytes memory) {
        require(i <= data.length && n <= data.length - i);
        return data[i:i + n];
    }

    function wordOf(bytes calldata data, uint256 i) external pure returns (uint256) {
        require(i <= data.length && 32 <= data.length - i);
        return uint256(bytes32(data[i:i + 32]));
    }

    function twice(bytes calldata a, bytes calldata b) external pure returns (bytes memory, bytes memory) {
        return (a, b);
    }

    function ask(address guard, bytes calldata a, bytes calldata b) external {
        Guard(guard).check(address(this), a, b);
    }
}
