// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// The smallest contract that has all of ERC4626 of Solady, for `make compare`.
// The original is fetched and is not part of this repository.
import {ERC4626} from "solady/tokens/ERC4626.sol";

contract Vaulted is ERC4626 {
    address private immutable _asset;

    constructor(address asset_) {
        _asset = asset_;
    }

    function asset() public view override returns (address) {
        return _asset;
    }

    function name() public pure override returns (string memory) {
        return "Vault Token";
    }

    function symbol() public pure override returns (string memory) {
        return "vTKN";
    }

    /// The hash that Main.lean has as a constant too. Without this the original
    /// hashes the name in each `permit`.
    function _constantNameHash() internal pure override returns (bytes32) {
        return keccak256("Vault Token");
    }
}
