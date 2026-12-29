// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// ERC20 of Solady as a token that anyone can mint, for `make compare`. The
// original is fetched and is not part of this repository.
import {ERC20} from "solady/tokens/ERC20.sol";

contract Token is ERC20 {
    function name() public pure override returns (string memory) {
        return "Token";
    }

    function symbol() public pure override returns (string memory) {
        return "TKN";
    }

    /// The hash that Main.lean has as a constant too. Without this the original
    /// hashes the name in each `permit`.
    function _constantNameHash() internal pure override returns (bytes32) {
        return keccak256("Token");
    }

    function mint(address to, uint256 amount) external {
        _mint(to, amount);
    }

    function burn(uint256 amount) external {
        _burn(msg.sender, amount);
    }
}
