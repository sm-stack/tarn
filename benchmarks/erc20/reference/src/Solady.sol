// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Solady v0.1.27, MIT, https://github.com/Vectorized/solady
import {ERC20} from "solady/tokens/ERC20.sol";

/// The library's ERC20 with the constructor, the owner and the mint of ../../formal/Main.lean.
contract SoladyToken is ERC20 {
    address public immutable owner;

    error OwnableUnauthorizedAccount(address account);

    constructor(address owner_, uint256 amount) {
        owner = owner_;
        _mint(owner_, amount);
    }

    function name() public pure override returns (string memory) {
        return "Benchmark Token";
    }

    function symbol() public pure override returns (string memory) {
        return "BENCH";
    }

    // Off, since the others know no Permit2. It would make transferFrom dearer.
    function _givePermit2InfiniteAllowance() internal pure override returns (bool) {
        return false;
    }

    function mint(address to, uint256 amount) external {
        if (msg.sender != owner) revert OwnableUnauthorizedAccount(msg.sender);
        _mint(to, amount);
    }
}
