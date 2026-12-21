// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {ERC20} from "./ERC20.sol";

contract Reference is ERC20 {
    bool private initialized;

    function name() public pure override returns (string memory) { return "Reference"; }
    function symbol() public pure override returns (string memory) { return "REF"; }

    function _givePermit2InfiniteAllowance() internal pure override returns (bool) {
        return false;
    }

    function initialize(address owner, uint256 amount) external returns (bool) {
        require(!initialized);
        initialized = true;
        _mint(owner, amount);
        return true;
    }
}

// Independent solc layout oracle for Ledger. Solady uses its own slot seeds.
contract LayoutProbe {
    uint256 totalSupply;
    bool initialized;
    mapping(address => uint256) balances;
    mapping(address => mapping(address => uint256)) allowances;
}
