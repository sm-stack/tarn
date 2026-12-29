// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// The smallest contract that has all of ERC721 of Solady, for `make compare`.
// The original is fetched and is not part of this repository. Anyone may mint.
import {ERC721} from "solady/tokens/ERC721.sol";

contract Nft is ERC721 {
    function name() public pure override returns (string memory) {
        return "Token";
    }

    function symbol() public pure override returns (string memory) {
        return "TKN";
    }

    function tokenURI(uint256 id) public view override returns (string memory) {
        if (!_exists(id)) revert TokenDoesNotExist();
        return "ipfs://token";
    }

    function mint(address to, uint256 id) external {
        _mint(to, id);
    }

    function safeMint(address to, uint256 id, bytes calldata data) external {
        _safeMint(to, id, data);
    }

    function burn(uint256 id) external {
        _burn(msg.sender, id);
    }
}
