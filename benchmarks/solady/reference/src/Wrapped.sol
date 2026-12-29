// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// WETH of Solady with the hash of its name as a constant, as Main.lean has it,
// for `make compare`. The original is fetched and is not part of this
// repository.
import {WETH} from "solady/tokens/WETH.sol";

contract Wrapped is WETH {
    function _constantNameHash() internal pure override returns (bytes32) {
        return keccak256("Wrapped Ether");
    }
}
