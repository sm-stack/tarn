// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;
import {ProverUtils} from "./src/contracts/libraries/ProverUtils.sol";

contract Reference {
    function getSlotFromBlockHeader(bytes32 blockHash, bytes memory header, address account,
        uint256 slot, bytes memory accountProof, bytes memory storageProof)
        external pure returns (bytes32)
    {
        return ProverUtils.getSlotFromBlockHeader(blockHash, header, account, slot, accountProof, storageProof);
    }
}
