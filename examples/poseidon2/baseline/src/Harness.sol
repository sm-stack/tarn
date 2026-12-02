// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.34;

import {Poseidon2T4} from "src/hash/Poseidon2T4.sol";

/// Raw calldata in, raw words out, no selector: the same ABI the generated kernels use.
contract PermuteHarness {
    fallback() external {
        uint256[4] memory s;
        assembly ("memory-safe") {
            calldatacopy(s, 0, 0x80)
        }
        uint256[4] memory o = Poseidon2T4.permutation(s);
        assembly ("memory-safe") {
            return(o, 0x80)
        }
    }
}

contract Hash2Harness {
    fallback() external {
        uint256 a0;
        uint256 a1;
        assembly ("memory-safe") {
            a0 := calldataload(0)
            a1 := calldataload(0x20)
        }
        uint256 r = Poseidon2T4.hash2(a0, a1);
        assembly ("memory-safe") {
            mstore(0, r)
            return(0, 0x20)
        }
    }
}

/// One (len 3) or two (len 5) permutations over a single constants buffer, to
/// isolate the marginal cost of one permutation.
contract SpongeHarness {
    fallback() external {
        uint256 len;
        assembly ("memory-safe") {
            len := calldataload(0)
        }
        uint256 r = Poseidon2T4.hashUpTo5(len, 1, 2, 3, 4, 5);
        assembly ("memory-safe") {
            mstore(0, r)
            return(0, 0x20)
        }
    }
}

/// The permutation behind a Solidity function: a selector, then four words.
contract PermuteAbi {
    function permute(uint256 a0, uint256 a1, uint256 a2, uint256 a3) external pure returns (uint256[4] memory) {
        return Poseidon2T4.permutation([a0, a1, a2, a3]);
    }
}

interface IPermute {
    function permute(uint256 a0, uint256 a1, uint256 a2, uint256 a3) external pure returns (uint256[4] memory);
}

/// The same function, answered by a contract deployed elsewhere: how a
/// Solidity contract uses a kernel compiled on its own.
contract PermuteCaller {
    IPermute internal constant KERNEL = IPermute(0x00000000000000000000000000000000000A11b5);

    function permute(uint256 a0, uint256 a1, uint256 a2, uint256 a3) external pure returns (uint256[4] memory) {
        return KERNEL.permute(a0, a1, a2, a3);
    }
}

/// The shared sponge behind a Solidity function: a selector, then the length
/// and five words.
contract SpongeAbi {
    function hashUpTo5(uint256 len, uint256 a0, uint256 a1, uint256 a2, uint256 a3, uint256 a4)
        external
        pure
        returns (uint256)
    {
        return Poseidon2T4.hashUpTo5(len, a0, a1, a2, a3, a4);
    }
}
