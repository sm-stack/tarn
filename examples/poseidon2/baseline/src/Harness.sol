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

interface ISponge {
    function hashUpTo5(uint256 len, uint256 a0, uint256 a1, uint256 a2, uint256 a3, uint256 a4)
        external
        pure
        returns (uint256);
}

/// The hash of two and of three inputs, answered by the sponge deployed
/// elsewhere: how a Solidity contract uses a kernel compiled on its own.
contract SpongeCaller {
    ISponge internal constant KERNEL = ISponge(0x00000000000000000000000000000000000A11b5);

    function hash2(uint256 x, uint256 y) external pure returns (uint256) {
        return KERNEL.hashUpTo5(2, x, y, 0, 0, 0);
    }

    function hash3(uint256 x, uint256 y, uint256 z) external pure returns (uint256) {
        return KERNEL.hashUpTo5(3, x, y, z, 0, 0);
    }
}

/// The interface of zemse's poseidon2-evm contracts.
interface IPoseidon2 {
    function hash_2(uint256 x, uint256 y) external pure returns (uint256);
    function hash_3(uint256 x, uint256 y, uint256 z) external pure returns (uint256);
}

/// The same two hashes, answered by the Huff contract of poseidon2-evm at
/// the address it is deployed to.
contract HuffCaller {
    IPoseidon2 internal constant HUFF = IPoseidon2(0xB25421813D7d7B8001BB19d6b70642A277422eff);

    function hash2(uint256 x, uint256 y) external pure returns (uint256) {
        return HUFF.hash_2(x, y);
    }

    function hash3(uint256 x, uint256 y, uint256 z) external pure returns (uint256) {
        return HUFF.hash_3(x, y, z);
    }
}
