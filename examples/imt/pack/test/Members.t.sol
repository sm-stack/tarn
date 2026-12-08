// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {ImtVerifyDeployed} from "./ImtVerify.t.sol";
import {Members} from "../src/Members.sol";

contract MembersTest is ImtVerifyDeployed {
    /// The root of the tree of depth one whose leaves are 1 and 2: what
    /// `examples/poseidon`'s baseline returns for them (`evmrun call`).
    /// zk-kit's library says of this root that 1 with the sibling 2 is in
    /// the tree on the left and is not on the right (`evmrun call` of
    /// `Library` in `baseline/`).
    uint256 constant ROOT = 0x115cc0f5e7d690413df64c6b9662e9cf2a3617f2743245519e19607a4417189a;

    /// The path of a leaf beside 2, on the left (0) or on the right (1).
    function path(uint8 side) private pure returns (uint256[] memory siblings, uint8[] memory indices) {
        siblings = new uint256[](1);
        siblings[0] = 2;
        indices = new uint8[](1);
        indices[0] = side;
    }

    function test_a_leaf_on_its_side_is_in_the_tree() public {
        deployImtVerify();
        Members members = new Members(ROOT, 1);
        (uint256[] memory siblings, uint8[] memory indices) = path(0);

        bool has = members.has(1, siblings, indices);

        require(has, "the library says it is in the tree");
    }

    function test_a_leaf_on_the_other_side_is_not() public {
        deployImtVerify();
        Members members = new Members(ROOT, 1);
        (uint256[] memory siblings, uint8[] memory indices) = path(1);

        bool has = members.has(1, siblings, indices);

        require(!has, "the library says it is not in the tree");
    }

    function test_the_contract_is_not_made_where_the_code_is_not() public {
        bool made;

        try new Members(ROOT, 1) returns (Members) {
            made = true;
        } catch {}

        require(!made, "made with no code at the address");
    }
}
