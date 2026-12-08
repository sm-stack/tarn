// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {PoseidonT3Deployed} from "./PoseidonT3.t.sol";
import {Pairs} from "../src/Pairs.sol";

contract PairsTest is PoseidonT3Deployed {
    /// What `baseline/deployed/PoseidonT3.hex` returns for 1 and 2
    /// (`evmrun call`).
    uint256 constant HASH = 0x115cc0f5e7d690413df64c6b9662e9cf2a3617f2743245519e19607a4417189a;

    function test_a_contract_that_checks_gets_the_librarys_answer() public {
        deployPoseidonT3();
        Pairs pairs = new Pairs();

        uint256 hash = pairs.pair(1, 2);

        require(hash == HASH, "another answer than the library deployed gives");
    }

    function test_the_contract_is_not_made_where_the_code_is_not() public {
        bool made;

        try new Pairs() returns (Pairs) {
            made = true;
        } catch {}

        require(!made, "made with no code at the address");
    }
}
