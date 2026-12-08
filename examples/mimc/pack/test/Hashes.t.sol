// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {MimcSpongeDeployed} from "./MimcSponge.t.sol";
import {Hashes} from "../src/Hashes.sol";

contract HashesTest is MimcSpongeDeployed {
    /// What `baseline/generated/MiMCSponge.hex` returns for 1, 2 and 3
    /// (`evmrun call`).
    uint256 constant XL = 0x28c6f78ee3ed6b336280d3e522b03efc49eeb5a2a3af1075ccf6f64e5d867e53;
    uint256 constant XR = 0x05d9ff7555e18007f7809e5977e6dd41ff93ca7c8d11249d51eaeb0b4f727d37;

    function test_a_contract_that_checks_gets_the_generators_answer() public {
        deployMimcSponge();
        Hashes hashes = new Hashes();

        (uint256 xL, uint256 xR) = hashes.sponge(1, 2, 3);

        require(xL == XL && xR == XR, "another answer than the generator's code gives");
    }

    function test_the_contract_is_not_made_where_the_code_is_not() public {
        bool made;

        try new Hashes() returns (Hashes) {
            made = true;
        } catch {}

        require(!made, "made with no code at the address");
    }
}
