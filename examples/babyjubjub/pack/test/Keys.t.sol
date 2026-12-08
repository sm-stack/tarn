// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {BABY_JUB_JUB} from "../src/IBabyJubJub.sol";
import {BabyJubJubDeployed} from "./BabyJubJub.t.sol";
import {Keys} from "../src/Keys.sol";

contract KeysTest is BabyJubJubDeployed {
    /// A point the example's generator writes as a key to use
    /// (`babyjubjub-rs points 3 valid`), and the point one above it. Of the
    /// first `Key` in `baseline/` returns true and passes its requirement;
    /// of the second it returns false and reverts (`evmrun call`).
    uint256 constant X = 0x007cd5f1459ffdba140e35befd9230273e29998463de7481290a6243b9e35d07;
    uint256 constant Y = 0x0205831515f7dbe2c476bed455b5effd940948f62986cabdf7a83ce40aa8e3e5;

    function test_a_key_to_use_is_usable_and_passes() public {
        deployBabyJubJub();
        Keys keys = new Keys();

        bool usable = keys.usable(X, Y);
        keys.demand(X, Y);

        require(usable, "the library says the key is one to use");
    }

    function test_a_point_off_the_curve_is_not_usable_and_reverts() public {
        deployBabyJubJub();
        Keys keys = new Keys();

        bool usable = keys.usable(X, Y + 1);
        (bool passed,) = address(keys).staticcall(abi.encodeCall(keys.demand, (X, Y + 1)));

        require(!usable, "the library says the point is no key");
        require(!passed, "the requirement passes on a point that is no key");
    }

    function test_a_call_under_another_selector_reverts_with_no_data() public {
        deployBabyJubJub();

        (bool answered, bytes memory data) = BABY_JUB_JUB.staticcall(abi.encodeWithSelector(0xdeadbeef, X, Y));

        require(!answered && data.length == 0, "the code answers a selector it has no function for");
    }

    function test_the_contract_is_not_made_where_the_code_is_not() public {
        bool made;

        try new Keys() returns (Keys) {
            made = true;
        } catch {}

        require(!made, "made with no code at the address");
    }
}
