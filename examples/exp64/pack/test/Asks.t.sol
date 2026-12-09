// SPDX-License-Identifier: GPL-3.0-or-later
pragma solidity 0.8.34;

import {Exp64PowDeployed} from "./Exp64Pow.t.sol";
import {AsksCompiled, AsksLibrary} from "../src/Asks.sol";

contract AsksTest is Exp64PowDeployed {
    function same(AsksCompiled c, AsksLibrary l, uint128 x, uint128 y, uint128 z) internal view {
        (bool okC, bytes memory outC) = address(c).staticcall(abi.encodeCall(c.pow, (x, y, z)));
        (bool okL, bytes memory outL) = address(l).staticcall(abi.encodeCall(l.pow, (x, y, z)));
        require(okC == okL && keccak256(outC) == keccak256(outL), "the code and the library differ");
    }

    function test_the_code_answers_as_the_library() public {
        deployExp64Pow();
        AsksCompiled c = new AsksCompiled();
        AsksLibrary l = new AsksLibrary();
        uint128 m = type(uint128).max;

        // Arrange: each path; Act and Assert in `same`.
        same(c, l, 2, 1, 1);
        same(c, l, 1, 1, 1);
        same(c, l, m, 1, 1);
        same(c, l, 1, m, 1);
        same(c, l, 0, 5, 1);
        same(c, l, 0, 0, 1);
        same(c, l, 1, 1, 0);
    }

    function testFuzz_the_code_answers_as_the_library(uint128 x, uint128 y, uint128 z) public {
        deployExp64Pow();
        same(new AsksCompiled(), new AsksLibrary(), x, y, z);
    }
}
