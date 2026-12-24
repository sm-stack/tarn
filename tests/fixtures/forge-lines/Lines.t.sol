// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

import {ILines, LinesDeploy} from "../out/LinesDeploy.sol";

/// Each test fails. The number in its name is of a line of Main.lean.
contract LinesTest {
    ILines t;
    constructor() payable {}
    function setUp() external { t = LinesDeploy.deploy(); }
    function arr(uint256 n, uint256 v) internal pure returns (uint256[] memory a) { a = new uint256[](n); for (uint256 i; i < n; i++) a[i] = v; }
    function testDiv22() external { t.two(9, 0, 1); }
    function testMod23() external { t.two(9, 1, 0); }
    function testRatio17() external { t.two(9, 1, 3); }
    function testLow30() external { t.sides(3, 4); }
    function testLow33() external { t.sides(9, 5); }
    function testHigh35() external { t.sides(2000, 50); }
    function testAdd36() external { t.sides(20, type(uint256).max); }
    function testReq37() external { t.sides(33, 44); }
    function testLoopDiv45() external { t.sum(arr(2, 1), 0); }
    function testLoopHigh46() external { t.sum(arr(2, 1000), 1); }
    function testBounds48() external { t.sum(arr(2, 1), 1); }
    function testSub49() external { t.sum(arr(5, 50), 50); }
    function testEarly82() external { t.early(3, 4); }
    function testEarly84() external { t.early(9, 5); }
    function testEarly87() external { t.early(1000, 1001); }
    function testPay55() external { t.pay{value: 2}(); }
    function testRelayed62() external { t.relayed(address(new Bad())); }
    function testPassedOn() external { t.passed(address(new Bad())); }
    function testReceive73() external { (bool ok,) = address(t).call{value: 1}(""); require(ok); }
    function testFallback77() external { (bool ok,) = address(t).call(hex"01020304"); require(ok); }
    function testFallbackValue() external { (bool ok,) = address(t).call{value: 1}(hex"01020304"); require(ok); }
    function testNarrow92() external { t.narrow(7, 1); }
    function testAnswerSum90() external { t.narrow(type(uint128).max, 1); }
    function testLeast100() external { t.least(address(0), 1, 2); }
    function testAnswerX98() external { t.least(address(1), uint256(type(uint64).max) + 1, type(uint256).max); }
    function testAnswerY98() external { t.least(address(1), type(uint256).max, type(uint256).max); }
    function testBounded109() external { t.bounded(256); }
    function testAnswerPick112() external { t.pick(arr(2, 256)); }
    function testPickItem114() external { t.pick(arr(0, 0)); }
    function testAnswerNever117() external { t.never(); }
}

contract Bad { fallback() external payable { revert("bad"); } }
