// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract DateTimeTest is Beside {
    string constant TO_DAY = "dateToEpochDay(uint256,uint256,uint256)";
    string constant OF_DAY = "epochDayToDate(uint256)";
    string constant TO_TIME = "dateToTimestamp(uint256,uint256,uint256)";
    string constant OF_TIME = "timestampToDate(uint256)";
    string constant LEAP = "isLeapYear(uint256)";
    string constant DAYS = "daysInMonth(uint256,uint256)";
    string constant WEEKDAY = "weekday(uint256)";
    string constant SUPPORTED = "isSupportedDate(uint256,uint256,uint256)";

    function setUp() public {
        install("date-time", "DateTime");
    }

    function date(uint256 y, uint256 m, uint256 d) external view {
        same(TO_DAY, abi.encode(y, m, d));
        same(TO_TIME, abi.encode(y, m, d));
        same(SUPPORTED, abi.encode(y, m, d));
        same(DAYS, abi.encode(y, m));
        same(LEAP, abi.encode(y));
    }

    function time(uint256 t) external view {
        same(OF_DAY, abi.encode(t));
        same(OF_TIME, abi.encode(t));
        same(WEEKDAY, abi.encode(t));
    }

    /// Any words, most of them no date.
    function testFuzz_words(uint256 a, uint256 b, uint256 c) public view {
        this.date(a, b, c);
        this.date(sized(a), sized(b), sized(c));
        this.time(a);
        this.time(sized(b));
    }

    /// Dates, there and back.
    function testFuzz_dates(uint256 y, uint256 m, uint256 d) public view {
        y = 1970 + y % (y & 1 == 0 ? 1000 : 0xffffffff - 1969);
        m = 1 + m % 12;
        (, bytes memory out) = same(DAYS, abi.encode(y, m));
        d = 1 + d % abi.decode(out, (uint256));
        this.date(y, m, d);
        (, out) = same(TO_TIME, abi.encode(y, m, d));
        uint256 t = abi.decode(out, (uint256));
        this.time(t);
        (, out) = same(OF_TIME, abi.encode(t + 86399));
        require(keccak256(out) == keccak256(abi.encode(y, m, d)), "not the same date");
    }

    function test_edges() public view {
        for (uint256 i = 0; i < 18; i++) {
            this.time(edges()[i]);
            for (uint256 m = 0; m < 15; m++) {
                for (uint256 d = 0; d < 33; d += 4) {
                    this.date(edges()[i], m, d);
                }
            }
        }
        // Past the byte that MUL and SHR of a small month reach.
        for (uint256 m = 0; m < 300; m++) {
            this.date(2024, m, 29);
        }
        for (uint256 y = 1599; y < 2402; y++) {
            same(LEAP, abi.encode(y));
            this.date(y, 2, 29);
            this.date(y, 3, 1);
        }
    }

    function test_malformed() public {
        malformed(TO_DAY, abi.encode(2024, 2, 29));
        malformed(OF_DAY, abi.encode(19782));
        malformed(SUPPORTED, abi.encode(2024, 2, 29));
    }

    function test_gas() public {
        head();
        row("dateToEpochDay", TO_DAY, abi.encode(2024, 2, 29));
        row("epochDayToDate", OF_DAY, abi.encode(19782));
        row("dateToTimestamp", TO_TIME, abi.encode(2024, 2, 29));
        row("timestampToDate", OF_TIME, abi.encode(1709208000));
        row("isLeapYear", LEAP, abi.encode(2024));
        row("daysInMonth", DAYS, abi.encode(2024, 2));
        row("weekday", WEEKDAY, abi.encode(1709208000));
        row("isSupportedDate", SUPPORTED, abi.encode(2024, 2, 29));
    }
}
