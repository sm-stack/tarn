// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

// DateTimeLib of Solady, the functions of formal/Main.lean as methods, for
// `make compare`. The library is fetched and is not part of this repository.
import {DateTimeLib as Lib} from "solady/utils/DateTimeLib.sol";

contract DateTime {
    function dateToEpochDay(uint256 year, uint256 month, uint256 day) external pure returns (uint256) {
        return Lib.dateToEpochDay(year, month, day);
    }

    function epochDayToDate(uint256 epochDay) external pure returns (uint256, uint256, uint256) {
        return Lib.epochDayToDate(epochDay);
    }

    function dateToTimestamp(uint256 year, uint256 month, uint256 day) external pure returns (uint256) {
        return Lib.dateToTimestamp(year, month, day);
    }

    function timestampToDate(uint256 timestamp) external pure returns (uint256, uint256, uint256) {
        return Lib.timestampToDate(timestamp);
    }

    function isLeapYear(uint256 year) external pure returns (bool) {
        return Lib.isLeapYear(year);
    }

    function daysInMonth(uint256 year, uint256 month) external pure returns (uint256) {
        return Lib.daysInMonth(year, month);
    }

    function weekday(uint256 timestamp) external pure returns (uint256) {
        return Lib.weekday(timestamp);
    }

    function isSupportedDate(uint256 year, uint256 month, uint256 day) external pure returns (bool) {
        return Lib.isSupportedDate(year, month, day);
    }
}
