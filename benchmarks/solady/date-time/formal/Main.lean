-- SPDX-License-Identifier: MIT
/- DateTimeLib.sol of Solady: dates of the Gregorian calendar and unix time.
   The formulas are those of the original, which has them from Howard Hinnant
   (https://howardhinnant.github.io/date_algorithms.html). All arithmetic wraps,
   as there, so words that are no date have the same answers too. -/
import Words
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Solady

/-- Days from 1970-01-01. A year starts in March here, so that the day of a
    leap year is its last. -/
def toEpochDay (year month day : U256) : Tx U256 := do
  let year := sub year (lt month 3)
  let doy := add (shr 11 (add (mul 62719 (mod (add month 9) 12)) 769)) day
  let yoe := mod year 400
  let doe := sub (add (add (mul yoe 365) (shr 2 yoe)) doy) (div yoe 100)
  return sub (add (mul (div year 400) 146097) doe) 719469

/-- The year, the month and the day of a day since 1970-01-01. -/
def ofEpochDay (epochDay : U256) : Tx (List Nat) := do
  let epochDay := add epochDay 719468
  let doe := mod epochDay 146097
  let yoe := div (sub (sub (add doe (div doe 36524)) (div doe 1460)) (eq doe 146096)) 365
  let doy := sub doe (sub (add (mul 365 yoe) (shr 2 yoe)) (div yoe 100))
  let mp := div (add (mul 5 doy) 2) 153
  let day := add (sub doy (shr 11 (add (mul mp 62719) 769))) 1
  let month := byte mp (shl 160 0x030405060708090a0b0c0102)
  let year := add (add yoe (mul (div epochDay 146097) 400)) (lt month 3)
  return [year.val,month.val,day.val]

/-- 1 in a leap year, and 0 in others. -/
def leap (year : U256) : U256 := iszero (and (add (mul (iszero (mod year 25)) 12) 3) year)

/-- The days of a month, 0 where `month` is none. -/
def monthLength (year month : U256) : U256 :=
  add (byte month (shl 152 0x1f1c1f1e1f1e1f1f1e1f1e1f)) (and (eq month 2) (leap year))

@[external "dateToEpochDay(uint256,uint256,uint256)(uint256)"]
def dateToEpochDay (year month day : U256) : Tx U256 := toEpochDay year month day

@[external "epochDayToDate(uint256)(uint256,uint256,uint256)"]
def epochDayToDate (epochDay : U256) : Tx (List Nat) := ofEpochDay epochDay

@[external "dateToTimestamp(uint256,uint256,uint256)(uint256)"]
def dateToTimestamp (year month day : U256) : Tx U256 := do
  let epochDay ← toEpochDay year month day
  return mul epochDay 86400

@[external "timestampToDate(uint256)(uint256,uint256,uint256)"]
def timestampToDate (timestamp : U256) : Tx (List Nat) := ofEpochDay (div timestamp 86400)

@[external "isLeapYear(uint256)(bool)"]
def isLeapYear (year : U256) : Tx (List Nat) := return [(leap year).val]

@[external "daysInMonth(uint256,uint256)(uint256)"]
def daysInMonth (year month : U256) : Tx U256 := return monthLength year month

/-- Monday is 1 and Sunday 7. -/
@[external "weekday(uint256)(uint256)"]
def weekday (timestamp : U256) : Tx U256 := return add (mod (add (div timestamp 86400) 3) 7) 1

/-- Whether this is a date that `dateToTimestamp` is made for: from 1970 on,
    with a year below 2^32. -/
@[external "isSupportedDate(uint256,uint256,uint256)(bool)"]
def isSupportedDate (year month day : U256) : Tx (List Nat) := do
  let md := monthLength year month
  return [(and (lt (sub year 1970) (sub 0xffffffff 1969)) (and (lt (sub month 1) 12) (lt (sub day 1) md))).val]

end Solady

open Solady

tx_dispatch dispatch [dateToEpochDay, epochDayToDate, dateToTimestamp, timestampToDate, isLeapYear, daysInMonth, weekday, isSupportedDate]
