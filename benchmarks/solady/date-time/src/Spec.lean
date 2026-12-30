-- SPDX-License-Identifier: MIT
/- What the runtime answers to calls as Solidity encodes them: each theorem
   joins `Verified.encodedCall`, which says that the bytes run the source, with
   what DateProof.lean says of the source. `IsDate` is a date from 1970-01-01
   to the end of the year 2^32 - 1, the range that Solady supports. Out of it
   nothing is said but that the bytes are the source (`Verified.bytecode`),
   and `next_day` of DateProof.lean speaks of the source alone. -/
import Statements
import DateProof
import Encoded

open Tarn hiding dispatch
open Tarn.Tx Solady

namespace Spec

/-- The places of the methods in the table that the entry routes by. -/
abbrev method (i : Nat) (h : i < dispatch.methods.length := by decide) : External.Method := dispatch.methods[i]

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0x41101832,0x90c6b601,0x5d1a7258,0xde5101af,0xb8d16dbc,0xe3c645ae,
    0xee8e0e5f,0xaf7986c2] := rfl

/-- The call of a method with these words, and no value. -/
abbrev asked (m : External.Method) (xs : List U256) (cd : TxCall) : TxCall := External.input m (xs.map fun x => .num x.val) cd

private theorem lift {m : External.Method} {xs : List U256} {cd : TxCall} {s : Own} {r : Run} (mem : m ∈ dispatch.methods)
    (params : m.params = xs.map fun _ => .uint256) (few : xs.length ≤ 3) (free : cd.value = 0)
    (source : External.invoked m (xs.map fun x => .num x.val) cd (asked m xs cd) s = r) :
    EVM.Runs (asked m xs cd) s Verified.code r :=
  Eq.mp (congrArg (EVM.Runs _ s Verified.code) source)
    (Verified.encodedCall mem (Encoded.canonical xs params few) cd s (.inr free))

/-- A date to its time and back is the date, at any second of the day. -/
theorem date_round_trip (y m d : U256) (h : IsDate y.val m.val d.val) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ t, EVM.Runs (asked (method 2) [y,m,d] cd) s Verified.code (.returns [t] s) ∧
      ∀ u : U256, t ≤ u.val → u.val < t + 86400 →
        EVM.Runs (asked (method 3) [u] cd) s Verified.code (.returns [y.val,m.val,d.val] s) := by
  obtain ⟨t,run,back⟩ := Solady.date_round_trip h
  refine ⟨t.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,fun u low high =>
    lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_⟩
  · show External.run ((method 2).handler _ (ABI.decodeArgs [.uint256,.uint256,.uint256] [.num y.val,.num m.val,.num d.val])) _ s = _
    rw [Encoded.three]
    show ((dateToTimestamp y m d >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
    rw [run]
    rfl
  · show External.run ((method 3).handler _ (ABI.decodeArgs [.uint256] [.num u.val])) _ s = _
    rw [Encoded.one]
    show (timestampToDate u : Tx (List Nat)) _ s = _
    rw [back u low high]
    rfl

/-- Each supported time has a date, and that gives the start of its day. -/
theorem time_round_trip (t : U256) (small : t.val ≤ 0x1e18549868c76ff) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ y m d : U256, IsDate y.val m.val d.val ∧
      EVM.Runs (asked (method 3) [t] cd) s Verified.code (.returns [y.val,m.val,d.val] s) ∧
      EVM.Runs (asked (method 2) [y,m,d] cd) s Verified.code (.returns [t.val / 86400 * 86400] s) := by
  obtain ⟨y,m,d,h,run,r,back,eq⟩ := Solady.time_round_trip small
  refine ⟨y,m,d,h,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,
    lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_⟩
  · show External.run ((method 3).handler _ (ABI.decodeArgs [.uint256] [.num t.val])) _ s = _
    rw [Encoded.one]
    show (timestampToDate t : Tx (List Nat)) _ s = _
    rw [run]
    rfl
  · show External.run ((method 2).handler _ (ABI.decodeArgs [.uint256,.uint256,.uint256] [.num y.val,.num m.val,.num d.val])) _ s = _
    rw [Encoded.three, ← eq]
    show ((dateToTimestamp y m d >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
    rw [back]
    rfl

/-- 1 in a leap year and 0 in others, for every word. -/
theorem isLeapYear (y : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 4) [y] cd) s Verified.code (.returns [if IsLeap y.val then 1 else 0] s) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 4).handler _ (ABI.decodeArgs [.uint256] [.num y.val])) _ s = _
  rw [Encoded.one]
  show (Solady.isLeapYear y : Tx (List Nat)) _ s = _
  rw [isLeapYear_exact]
  rfl

/-- The days of the month, 0 where the word is no month. -/
theorem daysInMonth (y m : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 5) [y,m] cd) s Verified.code
      (.returns [if 1 ≤ m.val ∧ m.val ≤ 12 then monthDays y.val m.val else 0] s) := by
  obtain ⟨r,run,eq⟩ := daysInMonth_exact y m
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 5).handler _ (ABI.decodeArgs [.uint256,.uint256] [.num y.val,.num m.val])) _ s = _
  rw [Encoded.two, ← eq]
  show ((Solady.daysInMonth y m >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- 1 for Monday to 7 for Sunday. -/
theorem weekday (t : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 6) [t] cd) s Verified.code (.returns [(t.val / 86400 + 3) % 7 + 1] s) := by
  obtain ⟨r,run,eq⟩ := weekday_exact t
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 6).handler _ (ABI.decodeArgs [.uint256] [.num t.val])) _ s = _
  rw [Encoded.one, ← eq]
  show ((Solady.weekday t >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- 1 for a date of the range and 0 for all other words. -/
theorem isSupportedDate (y m d : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 7) [y,m,d] cd) s Verified.code (.returns [r] s) ∧
      (r = 1 ∧ IsDate y.val m.val d.val ∨ r = 0 ∧ ¬ IsDate y.val m.val d.val) := by
  obtain ⟨r,run,eq⟩ := isSupportedDate_exact y m d
  refine ⟨r,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 7).handler _ (ABI.decodeArgs [.uint256,.uint256,.uint256] [.num y.val,.num m.val,.num d.val])) _ s = _
  rw [Encoded.three]
  show (Solady.isSupportedDate y m d : Tx (List Nat)) _ s = _
  rw [run]
  rfl

/-- info: 'Spec.date_round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.date_round_trip

/-- info: 'Spec.time_round_trip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.time_round_trip

/-- info: 'Spec.isLeapYear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.isLeapYear

/-- info: 'Spec.daysInMonth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.daysInMonth

/-- info: 'Spec.weekday' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.weekday

/-- info: 'Spec.isSupportedDate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.isSupportedDate

end Spec
