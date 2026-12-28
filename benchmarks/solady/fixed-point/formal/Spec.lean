-- SPDX-License-Identifier: MIT
/- What the runtime answers to calls as Solidity encodes them: each theorem
   joins `Verified.encodedCall`, which says that the bytes run the source, with
   what QuotientProof.lean and RootsProof.lean say of the source. `x * y` is
   the product of the numbers, of up to 512 bits.

   Of `expWad`, `lnWad` and `rpow` nothing is said here but that the bytes are
   the source (`Verified.bytecode`) and, for the first two, where they revert:
   how near they come to the real functions is not proved. -/
import Statements
import QuotientProof
import RootsProof
import Encoded

open Tarn hiding dispatch
open Tarn.Tx Solady

namespace Spec

/-- The places of the methods in the table that the entry routes by. -/
abbrev method (i : Nat) (h : i < dispatch.methods.length := by decide) : External.Method := dispatch.methods[i]

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0xfb4e5e87,0xae9768a8,0x82d8725a,0xbd252d06,0x40816fae,0x620ef2b4,
    0xa8ceabdb,0x8e6ff39a,0x67b870af,0x677342ce,0xf42c56c2] := rfl

/-- The call of a method with these words, and no value. -/
abbrev asked (m : External.Method) (xs : List U256) (cd : TxCall) : TxCall := External.input m (xs.map fun x => .num x.val) cd

private theorem lift {m : External.Method} {xs : List U256} {cd : TxCall} {s : Own} {r : Run} (mem : m ∈ dispatch.methods)
    (params : m.params = xs.map fun _ => .uint256) (few : xs.length ≤ 3) (free : cd.value = 0)
    (source : External.invoked m (xs.map fun x => .num x.val) cd (asked m xs cd) s = r) :
    EVM.Runs (asked m xs cd) s Verified.code r :=
  Eq.mp (congrArg (EVM.Runs _ s Verified.code) source)
    (Verified.encodedCall mem (Encoded.canonical xs params few) cd s (.inr free))

/-- `x * y / 10^18` rounded down, where the product is a word. -/
theorem mulWad (x y : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 0) [x,y] cd) s Verified.code
      (if x.val * y.val < 2^256 then .returns [x.val * y.val / 10^18] s else .reverts MulWadFailed) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 0).handler _ (ABI.decodeArgs [.uint256,.uint256] [.num x.val,.num y.val])) _ s = _
  rw [Encoded.two]
  show ((Solady.mulWad x y >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [mulWad_exact]
  split <;> rfl

/-- The same, rounded up. -/
theorem mulWadUp (x y : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 1) [x,y] cd) s Verified.code
      (if x.val * y.val < 2^256 then .returns [(x.val * y.val + (10^18 - 1)) / 10^18] s else .reverts MulWadFailed) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 1).handler _ (ABI.decodeArgs [.uint256,.uint256] [.num x.val,.num y.val])) _ s = _
  rw [Encoded.two]
  show ((Solady.mulWadUp x y >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [mulWadUp_exact]
  split <;> rfl

/-- `x * 10^18 / y` rounded down, where `y` is not 0 and `x * 10^18` is a word. -/
theorem divWad (x y : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 2) [x,y] cd) s Verified.code
      (if y.val ≠ 0 ∧ x.val * 10^18 < 2^256 then .returns [x.val * 10^18 / y.val] s else .reverts DivWadFailed) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 2).handler _ (ABI.decodeArgs [.uint256,.uint256] [.num x.val,.num y.val])) _ s = _
  rw [Encoded.two]
  show ((Solady.divWad x y >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [divWad_exact]
  split <;> rfl

/-- The same, rounded up. -/
theorem divWadUp (x y : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 3) [x,y] cd) s Verified.code
      (if y.val ≠ 0 ∧ x.val * 10^18 < 2^256 then .returns [(x.val * 10^18 + (y.val - 1)) / y.val] s else .reverts DivWadFailed) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 3).handler _ (ABI.decodeArgs [.uint256,.uint256] [.num x.val,.num y.val])) _ s = _
  rw [Encoded.two]
  show ((Solady.divWadUp x y >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [divWadUp_exact]
  split <;> rfl

/-- `x * y / d` rounded down, where `d` is not 0 and the quotient is a word. -/
theorem fullMulDiv (x y d : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 6) [x,y,d] cd) s Verified.code
      (if d.val ≠ 0 ∧ x.val * y.val / d.val < 2^256 then
        .returns [x.val * y.val / d.val] s else .reverts FullMulDivFailed) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 6).handler _ (ABI.decodeArgs [.uint256,.uint256,.uint256] [.num x.val,.num y.val,.num d.val])) _ s = _
  rw [Encoded.three]
  show ((Solady.fullMulDiv x y d >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [fullMulDiv_exact]
  split <;> rfl

/-- `x * y / d` rounded up, where `d` is not 0 and that is a word. -/
theorem fullMulDivUp (x y d : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    EVM.Runs (asked (method 7) [x,y,d] cd) s Verified.code
      (if d.val ≠ 0 ∧ (x.val * y.val + (d.val - 1)) / d.val < 2^256 then
        .returns [(x.val * y.val + (d.val - 1)) / d.val] s else .reverts FullMulDivFailed) := by
  refine lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_
  show External.run ((method 7).handler _ (ABI.decodeArgs [.uint256,.uint256,.uint256] [.num x.val,.num y.val,.num d.val])) _ s = _
  rw [Encoded.three]
  show ((Solady.fullMulDivUp x y d >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [fullMulDivUp_exact]
  split <;> rfl

/-- The square root rounded down, for every word. -/
theorem sqrt (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 9) [x] cd) s Verified.code (.returns [r] s) ∧ r * r ≤ x.val ∧ x.val < (r + 1) * (r + 1) := by
  obtain ⟨r,run,eq⟩ := sqrt_exact x
  refine ⟨r.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 9).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.sqrt x >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- The cube root rounded down, for every word. -/
theorem cbrt (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 10) [x] cd) s Verified.code (.returns [r] s) ∧ r * r * r ≤ x.val ∧ x.val < (r + 1) * (r + 1) * (r + 1) := by
  obtain ⟨r,run,eq⟩ := cbrt_exact x
  refine ⟨r.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 10).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.cbrt x >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-! ### Where `expWad` and `lnWad` revert, in the source -/

theorem expWad_small (x : I256) (low : x ≤ .ofInt (-41446531673892822313)) : expWad x = pure 0 := ite_eq_left low

theorem expWad_large (x : I256) (low : ¬ x ≤ .ofInt (-41446531673892822313)) (high : ¬ x < .ofInt 135305999368893231589) :
    expWad x = throw ExpOverflow := (ite_eq_right low).trans ((ite_eq_left high).trans rfl)

theorem expWad_returns (x : I256) (high : x < .ofInt 135305999368893231589) : ∃ r, expWad x = pure r := by
  by_cases low : x ≤ .ofInt (-41446531673892822313)
  · exact ⟨_,ite_eq_left low⟩
  · exact ⟨_,(ite_eq_right low).trans (ite_eq_right (not_not_intro high))⟩

theorem lnWad_reverts (x : I256) (low : ¬ 0 < x) : lnWad x = throw LnWadUndefined := (ite_eq_left low).trans rfl

theorem lnWad_returns (x : I256) (pos : 0 < x) : ∃ r, lnWad x = pure r := ⟨_,ite_eq_right (not_not_intro pos)⟩

/-- info: 'Spec.mulWad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.mulWad

/-- info: 'Spec.mulWadUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.mulWadUp

/-- info: 'Spec.divWad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.divWad

/-- info: 'Spec.divWadUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.divWadUp

/-- info: 'Spec.fullMulDiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.fullMulDiv

/-- info: 'Spec.fullMulDivUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.fullMulDivUp

/-- info: 'Spec.sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.sqrt

/-- info: 'Spec.cbrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.cbrt

/-- info: 'Spec.expWad_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.expWad_small

/-- info: 'Spec.expWad_large' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.expWad_large

/-- info: 'Spec.expWad_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.expWad_returns

/-- info: 'Spec.lnWad_reverts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.lnWad_reverts

/-- info: 'Spec.lnWad_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.lnWad_returns

end Spec
