-- SPDX-License-Identifier: MIT
/- What the runtime answers to calls as Solidity encodes them: each theorem
   joins `Verified.encodedCall`, which says that the bytes run the source, with
   what BitProof.lean says of the source. Of `countZeroBytes`, `reverseBits`,
   `reverseBytes`, `commonNibblePrefix` and `commonBytePrefix` nothing is said
   but that the bytes are the source (`Verified.bytecode`). -/
import Statements
import BitProof
import Encoded

open Tarn hiding dispatch
open Tarn.Tx Solady

namespace Spec

/-- The places of the methods in the table that the entry routes by. -/
abbrev method (i : Nat) (h : i < dispatch.methods.length := by decide) : External.Method := dispatch.methods[i]

/-- `cast sig` prints the same. -/
theorem selectors : dispatch.methods.map (·.selector) =
    [0x27be8b2d,0x30244f7a,0x2297890a,0x058440b5,0x41031c9e,0xe2a94d15,
    0x97d19e69,0x4deaad5f,0x7e6a1f80,0x994cb13f,0xa1d5d009] := rfl

/-- The call of a method with these words, and no value. -/
abbrev asked (m : External.Method) (xs : List U256) (cd : TxCall) : TxCall := External.input m (xs.map fun x => .num x.val) cd

private theorem lift {m : External.Method} {xs : List U256} {cd : TxCall} {s : Own} {r : Run} (mem : m ∈ dispatch.methods)
    (params : m.params = xs.map fun _ => .uint256) (few : xs.length ≤ 3) (free : cd.value = 0)
    (source : External.invoked m (xs.map fun x => .num x.val) cd (asked m xs cd) s = r) :
    EVM.Runs (asked m xs cd) s Verified.code r :=
  Eq.mp (congrArg (EVM.Runs _ s Verified.code) source)
    (Verified.encodedCall mem (Encoded.canonical xs params few) cd s (.inr free))

/-- The index of the highest bit that is set, 256 for 0. -/
theorem fls (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 0) [x] cd) s Verified.code (.returns [r] s) ∧
      (x.val = 0 ∧ r = 256 ∨ x.val ≠ 0 ∧ 2 ^ r ≤ x.val ∧ x.val < 2 ^ (r + 1)) := by
  obtain ⟨r,run,eq⟩ := fls_exact x
  refine ⟨r.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 0).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.fls x >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- How many bits above it are 0, 256 for 0. -/
theorem clz (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 1) [x] cd) s Verified.code (.returns [r] s) ∧
      (x.val = 0 ∧ r = 256 ∨ x.val ≠ 0 ∧ r < 256 ∧ 2 ^ (255 - r) ≤ x.val ∧ x.val < 2 ^ (256 - r)) := by
  obtain ⟨r,run,eq⟩ := clz_exact x
  refine ⟨r.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 1).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.zeros x >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- The index of the lowest bit that is set, 256 for 0. -/
theorem ffs (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 2) [x] cd) s Verified.code (.returns [r] s) ∧
      (x.val = 0 ∧ r = 256 ∨ ∃ o, o % 2 = 1 ∧ x.val = 2 ^ r * o) := by
  obtain ⟨r,run,eq⟩ := ffs_exact x
  refine ⟨r.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 2).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.ffs x >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- How many bits are set. -/
theorem popCount (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 3) [x] cd) s Verified.code (.returns [r] s) ∧
      (r = ones 256 x.val) := by
  obtain ⟨r,run,eq⟩ := popCount_exact x
  refine ⟨r.val,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 3).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.popCount x >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- 1 for a power of 2, and 0 for others. -/
theorem isPo2 (x : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ r, EVM.Runs (asked (method 5) [x] cd) s Verified.code (.returns [r] s) ∧
      (r = 1 ∧ (∃ k, x.val = 2^k) ∨ r = 0 ∧ ¬ ∃ k, x.val = 2^k) := by
  obtain ⟨r,run,eq⟩ := isPo2_exact x
  refine ⟨r,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,eq⟩
  show External.run ((method 5).handler _ (ABI.decodeArgs [.uint256] [.num x.val])) _ s = _
  rw [Encoded.one]
  show ((Solady.isPo2 x : Tx (List Nat)) _ s) = _
  rw [run]
  rfl

/-- The bits above the highest one in which the words differ. -/
theorem commonBitPrefix (x y : U256) (cd : TxCall) (s : Own) (free : cd.value = 0) :
    ∃ t, EVM.Runs (asked (method 8) [x,y] cd) s Verified.code (.returns [x.val / 2^t * 2^t] s) ∧
      x.val / 2^t = y.val / 2^t ∧ ∀ u, x.val / 2^u = y.val / 2^u → t ≤ u := by
  obtain ⟨r,t,run,eq,rest⟩ := commonBitPrefix_exact x y
  refine ⟨t,lift (List.getElem_mem _) rfl (Nat.le_of_ble_eq_true rfl) free ?_,rest⟩
  show External.run ((method 8).handler _ (ABI.decodeArgs [.uint256,.uint256] [.num x.val,.num y.val])) _ s = _
  rw [Encoded.two]
  show ((Solady.commonBitPrefix x y >>= fun q => pure [q.val] : Tx (List Nat)) _ s) = _
  rw [run, ← eq]
  rfl

/-- info: 'Spec.fls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.fls

/-- info: 'Spec.clz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.clz

/-- info: 'Spec.ffs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.ffs

/-- info: 'Spec.popCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.popCount

/-- info: 'Spec.isPo2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.isPo2

/-- info: 'Spec.commonBitPrefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spec.commonBitPrefix

end Spec
