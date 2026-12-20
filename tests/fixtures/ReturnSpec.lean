import «mixed-returns».src.Main
import Tarn.Surface.DynamicReturn

-- Generate the same dispatcher that the project verifies.
run_cmd do discard <| Tarn.Prelude.exportContract `Mixed

namespace Mixed
open Tarn Kernel Kernel.DynamicReturn
open Tarn.Prelude (abiBytes abiUintArray)

theorem echo_bytes (cd : Call) (off n : Nat) (hs : Prelude.selector cd = 0x624fbfdc)
    (hv : callValue cd = 0) (hd : 36 ≤ dataSize cd)
    (decoded : abiBytes cd 0 = .ok (off,n)) (fit : n < 2^248) :
    ∃ ws, entry.response cd = .returns ws ∧
      wordsBytes ws = bytesOf 32 32 ++ (bytesOf 32 n ++
        (bytesAt cd.data off n ++ List.replicate (32*((n+31)/32)-n) 0)) := by
  refine ⟨_, ?_, bytes_abi cd off n [] fit⟩
  unfold entry.response
  rw [← entry.specialized.same]
  unfold entry.specialized
  unfold Prelude.selector at hs
  simp [weq, hs, hv, wiszero, wlt, Nat.not_lt.mpr hd, wand, decoded]
  change result cd (Outcome.of (if wlt n (2^248) = 0 then .error [] else .ok [2,off,n,32,n])) = _
  rw [wlt, ite_eq_left fit]
  rfl

theorem array_words (cd : Call) (off n : Nat) (hs : Prelude.selector cd = 0xdc95fc7e)
    (hv : callValue cd = 0) (hd : 36 ≤ dataSize cd)
    (decoded : abiUintArray cd 0 = .ok (off,n)) (fit : n < 2^243) :
    entry.response cd = .returns (32::n::readWords cd.data off n) := by
  have hn : 32*n < limit := by unfold limit; omega
  rw [← words_abi cd off n [] hn]
  unfold entry.response
  rw [← entry.specialized.same]
  unfold entry.specialized
  unfold Prelude.selector at hs
  simp [weq, hs, hv, wiszero, wlt, Nat.not_lt.mpr hd, wand, decoded]
  change result cd (Outcome.of (if wlt n (2^243) = 0 then .error [] else .ok [2,off,wmul n 32,32,n])) = _
  rw [wlt, ite_eq_left fit, wmul, Nat.mul_comm n, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide : limit < 2^256))]
  rfl

open Lean in
run_cmd do
  for n in [``echo_bytes, ``array_words, ``static_abi, ``return_exact, ``DynamicReturn.sound,
            ``DynamicReturn.last_held, ``DynamicReturn.last_asked, ``DynamicReturn.revert_at,
            ``DynamicReturn.revert_asked] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"

end Mixed
