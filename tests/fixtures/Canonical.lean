import TypedSum
import TypedVerify
import «typed-abi».Equivalence

namespace HighLevel

open Tarn
open Tarn.Prelude (matchSelector argWord abiUintArray)

private theorem sub_size (cd : Call) (x : Nat) (h : x ≤ dataSize cd) :
    wsub (dataSize cd) x = dataSize cd - x := by
  have hs : dataSize cd < 2^256 := Nat.mod_lt _ (by decide)
  unfold wsub
  rw [Nat.add_sub_assoc h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem decode (cd : Call) (off n : Nat) (hoff : off = 32 ∨ off = 96)
    (ho : argWord cd 0 = off) (hn : cd (off + 4) = n)
    (hl : n < 2^64) (h : off + 36 + n * 32 ≤ dataSize cd) :
    abiUintArray cd 0 = .ok (off + 36,n) := by
  have a : wlt (dataSize cd) 36 = 0 := ite_eq_right (by omega)
  have b : wlt 0 (wdiv (wsub (dataSize cd) 4) 32) = 1 := by
    rw [sub_size cd 4 (by omega)]
    exact ite_eq_left (show 0 < (dataSize cd - 4) / 32 by omega)
  have c : wlt (wsub (dataSize cd) 36) off = 0 := by
    rw [sub_size cd 36 (by omega)]
    exact ite_eq_right (by omega)
  have d : wlt (wdiv (wsub (dataSize cd) (off + 36)) 32) n = 0 := by
    rw [sub_size cd _ (by omega)]
    exact ite_eq_right (show ¬ (dataSize cd - (off + 36)) / 32 < n by omega)
  conv => lhs; whnf
  rw [ho, a, b, c, show wadd off 4 = off + 4 from Nat.mod_eq_of_lt (by omega),
      show wadd off 36 = off + 36 from Nat.mod_eq_of_lt (by omega), hn, d]
  have aligned : wand (wiszero (wmod off 32)) (wlt 0 (wdiv off 32)) = 1 := by
    rcases hoff with rfl | rfl <;> rfl
  rw [aligned]
  change (.ok (off + 36, wmul n 1) : May (Nat × Nat)) = _
  rw [wmul, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

-- Core counts up, while the typed fold counts down. These folds use
-- only the carried accumulator and byte offset, never the loop counter.
private theorem foldTurns {α : Type} (n : Nat) (init : α) (f : α → α) :
    loopExc (ε := List Nat) (fun _ s => .ok (.yield (f s))) n init =
      .ok (iterate n init (fun _ s => f s)) := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih => exact ih (f init)

private theorem sumResult (xs : CallArray U256) (cd : Call) :
    Balances.sum xs cd = .ok (@_root_.sum ⟨cd⟩ xs) := by
  have read (pos : Nat) : Surface.Pure.wordAt pos cd = .ok (Word256.read cd pos) := rfl
  conv => lhs; arg 0; unfold Balances.sum; tarn_normalize
  simp only [read, Ap.coreSeq, Ap.coreLoop, foldTurns, Ap.resumeOk, Ap.coreRet]
  rfl

private theorem verifyResult [CallCtx] (xs : CallArray Bytes32) (root leaf : Bytes32) (cd : Call) :
    MerklePath.verify xs root leaf cd = .ok (_root_.verify xs root leaf) := by
  conv => lhs; arg 0; unfold MerklePath.verify; tarn_normalize
  simp only [Ap.coreSeq, Ap.coreLoop, foldTurns, Ap.resumeOk, Ap.coreRet]
  have h := iterateBy_eq 2 (by decide) xs.len (leaf, xs.off) MerklePath.step
  unfold iterateBy at h
  rw [show 2^2 - 1 = (3 : Nat) by decide] at h
  exact congrArg (fun s => Except.ok (s.1 == root)) h

theorem canonicalSum (cd : Call) (n : Nat) (hs : Prelude.selector cd = 0x0194db8e)
    (hv : callValue cd = 0) (ho : argWord cd 0 = 32) (hn : cd 36 = n)
    (hl : n < 2^64) (h : 68 + n * 32 ≤ dataSize cd) :
    TypedSum.entry cd = Calldata.sumChecked cd (argWord cd 0) := by
  have hm : matchSelector cd 0x0194db8e 1 = 1 := by
    simp [matchSelector, weq, hs, hv, wiszero, wlt, show ¬ dataSize cd < 36 by omega]
    rfl
  rw [← TypedSum.entry.specialized.same, TypedSum.entry.specialized, hm, ite_eq_left (by decide), decode cd 32 n (.inl rfl) ho hn hl h, ho]
  simp [Calldata.sumChecked, Cursor.afterSelector, hv, wadd, wmul, wiszero, wlt, hn,
    Nat.mod_eq_of_lt (show n * 32 < 2^256 by omega),
    Nat.mod_eq_of_lt (show 68 + n * 32 < 2^256 by omega), hl, Nat.not_lt.mpr h,
    show 67 < dataSize cd by omega, show ¬ dataSize cd < 36 by omega]
  simp only [sumResult]
  exact congrArg (fun x => Except.ok [x]) (@TypedAbi.sum_eq ⟨cd⟩ ⟨68,n⟩)

theorem canonicalVerify (cd : Call) (n : Nat) (hs : Prelude.selector cd = 0x5a9a49c7)
    (hv : callValue cd = 0) (ho : argWord cd 0 = 96) (hn : cd 100 = n)
    (hl : n < 2^64) (h : 132 + n * 32 ≤ dataSize cd) :
    TypedVerify.entry cd = Merkle.verifyChecked cd (argWord cd 0) (cd 36) (cd 68) := by
  have hm : matchSelector cd 0x5a9a49c7 3 = 1 := by
    simp [matchSelector, weq, hs, hv, wiszero, wlt, show ¬ dataSize cd < 100 by omega]
    rfl
  rw [← TypedVerify.entry.specialized.same, TypedVerify.entry.specialized, hm, ho, ite_eq_left (by decide), decode cd 96 n (.inr rfl) ho hn hl h,
    ← verifyChecked_eq]
  simp [verifyChecked, legacy, Cursor.afterSelector, hv, wadd, wmul, wiszero, wlt, hn,
    Nat.mod_eq_of_lt (show n * 32 < 2^256 by omega),
    Nat.mod_eq_of_lt (show 132 + n * 32 < 2^256 by omega), hl, Nat.not_lt.mpr h,
    show 131 < dataSize cd by omega, show ¬ dataSize cd < 100 by omega]
  simp only [verifyResult]
  exact congrArg (fun x => Except.ok [x])
    (@TypedAbi.verify_eq ⟨cd⟩ ⟨132,n⟩ (Word256.read cd 36) (Word256.read cd 68))

open Lean in
run_cmd do
  for n in [``canonicalSum, ``canonicalVerify] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"

end HighLevel
