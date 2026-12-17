import Showcase
import «typed-abi».sum.src.Main
import «typed-abi».merkle.src.Main

open Adder
open scoped Adder.Surface.Unchecked
namespace TypedAbi

theorem sum_eq [c : CallCtx] (xs : CallArray U256) :
    (sum xs).val = HighLevel.sum c.cd ⟨xs.off, xs.len⟩ :=
  CallArray.erase xs 0 (· + ·) wadd (fun _ _ => rfl)

theorem pair_eq [c : CallCtx] (a b : Bytes32) :
    (hashPair a b).val = HighLevel.hashPair c.cd a.val b.val := by
  change (if b.val < a.val then hashTwo b a else hashTwo a b).val = _
  by_cases h : b.val < a.val <;> simp [HighLevel.hashPair, wlt, h] <;> rfl

theorem verify_eq [c : CallCtx] (xs : CallArray Bytes32) (root leaf : Bytes32) :
    (verify xs root leaf).toNat = HighLevel.verify c.cd ⟨xs.off, xs.len⟩ root.val leaf.val := by
  unfold verify
  rw [Word256.flag, CallArray.erase _ _ _ (HighLevel.hashPair c.cd) pair_eq]
  rfl

example [CallCtx] : sum = _root_.sum := rfl
example [CallCtx] : verify = _root_.verify := rfl

open Lean in
run_cmd do
  for n in [``sum_eq, ``pair_eq, ``verify_eq] do
    for dep in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains dep do throwError "{n} depends on {dep}"

end TypedAbi
