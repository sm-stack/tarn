import Adder.Swar
open Adder.Prelude Adder.Swar

def babyScalar (cd : Call) : May (List Word) := do
  let s := cd 0
  let a : PackedSlice := ⟨.u64, 1⟩
  let b : PackedSlice := ⟨.u64, 1 + 64⟩
  let buf ← PackedBuf.init .u64 64 (fun j => Fp.madd BabyBear (a.get cd j) s (b.get cd j))
  return returnWords! 64 buf
