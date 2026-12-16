import Adder.Swar
open Adder.Surface Adder.Swar

-- PackedBuf.init and returnWords! expose the scalar loop to the reader.
open Adder.Prelude in
def babyScalar [CallCtx] : May (List Nat) := do
  let cd := Adder.currentCall
  let s := cd 0
  let a : PackedSlice := ⟨.u64, 1⟩
  let b : PackedSlice := ⟨.u64, 1 + 64⟩
  let buf ← PackedBuf.init .u64 64 (fun j =>
    Fp.madd (p := BabyBear) (a := a.get cd j) (s := s) (b := b.get cd j))
  return returnWords! 64 buf

-- The equivalence proof uses the scalar specification with an implicit call.
def computeScalar : View (List Nat) := fun cd => @babyScalar ⟨cd⟩
