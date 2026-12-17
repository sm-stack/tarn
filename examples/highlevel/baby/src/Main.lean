import Adder.Swar
open Adder.Surface Adder.Swar
set_option adder.coreOnly true

-- Pack four lanes per word. Each turn updates one lane of the output.
open Adder.Prelude in
def computeScalar : View (List Nat) := adder_do
  let cd ← View.context
  let s := cd 0
  let a : PackedSlice := ⟨.u64, 1⟩
  let b : PackedSlice := ⟨.u64, 1 + 64⟩
  let w := Lane.u64
  let mut buf := Array.replicate 64 0
  unchecked do
    for j in [0:64 * w.count] do
      let i := j / w.count
      let shift := w.shift j
      let y := Fp.madd BabyBear (a.get cd j) s (b.get cd j)
      buf[i] := buf[i] ||| (y <<< shift)
    return returnWords! 64 buf
