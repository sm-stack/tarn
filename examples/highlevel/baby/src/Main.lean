import Adder.Prelude
import Adder.Swar
open Adder.Surface Adder.Swar

-- Pack four lanes per word. Each turn updates one lane of the output.
open Adder.Prelude in
def computeScalar : View (List Nat) := View.withCall <| adder_do
  let s ← View.loadWord 0
  let a : PackedSlice := ⟨.u64, 1⟩
  let b : PackedSlice := ⟨.u64, 1 + 64⟩
  let w := Lane.u64
  let mut buf := Array.replicate 64 0
  unchecked do
    for j in [0:64 * w.count] do
      let i := j / w.count
      let shift := w.shift j
      let y := Fp.madd BabyBear (a.get Adder.currentCall j) s (b.get Adder.currentCall j)
      buf[i] := buf[i] ||| (y <<< shift)
    return returnWords! 64 buf
