import Adder.Swar
open Adder.Surface Adder.Swar
set_option adder.coreOnly true

-- Pack four lanes per word. Each turn updates one lane of the output.
open Adder.Prelude in
def babyScalar [CallCtx] : May (List Nat) :=
  let cd := Adder.currentCall
  let s := cd 0
  let a : PackedSlice := ⟨.u64, 1⟩
  let b : PackedSlice := ⟨.u64, 1 + 64⟩
  let w := Lane.u64
  Adder.Core.seq (m := View) (Adder.Core.forLoop (64 * w.count) (zeros 64) fun j buf =>
    let i := j / w.count
    let shift := w.shift j
    let y := Fp.madd BabyBear (a.get cd j) s (b.get cd j)
    Adder.Core.ret (.cont (buf.set! i (buf[i]! ||| (y <<< shift)))))
    (fun buf => Adder.Core.ret (returnWords! 64 buf)) cd

-- The equivalence proof uses the scalar specification with an implicit call.
def computeScalar : View (List Nat) := fun cd => @babyScalar ⟨cd⟩
