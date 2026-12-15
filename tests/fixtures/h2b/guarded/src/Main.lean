import Adder.Precompiles
open Adder.Surface

@[plain_fn] def checked (n : Nat) : May Nat := do
  require! n ≠ 7
  return Adder.wadd n 1

@[external] def run (x : U256) (b : Bool) : May U256 := do
  if b then
    let mut acc := x.val
    for i in [:3] do
      require! i ≠ x.val
      acc := Adder.wadd acc i
    return ⟨Adder.wadd acc 0, Nat.mod_lt _ (by decide)⟩
  else
    let v ← checked x.val
    return ⟨Adder.wadd v 0, Nat.mod_lt _ (by decide)⟩
