import Adder.Precompiles
open Adder.Surface

@[plain_fn] def checkInput (n : Nat) : May Nat := do
  require! n ≠ 7
  return Adder.wadd n 1

@[external] def branch (x : U256) (b : Bool) : May U256 := do
  if b then
    let mut xs := Array.replicate 3 (0 : Nat)
    for i in [:3] do
      require! i ≠ x.val
      xs := xs.set! i (Adder.wadd x.val i)
    return ⟨Adder.wadd xs[2]! 0, Nat.mod_lt _ (by decide)⟩
  else
    let v ← checkInput x.val
    return ⟨Adder.wadd v 0, Nat.mod_lt _ (by decide)⟩
