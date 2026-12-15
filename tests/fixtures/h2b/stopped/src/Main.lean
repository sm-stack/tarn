import Adder.Precompiles
open Adder.Surface

def turns (n : Nat) : May Nat := do
  let mut xs := Array.replicate 4 (0 : Nat)
  let mut acc := 0
  for i in [:4] do
    if i = n then break
    xs := xs.set! i (Adder.wadd n 7)
    acc := Adder.wadd acc xs[i]!
  return acc
@[external] def walk (x : U256) : May U256 := do
  let z ← turns x.val
  return ⟨Adder.wadd z 0, Nat.mod_lt _ (by decide)⟩
