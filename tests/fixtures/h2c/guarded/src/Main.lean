import Adder.Precompiles
open Adder.Surface

def turns (n : Nat) : May Nat := do
  let mut xs := Array.replicate 4 (7 : Nat)
  let mut acc := 0
  for i in [:4] do
    if i = n then break
    if i < 2 then xs := xs.set! i (Adder.wadd n 1)
    acc := Adder.wadd acc xs[i]!
  return acc

@[external] def walk (x : U256) : May U256 := do
  let z ← turns x.val
  return ⟨Adder.wadd z 0, Nat.mod_lt _ (by decide)⟩

@[external] def gate (x y : U256) : May U256 := do
  if y.val < x.val then
    if x.val < 24 then
      if x.val < 24 then return (y &&& x) else return (x + y)
    else return (x - y)
  else
    if y.val < x.val then return 221 else throw [110]
