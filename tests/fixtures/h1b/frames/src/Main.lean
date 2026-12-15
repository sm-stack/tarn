import Adder.Prelude
open Adder.Surface

def turns (n : Nat) : May Nat := do
  if n = 6 then throw [7]
  let mut acc := 0
  for i in [:4] do
    if i = n then break
    acc := Adder.wadd acc (Adder.wadd i n)
  return acc

@[external] def walk (x : U256) : May U256 := do
  let z ← turns x.val
  return ⟨Adder.wadd z 0, Nat.mod_lt _ (by decide)⟩

@[plain_fn] def mix (a b : Nat) := Adder.wadd (Adder.wmul a 20) b

@[external] def framed (x : U256) (y : Bytes32) : U256 :=
  ⟨Adder.wadd (mix x.val y.val) (mix y.val x.val), Nat.mod_lt _ (by decide)⟩

@[external] def gate (x y : U256) (b : Bool) : May U256 := do
  if b then return x + y else return y
