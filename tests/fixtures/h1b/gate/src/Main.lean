import Adder.Precompiles
open Adder.Surface

@[external] def gate (x y : U256) (a : Address) (b : Bool) : May U256 := do
  if b then
    if a.val = 0 then return (x + y)
    else return x + 7
  else return y

@[plain_fn] def mix (a b : Nat) := Adder.wadd (Adder.wmul a 7) b
@[external] def framed (x : U256) (y : Bytes32) : U256 :=
  ⟨Adder.wadd (mix x.val y.val) (mix y.val x.val), Nat.mod_lt _ (by decide)⟩
