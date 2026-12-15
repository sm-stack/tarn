import Adder.Precompiles
open Adder.Surface

@[plain_fn] def mix (a b : Nat) := Adder.wxor (Adder.wadd a b) (Adder.wmul b 28)
@[external] def framed (x : U256) (y : Bytes32) : U256 :=
  ⟨Adder.wadd (mix (mix x.val y.val) x.val) 0, Nat.mod_lt _ (by decide)⟩
