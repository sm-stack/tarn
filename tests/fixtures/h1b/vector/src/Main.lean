import Adder.Prelude
open Adder.Surface

set_option adder.returnWords 16
@[external] def vector (x : U256) : Array U256 :=
  Array.replicate 16 x
