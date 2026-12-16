import Adder.Surface.SurfaceAbi
open Adder.Surface

@[external]
def add (a b : U256) : View U256 := do
  require! b != 0, stringPayload "zero increment"
  checked! a + b
