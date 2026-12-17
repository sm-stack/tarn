import Adder.Surface.Forward
open Adder.Surface

@[external]
def add (a b : U256) : View U256 := adder_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
