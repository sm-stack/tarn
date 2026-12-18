import Tarn.Prelude
open Tarn.Surface

@[external]
def add (a b : U256) : View U256 := tarn_do
  require! b != 0, stringPayload "zero increment"
  let sum ← a + b
  return sum
