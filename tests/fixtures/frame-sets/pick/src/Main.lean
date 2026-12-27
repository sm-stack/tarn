import Tarn.Prelude
open Tarn.Surface

def tagged (a b : U256) : Pure Bytes32 := tarn_do
  let x ← a * b
  let y ← x + a
  let z ← y / b
  let w ← z + 11
  return ⟨w.val, w.2⟩

@[external] def pick (a b : U256) : Pure Bytes32 := tarn_do
  if a > b then
    return ← tagged a b
  return ← tagged b a
