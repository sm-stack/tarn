import Tarn.Prelude
open Tarn.Surface

-- Small, but over the size at which discovery keeps a helper, and under a loop.
def step (acc i limit : U256) : Pure U256 := tarn_do
  let square ← i * i
  let next ← acc + square
  let next ← next + 7
  return ← next % limit

@[external] def walk (seed limit : U256) : Pure U256 := tarn_do
  let mut acc := seed
  let mut other := limit
  let mut i : U256 := 0
  for _ in [0:16] do
    acc ← step acc i limit
    other ← step other acc limit
    i ← i + 1
  return ← acc + other
