import Tarn.Prelude
open Tarn.Surface

-- Large enough for discovery to keep it as a frame, though its two calls cost
-- more than its bytes at many runs.
def step (acc i limit : U256) : Pure U256 := tarn_do
  let square ← i * i
  let next ← acc + square
  let next ← next + 7
  return ← next % limit

@[external] def twice (seed limit : U256) : Pure U256 := tarn_do
  let once ← step seed 3 limit
  let again ← step once seed limit
  return ← once + again
