import Tarn.Prelude
open Tarn.Surface

@[internal] def scaledSquare (y extra divisor : U256) : Pure U256 := tarn_do
  let square ← y * y
  let total ← square + extra
  let quotient ← total / divisor
  return ← quotient - 1

@[external] def quote (y extra divisor : U256) : Pure U256 := tarn_do
  return ← scaledSquare y extra divisor
