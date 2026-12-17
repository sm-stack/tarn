import Adder.Prelude
open Adder.Surface

set_option adder.closedFrames true

@[internal] def scaledSquare (y extra divisor : U256) : View U256 := adder_do
  let square ← y * y
  let total ← square + extra
  let quotient ← total / divisor
  return ← quotient - 1

@[external] def quote (y extra divisor : U256) : View U256 := adder_do
  return ← scaledSquare y extra divisor
