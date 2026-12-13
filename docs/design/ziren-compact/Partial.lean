import Lanes
open Adder Adder.Prelude E4 Lanes
set_option maxHeartbeats 750000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Coordinate zero passes through the S-box. The observed output is
-- the input of the linear layer, even for a nonzero residual.
def verifyPartial (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 608
  let z := E4.read cd 64
  let mut total := spread z
  for i in [0:15] do
    total := total + spread (cd (128+32*i))
  let first := compact (total + spread z * (prime-2))
  let expected := E4.read cd 80
  return [minus z (cube (cd 96) (cd 0)), minus expected first,total]
