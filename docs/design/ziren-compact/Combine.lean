import Accumulate
open Adder Adder.Prelude E4
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Dot each chip with positive powers of the second challenge.
-- Combine the seven results by Horner evaluation at the third.
def verifyCombine (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 21152
  let sizes : Array Nat := #[52,88,13,12,376,11,13]
  let mut value := 0
  let mut start := 12096
  for i in [0:7] do
    let n := sizes[i]!
    let v ← accumulate cd 64 start n
    value := plus (mul value (cd 0)) v
    start := start+16*n
  require! weq value (E4.read cd 32)
  return [1]
