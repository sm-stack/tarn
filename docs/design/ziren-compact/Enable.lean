import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- The line challenge and its complement add to one. Apply each
-- chip's 21 transitions before weighting the two public challenges.
def verifyEnable (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 448
  let mask := cd 416
  let mut v := 1
  for i in [0:((21+(dataSize cd &&& 31)) &&& 31)] do
    let x := E4.read cd (64+16*i)
    let bit := (mask >>> i) &&& 1
    let y := choose bit x (minus 1 x)
    v := plus (mul v y) (x*(1-bit))
  let z := plus (cd 0) (cd 32)
  return [plus z (mul (minus 1 z) v)]
