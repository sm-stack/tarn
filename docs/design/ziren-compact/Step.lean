import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Check the incoming claim and evaluate the quadratic at the sampled point.
def verifyStep (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 128
  let a := E4.read cd 64
  let b := E4.read cd 80
  let c := E4.read cd 96
  require! weq (plus (plus a a) (plus b c)) (cd 32)
  let x := cd 0
  return [plus a (mul x (plus b (mul x c))),x]
