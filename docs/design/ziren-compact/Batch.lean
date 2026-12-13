import Extension
open Adder Adder.Prelude E4
set_option maxHeartbeats 1000000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Combine seven batch evaluations at the first challenge.
def verifyBatch (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 160
  let x := cd 0
  let mut claim := E4.read cd 128
  for i in [0:(6+(dataSize cd &&& 31))] do
    claim := plus (mul x claim) (E4.read cd (112-16*i))
  return [claim]
