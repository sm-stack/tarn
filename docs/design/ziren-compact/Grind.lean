import Adder.Prelude
open Adder Adder.Prelude

-- Seven batch evaluations or three sumcheck coefficients, followed
-- by the 27-bit grinding witness. The transcript rate is 100 bytes.
def verifyGrind (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 160 ||| weq (dataSize cd) 96
  let mut h := 0
  if dataSize cd = 160 then
    let first := keccakOf cd [(cd 0,0,32),(cd 32,0,32),(cd 64,0,32),(cd 96,0,32),(cd 128,0,4)]
    h := keccakOf cd [(first,0,32),(cd 132,0,16)]
  else
    h := keccakOf cd [(cd 0,0,32),(cd 32,0,32),(cd 64,0,20)]
  require! wiszero (h &&& (0xffffff07 <<< 224))
  return [h,7]
