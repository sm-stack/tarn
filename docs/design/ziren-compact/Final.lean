import Adder.Prelude
open Adder Adder.Prelude

-- The final 32 extension coefficients and the final grinding witness.
def verifyFinal (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 576
  let mut digest := cd 0
  for i in [0:5] do
    let p := 32+100*i
    digest := keccakOf cd [(digest,0,32),(cd p,0,32),(cd (p+32),0,32),(cd (p+64),0,32),(cd (p+96),0,4)]
  let h := keccakOf cd [(digest,0,32),(cd 532,0,16)]
  require! wiszero (h &&& (0xffffff07 <<< 224))
  return [h]
