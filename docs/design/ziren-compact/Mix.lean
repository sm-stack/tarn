import Lanes
open Adder Adder.Prelude E4 Lanes

-- One M4 block of the external Poseidon2 layer. Keep all four
-- extension coefficients wide until after the cross-block sum.
def verifyMix (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 64
  let a := spread (E4.read cd 0)
  let b := spread (E4.read cd 16)
  let c := spread (E4.read cd 32)
  let d := spread (E4.read cd 48)
  let s := a+b+c+d
  return [s+a+2*b,s+b+2*c,s+c+2*d,s+d+2*a]
