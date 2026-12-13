import Accumulate
open Adder Adder.Prelude E4
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Header has the prior accumulator, two multipliers and the AIR
-- evaluations. Then come 13 factors, 12 addends and 376 products.
def verifyResidual (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 18816
  let mut factor := cd 160
  for i in [0:12] do
    factor := plus (mul (cd (192+32*i)) factor) (E4.read cd (576+16*i))
  let lengths : Array Nat := #[327,49]
  let mut pos := 0
  let mut dot := 0
  for i in [0:2] do
    let n := lengths[i]!
    let part ← accumulate cd (768+32*pos) (12800+16*pos) n
    dot := plus dot part
    pos := pos+n
  let delta := minus (cd 96) (mul (cd 128) factor)
  return [plus (mul (cd 32) (cd 0)) (mul (cd 64) (plus dot delta))]
