import Accumulate
open Adder Adder.Prelude E4
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- The final slice is padded with zero operands to eight weights.
def verifyInner (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 27264
  let sizes : Array Nat := #[288,280]
  let mut pos := 0
  let mut value := 0
  for i in [0:2] do
    let n := sizes[i]!
    let part ← accumulate cd (32*pos) (18176+16*pos) n
    value := plus value part
    pos := pos+n
  return [value]
