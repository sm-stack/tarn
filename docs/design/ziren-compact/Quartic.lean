import Transcript
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Recover the omitted coefficient of each degree-four polynomial.
-- Points appear in reverse sampling order in the proof.
def verifyQuartic (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 1856
  let mut h := cd 0
  let mut claim := E4.read cd 64
  let mut left := 0
  let mut valid := 1
  let points : Array Nat := #[416,400,384,368,352,336,320,304,288,272,256,240,224,208,192,176,160,144,128,112,96,80]
  for i in [0:22] do
    let pos := 432+64*i
    let a := E4.read cd pos
    let c := E4.read cd (pos+16)
    let d := E4.read cd (pos+32)
    let e := E4.read cd (pos+48)
    let b := minus (minus claim (plus a a)) (plus (plus c d) e)
    let pair := ((cd pos >>> 128) <<< 128) ||| reverse128 b
    let next := keccakOf cd [(h,0,32),(pair,0,32),(cd (pos+16),0,32),(cd (pos+48),0,16)]
    let (digest,n,x,ok) ← squeeze cd next (8+(dataSize cd &&& 31))
    valid := valid &&& ok &&& weq x (E4.read cd points[i]!)
    claim := plus a (mul x (plus b (mul x (plus c (mul x (plus d (mul x e)))))))
    h := digest
    left := n
  require! valid &&& weq claim (cd 32)
  return [h,left]
