import Transcript
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 18

-- Recover the omitted coefficient of each degree-four polynomial.
-- Points appear in reverse sampling order in the proof.
@[plain_fn] def quartic (cd : Call) (initial target : Word) : May Nat := do
  let mut h := initial
  let mut claim := E4.read cd 44522

  let mut valid := 1
  let points : Array Nat := #[416,400,384,368,352,336,320,304,288,272,256,240,224,208,192,176,160,144,128,112,96,80]
  for i in [0:(22+(dataSize cd &&& 3))] do
    let pos := 44890+64*i
    let a := E4.read cd pos
    let c := E4.read cd (pos+16)
    let d := E4.read cd (pos+32)
    let e := E4.read cd (pos+48)
    let b := minus (minus claim (plus a a)) (plus (plus c d) e)
    let pair := ((cd pos >>> 128) <<< 128) ||| reverse128 b
    let next := keccakOf cd [(h,0,32),(pair,0,32),(cd (pos+16),0,32),(cd (pos+48),0,16)]
    let (digest,_n,x,ok) ← squeeze cd next (8+(dataSize cd &&& 3))
    valid := valid &&& ok &&& weq x (E4.read cd (44458+points[i]!))
    claim := plus a (mul x (plus b (mul x (plus c (mul x (plus d (mul x e)))))))
    h := digest

  return choose (valid &&& weq claim target) h 0
