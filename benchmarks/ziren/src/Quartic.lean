import Transcript
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq)
open E4 FS
set_option maxRecDepth 32000

-- Recover the omitted coefficient of each degree-four polynomial.
-- Points appear in reverse sampling order in the proof.
def quartic (initial target : Nat) : View Nat := adder_do
  unchecked do
    let cd ← context
    let mut h := initial
    let mut claim := E4.read cd combinedClaim

    let mut valid := 1
    let points : Array Nat := #[416,400,384,368,352,336,320,304,288,272,256,240,224,208,192,176,160,144,128,112,96,80]
    for i in [0:22] do
      let pos := 44890+64*i
      let a := E4.read cd pos
      let c := E4.read cd (pos+16)
      let d := E4.read cd (pos+32)
      let e := E4.read cd (pos+48)
      let b := minus (minus claim (plus a a)) (plus (plus c d) e)
      let pair := (((← View.loadWord pos) >>> 128) <<< 128) ||| reverseField b
      let next ← View.keccakPacked [(h,0,32),(pair,0,32),((← View.loadWord (pos+16)),0,32),((← View.loadWord (pos+48)),0,16)]
      let (digest,_n,x,ok) ← squeeze next 8
      valid := valid &&& ok &&& weq x (E4.read cd (44458+points[i]))
      claim := plus a (mul x (plus b (mul x (plus c (mul x (plus d (mul x e)))))))
      h := digest

    return choose (valid &&& weq claim target) h 0
