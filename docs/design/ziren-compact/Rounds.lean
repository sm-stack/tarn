import Transcript
import Geometry
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 550000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 12

namespace GKR

-- The frame is word padded and checked on entry. Keeping this value
-- symbolic prevents reduction of the sampler during source elaboration.
def fullCount (cd : Call) := 8 + (dataSize cd &&& 31)

-- Recover the omitted linear term from p(0)+p(1)=claim. Absorb the
-- four coefficients in ascending order and evaluate at the checked point.
@[plain_fn] def cubic (cd : Call) (h claim pos x raw : Word) : May (Nat × Nat × Nat) := do
  let c0 := E4.read cd pos
  let c2 := E4.read cd (pos+16)
  let c3 := E4.read cd (pos+32)
  let c1 := minus (minus claim (plus c0 c0)) (plus c2 c3)
  let joined := ((cd pos >>> 128) <<< 128) ||| reverse128 c1
  let next := keccakOf cd [(h,0,32),(joined,0,32),(cd (pos+16),0,32)]
  -- The caller validated every field before dispatch. When the masked
  -- initial draw equals those canonical LE bytes, no rejection occurred.
  let mut rdigest := next
  let mut valid := 1
  let first := (next >>> 128) &&& 0xffffff7fffffff7fffffff7fffffff7f
  if weq first raw = 0 then
    let (d, _n, r, ok) ← squeeze cd next (fullCount cd)
    rdigest := d
    valid := ok &&& weq x r
  let v := plus c0 (mul x (plus c1 (mul x (plus c2 (mul x c3)))))
  return (rdigest,v,valid)

def factor (x y : Word) :=
  -- Doubling a canonical element still fits each 32-bit lane.
  plus (minus (minus 1 x) y) (mul x (y+y))

-- The header supplies the first eight coordinates. Each later point
-- inserts the line challenge before the first trace variable. The previous
-- and current point are adjacent to their own cubic coefficient lists.
@[plain_fn] def reduceLayer (cd : Call) (h pos n claim line target : Word) : May (Nat × Nat × Nat) := do
  let mut digest := h
  let mut v := claim
  let mut weight := 1
  let mut valid := 1
  let prev := pos - (80 + 64*(n-1))
  let mut i := 0
  for _ in [0:(n &&& 63)] do
    let j := n-1-i
    let raw := cd (pos+80+16*j) >>> 128
    let x := reverse128 raw
    let old := E4.read cd (prev+80+16*(j-wlt (arity-1) j))
    let prior := choose (weq j (arity-1)) line old
    let y := choose (weq n arity) (choose (wiszero j) line (cd (128+32*j))) prior
    let (stepdigest, stepclaim, stepok) ← cubic cd digest v (pos+80+16*n+48*i) x raw
    weight := mul weight (factor x y)
    digest := stepdigest
    v := stepclaim
    valid := valid &&& stepok
    i := i+1
  return (digest,v,valid &&& weq v (mul weight target))

end GKR

open GKR

-- Header contains both MLEs, coordinate zero, digest, unread word count
-- and coordinates one through seven. Layer zero consumes that point.
def verifyRounds (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) frameBytes
  let mut num := cd 0
  let mut den := cd 32
  let mut line := cd 64
  let mut digest := cd 96
  let mut left := cd 128
  let mut pos := 384
  let sizes : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]
  let mut ok := 1
  for i in [0:21] do
    let n := arity+sizes[i]!
    let (lamdigest, _lamleft, lamvalue, lamok) ← squeeze cd digest left

    let claim := E4.read cd (pos+64)
    let correct := weq claim (plus (mul lamvalue num) den)
    let a := E4.read cd pos
    let b := E4.read cd (pos+16)
    let c := E4.read cd (pos+32)
    let d := E4.read cd (pos+48)
    let target := plus (mul lamvalue (plus (mul a d) (mul b c))) (mul c d)
    let (zdigest, _zclaim, zok) ← reduceLayer cd lamdigest pos n claim line target

    let (rdigest, rleft, rvalue, rok) ← squeeze cd (keccakOf cd [(zdigest,0,32),(cd pos,0,32),(cd (pos+32),0,32)]) (fullCount cd)
    ok := ok &&& correct &&& lamok &&& zok &&& rok
    num := plus a (mul rvalue (minus b a))
    den := plus c (mul rvalue (minus d c))
    line := rvalue
    digest := rdigest
    left := rleft
    pos := pos+80+64*n
  require! ok
  return [num,den,line,digest,left]
