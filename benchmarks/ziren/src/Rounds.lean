import Transcript
set_option adder.coreOnly true

open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wiszero)
open E4 FS
set_option maxRecDepth 32000

namespace GKR

-- The twelve mutable header words are separate from the proof.
-- Offsets are relative to layerStart, including the 384-byte prefix.
@[adder_pure] def rawAt (cd : Call) (o : Nat) := cd (layerStart+o) >>> 128

-- Recover the omitted linear term from p(0)+p(1)=claim. Absorb the
-- four coefficients in ascending order and evaluate at the checked point.
def cubic (h claim pos x raw : Nat) : View (Nat × Nat × Nat) := adder_do
  let cd ← context
  let low := rawAt cd pos
  let c0 := reverseField low
  let high := cd (layerStart+pos+16)
  let (c2,c3) := reversePair high
  let c1 := E4.sub (E4.sub claim (E4.add c0 c0)) (E4.add c2 c3)
  let joined := (low <<< 128) ||| reverseField c1
  let next ← View.keccakPacked [(h,0,32),(joined,0,32),(high,0,32)]
  -- The caller validated every field before dispatch. When the masked
  -- initial draw equals those canonical LE bytes, no rejection occurred.
  let mut rdigest := next
  let mut valid := 1
  let first := (next >>> 128) &&& 0xffffff7fffffff7fffffff7fffffff7f
  if weq first raw == 0 then
    let (d, _n, r, ok) ← squeeze next 8
    rdigest := d
    valid := ok &&& weq x r
  let v := E4.add c0 (mul x (E4.add c1 (mul x (E4.add c2 (mul x c3)))))
  return (rdigest,v,valid)

@[adder_pure] def factor (x y : Nat) :=
  -- Doubling a canonical element still fits each 32-bit lane.
  E4.add (E4.sub (E4.sub 1 x) y) (mul x (y+y))

-- The header supplies the first eight coordinates. Each later point
-- inserts the line challenge before the first trace variable. The previous
-- and current point are adjacent to their own cubic coefficient lists.
def reduceLayer (p : Array Nat) (h pos n claim line target : Nat) : View (Nat × Nat × Nat) := adder_do
  unchecked do
    let cd ← context
    let mut digest := h
    let mut v := claim
    let mut weight := 1
    let mut valid := 1
    let prev := choose (weq n 8) 0 (pos - (80 + 64*(n-1)))
    let mut i := 0
    for _ in [0:n] do
      let j := n-1-i
      let raw := rawAt cd (pos+80+16*j)
      let x := reverseField raw
      let old := read cd (layerStart+prev+80+16*(j-wlt (8-1) j))
      let prior := choose (weq j (8-1)) line old
      let y := choose (weq n 8) (choose (wiszero j) line (p[Layer.left+(j &&& 7)])) prior
      let (stepdigest, stepclaim, stepok) ← cubic digest v (pos+80+16*n+48*i) x raw
      weight := mul weight (factor x y)
      digest := stepdigest
      v := stepclaim
      valid := valid &&& stepok
      i := i+1
    return (digest,v,valid &&& weq v (mul weight target))

end GKR

open GKR

def checkLayer (p : Array Nat) (pos n num den line h left : Nat) :
    View (Nat × Nat) := adder_do
  let (digest, _, lam, valid) ← squeeze h left
  let cd ← context
  let claim := read cd (layerStart+pos+64)
  let correct := weq claim (plus (mul lam num) den)
  let ab := cd (layerStart+pos)
  let cdPair := cd (layerStart+pos+32)
  let (a,b) := reversePair ab
  let (c,d) := reversePair cdPair
  let target := plus (mul lam (plus (mul a d) (mul b c))) (mul c d)
  let (next, _, ok) ← reduceLayer p digest pos n claim line target
  return (← View.keccakPacked [(next,0,32),(ab,0,32),(cdPair,0,32)],valid &&& correct &&& ok)

@[plain_fn] def evaluateLine (cd : Call) (pos x : Nat) :=
  let (a,b) := reversePair (cd (layerStart+pos))
  plus a (mul x (minus b a))

-- Header contains both MLEs, coordinate zero, digest, unread word count
-- and coordinates one through seven. Layer zero consumes that point.
def verifyRounds (p : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let cd ← context
    let mut num := p[Layer.numer]
    let mut den := p[Layer.denom]
    let mut line := p[Layer.line]
    let mut digest := p[Layer.digest]
    let mut left := p[Layer.left]
    let mut pos := 384
    let mut ok := 1
    for i in [0:21] do
      let n := 8+i
      let (h,valid) ← checkLayer p pos n num den line digest left
      let (rdigest,rleft,rvalue,rok) ← squeeze h 8
      ok := ok &&& valid &&& rok
      num := evaluateLine cd pos rvalue
      den := evaluateLine cd (pos+32) rvalue
      line := rvalue
      digest := rdigest
      left := rleft
      pos := pos+80+64*n
    let mut out := p
    out[Outcome.valid] := ok
    out[Outcome.numer] := num
    out[Outcome.denom] := den
    out[Outcome.line] := line
    out[Outcome.digest] := digest
    out[Outcome.left] := left
    return out

@[plain_fn] def outcome (p : Array Nat) :=
  (p[Outcome.valid]!,p[Outcome.numer]!,p[Outcome.denom]!,p[Outcome.line]!,p[Outcome.digest]!)
