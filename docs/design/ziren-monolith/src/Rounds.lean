import Transcript

open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 550000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 12

namespace GKR

-- Main loads the frame into a word array after checking the ABI size.
-- The offset selects the low or high 128 bits of the indexed word.
-- Each proof block holds two little-endian extension elements.
def rawAt (p : Array Nat) (o : Nat) := (p[o >>> 5]! <<< (8*(o &&& 16))) >>> 128
def ext (p : Array Nat) (o : Nat) := reverse128 (rawAt p o)
def pairAt (p : Array Nat) (o : Nat) := (rawAt p o <<< 128) ||| rawAt p (o+16)

-- Recover the omitted linear term from p(0)+p(1)=claim. Absorb the
-- four coefficients in ascending order and evaluate at the checked point.
@[plain_fn] def cubic (cd : Call) (p : Array Nat) (h claim pos x raw : Word) : May (Nat × Nat × Nat) := do
  let c0 := ext p pos
  let c2 := ext p (pos+16)
  let c3 := ext p (pos+32)
  let c1 := minus (minus claim (plus c0 c0)) (plus c2 c3)
  let joined := ((rawAt p pos) <<< 128) ||| reverse128 c1
  let next := keccakOf cd [(h,0,32),(joined,0,32),(pairAt p (pos+16),0,32)]
  -- The caller validated every field before dispatch. When the masked
  -- initial draw equals those canonical LE bytes, no rejection occurred.
  let mut rdigest := next
  let mut valid := 1
  let first := (next >>> 128) &&& 0xffffff7fffffff7fffffff7fffffff7f
  if weq first raw = 0 then
    let (d, _n, r, ok) ← squeeze cd next (8+(p.size &&& 1024))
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
@[plain_fn] def reduceLayer (cd : Call) (p : Array Nat) (h pos n claim line target : Word) : May (Nat × Nat × Nat) := do
  let mut digest := h
  let mut v := claim
  let mut weight := 1
  let mut valid := 1
  let prev := choose (weq n 8) 0 (pos - (80 + 64*(n-1)))
  let mut i := 0
  for _ in [0:(n &&& 63)] do
    let j := n-1-i
    let raw := rawAt p (pos+80+16*j)
    let x := reverse128 raw
    let old := ext p (prev+80+16*(j-wlt (8-1) j))
    let prior := choose (weq j (8-1)) line old
    let y := choose (weq n 8) (choose (wiszero j) line (p[4+j]!)) prior
    let (stepdigest, stepclaim, stepok) ← cubic cd p digest v (pos+80+16*n+48*i) x raw
    weight := mul weight (factor x y)
    digest := stepdigest
    v := stepclaim
    valid := valid &&& stepok
    i := i+1
  return (digest,v,valid &&& weq v (mul weight target))

end GKR

open GKR

@[plain_fn] def checkLayer (cd : Call) (p : Array Nat) (pos n num den line h left : Word) :
    May (Nat × Nat) := do
  let (digest, _, lam, valid) ← squeeze cd h left
  let claim := ext p (pos+64)
  let correct := weq claim (plus (mul lam num) den)
  let a := ext p pos
  let b := ext p (pos+16)
  let c := ext p (pos+32)
  let d := ext p (pos+48)
  let target := plus (mul lam (plus (mul a d) (mul b c))) (mul c d)
  let (next, _, ok) ← reduceLayer cd p digest pos n claim line target
  return (keccakOf cd [(next,0,32),(pairAt p pos,0,32),(pairAt p (pos+32),0,32)],valid &&& correct &&& ok)

@[plain_fn] def evaluateLine (p : Array Nat) (pos x : Word) :=
  let a := ext p pos
  plus a (mul x (minus (ext p (pos+16)) a))

-- Header contains both MLEs, coordinate zero, digest, unread word count
-- and coordinates one through seven. Layer zero consumes that point.
@[plain_fn] def verifyRounds (cd : Call) (p : Array Nat) : May (Array Nat) := do
  let mut num := p[0]!
  let mut den := p[1]!
  let mut line := p[2]!
  let mut digest := p[3]!
  let mut left := p[4]!
  let mut pos := 384
  let mut ok := 1
  for i in [0:(21+(p.size &&& 0x400))] do
    let n := 8+i
    let (h,valid) ← checkLayer cd p pos n num den line digest left
    let (rdigest,rleft,rvalue,rok) ← squeeze cd h (8+(p.size &&& 1024))
    ok := ok &&& valid &&& rok
    num := evaluateLine p pos rvalue
    den := evaluateLine p (pos+32) rvalue
    line := rvalue
    digest := rdigest
    left := rleft
    pos := pos+80+64*n
  let mut out := p
  out[0] := ok
  out[1] := num
  out[2] := den
  out[3] := line
  out[4] := digest
  out[5] := left
  return out

@[plain_fn] def outcome (p : Array Nat) :=
  (p[0]!,p[1]!,p[2]!,p[3]!,p[4]!)
