-- SPDX-License-Identifier: MIT
import Field384
set_option adder.coreOnly true
open Adder.Core hiding call
open Adder.Surface Field384
open scoped Adder.Surface.WordOps
set_option adder.closedFrames true

structure Jacobian where
  x : F
  y : F
  z : F

@[adder_pure] def origin : Jacobian := ⟨zero, one, zero⟩

-- dbl-2001-b, a = -3. A zero Z remains zero.
@[adder_pure] abbrev XYZ := Nat × Nat × Nat × Nat × Nat × Nat

@[adder_pure] def coords (a : Jacobian) : XYZ := (a.x.hi, a.x.lo, a.y.hi, a.y.lo, a.z.hi, a.z.lo)

@[plain_fn] def dbl (xh xl yh yl zh zl : Nat) : XYZ :=
  let a : Jacobian := ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩
  let d := sq a.z
  let gamma := sq a.y
  let beta := mul a.x gamma
  let alpha := triple (mul (sub a.x d) (add a.x d))
  let four := twice (twice beta)
  let x := sub (sq alpha) (twice four)
  let y := sub (mul alpha (sub four x)) (twice (twice (twice (sq gamma))))
  let z := sub (sub (sq (add a.y a.z)) gamma) d
  coords ⟨x, y, z⟩

-- Finish a mixed addition with nonzero horizontal difference.
@[plain_fn] def secant (xh xl yh yl zh zl zzh zzl hh' hl rh rl : Nat) : XYZ :=
  let a : Jacobian := ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩
  let zz : F := ⟨zzh, zzl⟩
  let h : F := ⟨hh', hl⟩
  let r : F := ⟨rh, rl⟩
  let hh := sq h
  let i := twice (twice hh)
  let j := mul h i
  let v := mul a.x i
  let x := sub (sub (sq r) j) (twice v)
  let y := sub (mul r (sub v x)) (twice (mul a.y j))
  let z := sub (sub (sq (add a.z h)) zz) hh
  coords ⟨x, y, z⟩

@[plain_fn] def differences (xh xl yh yl zh zl qxh qxl qyh qyl : Nat) : XYZ :=
  let a : Jacobian := ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩
  let q : Point := ⟨⟨qxh, qxl⟩, ⟨qyh, qyl⟩⟩
  let zz := sq a.z
  let h := sub (mul q.x zz) a.x
  let r := twice (sub (mul q.y (mul a.z zz)) a.y)
  (zz.hi, zz.lo, h.hi, h.lo, r.hi, r.lo)

-- madd-2007-bl with a separate tangent case. (0,0) denotes affine infinity.
def mixed (xh xl yh yl zh zl qxh qxl qyh qyl : Nat) : View XYZ := adder_do
  let a : Jacobian := ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩
  let q : Point := ⟨⟨qxh, qxl⟩, ⟨qyh, qyl⟩⟩
  if (isZero q.x &&& isZero q.y) = 1 then return coords a
  else
    if isZero a.z = 1 then return coords ⟨q.x, q.y, one⟩
    else
      let (zzh, zzl, dh, dl, rh, rl) := differences xh xl yh yl zh zl qxh qxl qyh qyl
      let h : F := ⟨dh, dl⟩
      let r : F := ⟨rh, rl⟩
      if isZero h = 1 then
        if isZero r = 1 then return dbl xh xl yh yl zh zl
        else return coords origin
      else
        return secant xh xl yh yl zh zl zzh zzl dh dl rh rl

-- Compute the slope inputs separately from the inverse. At Q = -G
-- the affine sum is infinity, represented by the empty table entry.
@[plain_fn] def slopeInputs (xh xl yh yl : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let q : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let same := equal q.x g.x
  let opposite := same &&& Adder.wiszero (equal q.y g.y)
  let num := selectF same (triple (sub (sq q.x) one)) (sub q.y g.y)
  let den := selectF same (twice q.y) (sub q.x g.x)
  (opposite, num.hi, num.lo, den.hi, den.lo)

@[plain_fn] def jointPoint (xh xl nh nl ih il : Nat) : Nat × Nat × Nat × Nat :=
  let slope := mul ⟨nh, nl⟩ ⟨ih, il⟩
  let x := sub (sub (sq slope) ⟨xh, xl⟩) g.x
  let y := sub (mul slope (sub g.x x)) g.y
  (x.hi, x.lo, y.hi, y.lo)

def joint (xh xl yh yl : Nat) : View (Nat × Nat × Nat × Nat) := adder_do
  let (opposite, nh, nl, dh, dl) := slopeInputs xh xl yh yl
  let (ih, il) ← inverse dh dl p.hi p.lo
  let (x, y, z, t) := jointPoint xh xl nh nl ih il
  let sum := selectPoint opposite infinity ⟨⟨x, y⟩, ⟨z, t⟩⟩
  return (sum.x.hi, sum.x.lo, sum.y.hi, sum.y.lo)

@[plain_fn] def bitAt (a : F) (i : Nat) : Limb :=
  ((a.lo >>> i) ||| (a.hi >>> (Adder.wsub i 256))) &&& 1

def shamir (uh ul vh vl qxh qxl qyh qyl bxh bxl byh byl : Nat) : View XYZ := adder_do
  let u : F := ⟨uh, ul⟩
  let v : F := ⟨vh, vl⟩
  -- Table indexed by the current pair of scalar bits, four limbs per point.
  let table := #[0, 0, 0, 0, qxh, qxl, qyh, qyl, g.x.hi, g.x.lo, g.y.hi, g.y.lo, bxh, bxl, byh, byl]
  let mut acc := coords origin
  unchecked do
    for i in [0:384] do
      let (xh, xl, yh, yl, zh, zl) := acc
      let (dxh, dxl, dyh, dyl, dzh, dzl) := dbl xh xl yh yl zh zl
      let j := 383 - i
      let k := 8 * bitAt u j + 4 * bitAt v j
      acc ← mixed dxh dxl dyh dyl dzh dzl
        table[k] table[k+1] table[k+2] table[k+3]
    return acc

@[plain_fn] def matchesX (a : Jacobian) (r : F) : Nat :=
  let zz := sq a.z
  let alt := plus r n
  Adder.wiszero (isZero a.z) &&& (equal a.x (mul r zz) ||| (below alt p &&& equal a.x (mul alt zz)))

@[external]
def verifyP384SignatureWithHints (hash signature pubKey _inverseHints : BytesSlice) : View Bool := adder_do
  let (r, s, q) ← inputs signature pubKey
  if valid r s q = 0 then return false
  else
    let h ← readHash hash
    let w ← inverse s.hi s.lo n.hi n.lo
    let u ← scalarMul h.hi h.lo w.1 w.2
    let v ← scalarMul r.hi r.lo w.1 w.2
    let (xh, xl, yh, yl) ← joint q.x.hi q.x.lo q.y.hi q.y.lo
    let (xh, xl, yh, yl, zh, zl) ← shamir u.1 u.2 v.1 v.2 q.x.hi q.x.lo q.y.hi q.y.lo xh xl yh yl
    return matchesX ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩ r == 1
