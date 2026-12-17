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

def origin : Jacobian := ⟨zero, one, zero⟩

-- dbl-2001-b, a = -3. A zero Z remains zero.
@[adder_pure] abbrev XYZ := Nat × Nat × Nat × Nat × Nat × Nat

def unpack (t : XYZ) : Jacobian :=
  let (xh, xl, yh, yl, zh, zl) := t
  ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩

def coords (a : Jacobian) : XYZ := (a.x.hi, a.x.lo, a.y.hi, a.y.lo, a.z.hi, a.z.lo)

def dbl (xh xl yh yl zh zl : Nat) : XYZ :=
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
def secant (xh xl yh yl zh zl zzh zzl hh' hl rh rl : Nat) : XYZ :=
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

def differences (xh xl yh yl zh zl qxh qxl qyh qyl : Nat) : XYZ :=
  let a : Jacobian := ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩
  let q : Point := ⟨⟨qxh, qxl⟩, ⟨qyh, qyl⟩⟩
  let zz := sq a.z
  let h := sub (mul q.x zz) a.x
  let r := twice (sub (mul q.y (mul a.z zz)) a.y)
  (zz.hi, zz.lo, h.hi, h.lo, r.hi, r.lo)

-- madd-2007-bl with a separate tangent case. (0,0) denotes affine infinity.
def mixed (xh xl yh yl zh zl qxh qxl qyh qyl : Nat) : View XYZ :=
  let a : Jacobian := ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩
  let q : Point := ⟨⟨qxh, qxl⟩, ⟨qyh, qyl⟩⟩
  branch ((isZero q.x &&& isZero q.y) = 1) (ret (coords a)) <|
  branch (isZero a.z = 1) (ret (coords ⟨q.x, q.y, one⟩)) <|
  seq (m := View) (ret (differences xh xl yh yl zh zl qxh qxl qyh qyl)) fun (zzh, zzl, dh, dl, rh, rl) =>
  let h : F := ⟨dh, dl⟩
  let r : F := ⟨rh, rl⟩
  branch (isZero h = 1)
    (branch (isZero r = 1) (ret (dbl xh xl yh yl zh zl)) (ret (coords origin)))
    (ret (secant xh xl yh yl zh zl zzh zzl dh dl rh rl))

-- Compute the slope inputs separately from the inverse. At Q = -G
-- the affine sum is infinity, represented by the empty table entry.
def slopeInputs (xh xl yh yl : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let q : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let same := equal q.x g.x
  let opposite := same &&& Adder.wiszero (equal q.y g.y)
  let num := selectF same (triple (sub (sq q.x) one)) (sub q.y g.y)
  let den := selectF same (twice q.y) (sub q.x g.x)
  (opposite, num.hi, num.lo, den.hi, den.lo)

def jointPoint (xh xl nh nl ih il : Nat) : Nat × Nat × Nat × Nat :=
  let slope := mul ⟨nh, nl⟩ ⟨ih, il⟩
  let x := sub (sub (sq slope) ⟨xh, xl⟩) g.x
  let y := sub (mul slope (sub g.x x)) g.y
  (x.hi, x.lo, y.hi, y.lo)

def joint (xh xl yh yl : Nat) : View (Nat × Nat × Nat × Nat) :=
  let (opposite, nh, nl, dh, dl) := slopeInputs xh xl yh yl
  seq (inverse dh dl p.hi p.lo) fun (ih, il) =>
  let (x, y, z, t) := jointPoint xh xl nh nl ih il
  let sum := selectPoint opposite infinity ⟨⟨x, y⟩, ⟨z, t⟩⟩
  ret (sum.x.hi, sum.x.lo, sum.y.hi, sum.y.lo)

@[plain_fn] def bitAt (a : F) (i : Nat) : Limb :=
  ((a.lo >>> i) ||| (a.hi >>> (Adder.wsub i 256))) &&& 1

def shamir (uh ul vh vl qxh qxl qyh qyl bxh bxl byh byl : Nat) : View XYZ :=
  let u : F := ⟨uh, ul⟩
  let v : F := ⟨vh, vl⟩
  -- Table indexed by the current pair of scalar bits, four limbs per point.
  let table := #[0, 0, 0, 0, qxh, qxl, qyh, qyl, g.x.hi, g.x.lo, g.y.hi, g.y.lo, bxh, bxl, byh, byl]
  seq (m := View) (forLoop 384 (coords origin) fun i acc =>
    let (xh, xl, yh, yl, zh, zl) := acc
    let a := unpack (dbl xh xl yh yl zh zl)
    let j := Adder.wsub 383 i
    let gBit := bitAt u j
    let qBit := bitAt v j
    let k := 8 * gBit + 4 * qBit
    seq (mixed a.x.hi a.x.lo a.y.hi a.y.lo a.z.hi a.z.lo
      table[k]! table[k+1]! table[k+2]! table[k+3]!) fun next => ret (.cont next)) fun result => ret result

@[plain_fn] def matchesX (a : Jacobian) (r : F) : Nat :=
  let zz := sq a.z
  let alt := plus r n
  Adder.wiszero (isZero a.z) &&& (equal a.x (mul r zz) ||| (below alt p &&& equal a.x (mul alt zz)))

@[external]
def verifyP384SignatureWithHints (hash signature pubKey _inverseHints : BytesSlice) : View Bool :=
  seq (inputs signature pubKey) fun (r, s, q) =>
  branch (valid r s q = 0) (ret false) <|
  adder_do
    let h ← readHash hash
    let w ← inverse s.hi s.lo n.hi n.lo
    let u ← scalarMul h.hi h.lo w.1 w.2
    let v ← scalarMul r.hi r.lo w.1 w.2
    let (xh, xl, yh, yl) ← joint q.x.hi q.x.lo q.y.hi q.y.lo
    let a ← shamir u.1 u.2 v.1 v.2 q.x.hi q.x.lo q.y.hi q.y.lo xh xl yh yl
    let (xh, xl, yh, yl, zh, zl) := a
    if matchesX ⟨⟨xh, xl⟩, ⟨yh, yl⟩, ⟨zh, zl⟩⟩ r == 1 then return true else return false
