-- SPDX-License-Identifier: MIT
import Field384
open Adder.Surface Field384
open scoped Adder.Surface.WordOps
set_option adder.closedFrames true

-- Base consumes two inverses of s, then one field inverse per nontrivial
-- addition or doubling. The cursor counts bytes relative to the hint slice.
def nextHint (off len pos : Nat) : View (Nat × Nat) := do
  require! pos + 48 <= len, stringPayload "inverse hint underflow"
  return pair (← read384 (off + pos))

def divide [ChainCtx] (ah al sh sl ih il : Nat) : May (Nat × Nat) := do
  let check ← scalarMul sh sl ih il
  require! equal (field check) one == 1, stringPayload "bad inverse hint"
  let (h, l) ← scalarMul ah al ih il
  return (h, l)

abbrev Step := Nat × Nat × Nat × Nat × Nat

def stepResult (a : Point) (pos : Nat) : Step := (a.x.hi, a.x.lo, a.y.hi, a.y.lo, pos)

def absent (a : Point) := isZero a.x &&& isZero a.y

def finish (xh xl yh yl bxh bxl mh ml : Nat) : Nat × Nat × Nat × Nat :=
  let ax : F := ⟨xh, xl⟩
  let m : F := ⟨mh, ml⟩
  let x := sub (sub (sq m) ax) ⟨bxh, bxl⟩
  let y := sub (mul m (sub ax x)) ⟨yh, yl⟩
  (x.hi, x.lo, y.hi, y.lo)

def finite (off len pos xh xl yh yl bxh bxl byh byl : Nat) : View Step := do
  let a : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let b : Point := ⟨⟨bxh, bxl⟩, ⟨byh, byl⟩⟩
  let same := equal a.x b.x
  let num := selectF same (triple (sub (sq a.x) one)) (sub a.y b.y)
  let den := selectF same (twice a.y) (sub a.x b.x)
  let inv := field (← nextHint off len pos)
  require! equal (mul den inv) one == 1, stringPayload "bad inverse hint"
  let m := mul num inv
  let (nxh, nxl, nyh, nyl) := finish xh xl yh yl bxh bxl m.hi m.lo
  return (nxh, nxl, nyh, nyl, pos + 48)

def affine (off len pos xh xl yh yl bxh bxl byh byl : Nat) : View Step := do
  let a : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let b : Point := ⟨⟨bxh, bxl⟩, ⟨byh, byl⟩⟩
  let left := absent a
  let right := absent b
  let cancel := equal a.x b.x &&& (Adder.wiszero (equal a.y b.y) ||| isZero a.y)
  let mut out := stepResult (selectPoint left b (selectPoint right a infinity)) pos
  for _ in [:Adder.wiszero (left ||| right ||| cancel)] do
    out ← finite off len pos xh xl yh yl bxh bxl byh byl
  return out

def advance (off len pos : Nat) (a b : Point) : View Step :=
  affine off len pos a.x.hi a.x.lo a.y.hi a.y.lo b.x.hi b.x.lo b.y.hi b.y.lo

def getPoint (table : Array Nat) (i : Nat) : Point :=
  let k := i * 4
  ⟨⟨table[k]!, table[k+1]!⟩, ⟨table[k+2]!, table[k+3]!⟩⟩

def putPoint (table : Array Nat) (i : Nat) (a : Point) : Array Nat :=
  let k := i * 4
  let table := table.set! k a.x.hi
  let table := table.set! (k+1) a.x.lo
  let table := table.set! (k+2) a.y.hi
  table.set! (k+3) a.y.lo

-- Row i, column j holds iG+jQ. Operand order fixes the sign of every hint.
def precompute (off len xh xl yh yl : Nat) : View (Array Nat × Nat) := do
  let q : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let mut table := Array.replicate 256 0
  table := putPoint table 1 q
  let mut pos := 96
  for k in [2:64] do
    let step := if k < 8 then 1 else 8
    let base := selectPoint (Adder.wlt k 8) q g
    let a := getPoint table (k - step)
    let (x0, x1, y0, y1, cursor) ← advance off len pos a base
    pos := cursor
    table := putPoint table k ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩
  return (table, pos)

-- The Solidity schedule treats the high and low words separately. The high
-- word has leading zero bits. Bit 255 starts its own one-bit window.
def window (u : F) (j : Nat) : Nat :=
  let bits := (u.lo >>> j) ||| (u.hi >>> (Adder.wsub j 256))
  bits &&& Adder.choose (Adder.weq j 255) 1 7

def windowIndex (uh ul vh vl j : Nat) : Nat :=
  let active := Adder.weq (j % 3) (Adder.wlt 255 j)
  active * (8 * window ⟨uh, ul⟩ j + window ⟨vh, vl⟩ j)

def walk (off len uh ul vh vl : Nat) (table : Array Nat) (pos : Nat) :
    View (Nat × Nat × Nat) := do
  let mut acc := stepResult infinity pos
  for i in [:384] do
    let j := 383 - i
    let (xh, xl, yh, yl, cursor) := acc
    let a : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
    acc ← advance off len cursor a a
    let k := windowIndex uh ul vh vl j
    let (xh, xl, yh, yl, cursor) := acc
    acc ← advance off len cursor (getPoint table k) ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let (xh, xl, _, _, cursor) := acc
  return (xh, xl, cursor)

def doubleScalar (off len uh ul vh vl qx ql qy qt : Nat) : View (Nat × Nat) := do
  let (table, pos) ← precompute off len qx ql qy qt
  let (xh, xl, cursor) ← walk off len uh ul vh vl table pos
  require! cursor == len, stringPayload "unused inverse hints"
  return (xh, xl)

@[external]
def verifyP384SignatureWithHints [ChainCtx] (hash signature pubKey inverseHints : BytesSlice) : View Bool := do
  let (r, s, q) ← inputs signature pubKey
  let off := inverseHints.off
  let len := inverseHints.len
  let ok := valid r s q
  require! ok == 1 || len == 0, stringPayload "unused inverse hints"
  if ok == 0 then return false
  let h ← readHash hash
  let i ← nextHint off len 0
  let u ← Checked.lift (divide h.hi h.lo s.hi s.lo i.1 i.2)
  let j ← nextHint off len 48
  let v ← Checked.lift (divide r.hi r.lo s.hi s.lo j.1 j.2)
  let (xh, xl) ← doubleScalar off len u.1 u.2 v.1 v.2 q.x.hi q.x.lo q.y.hi q.y.lo
  let x : F := ⟨xh, xl⟩
  return (equal x r ||| equal x (plus r n)) == 1
