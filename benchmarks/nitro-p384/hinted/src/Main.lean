-- SPDX-License-Identifier: MIT
import Field384
set_option adder.coreOnly true
open Adder.Core hiding call
open Adder.Surface Field384
open scoped Adder.Surface.WordOps
set_option adder.closedFrames true

-- Base consumes two inverses of s, then one field inverse per nontrivial
-- addition or doubling. The cursor counts bytes relative to the hint slice.
def nextHint (off len pos : Nat) : View (Nat × Nat) :=
  seq (m := View) (req (pos + 48 <= len) (stringPayload "inverse hint underflow")) fun _ =>
  seq (read384 (off + pos)) fun value =>
  ret (pair value)

def divide (ah al sh sl ih il : Nat) : View (Nat × Nat) :=
  seq (scalarMul sh sl ih il) fun check =>
  seq (m := View) (req (equal (field check) one == 1) (stringPayload "bad inverse hint")) fun _ =>
  seq (scalarMul ah al ih il) fun (h, l) =>
  ret (h, l)

abbrev Step := Nat × Nat × Nat × Nat × Nat

def stepResult (a : Point) (pos : Nat) : Step := (a.x.hi, a.x.lo, a.y.hi, a.y.lo, pos)

@[adder_pure] def absent (a : Point) := isZero a.x &&& isZero a.y

def finish (xh xl yh yl bxh bxl mh ml : Nat) : Nat × Nat × Nat × Nat :=
  let ax : F := ⟨xh, xl⟩
  let m : F := ⟨mh, ml⟩
  let x := sub (sub (sq m) ax) ⟨bxh, bxl⟩
  let y := sub (mul m (sub ax x)) ⟨yh, yl⟩
  (x.hi, x.lo, y.hi, y.lo)

def finite (off len pos xh xl yh yl bxh bxl byh byl : Nat) : View Step :=
  let a : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let b : Point := ⟨⟨bxh, bxl⟩, ⟨byh, byl⟩⟩
  let same := equal a.x b.x
  let num := selectF same (triple (sub (sq a.x) one)) (sub a.y b.y)
  let den := selectF same (twice a.y) (sub a.x b.x)
  seq (nextHint off len pos) fun hint =>
  let inv := field hint
  seq (m := View) (req (equal (mul den inv) one == 1) (stringPayload "bad inverse hint")) fun _ =>
  let m := mul num inv
  let (nxh, nxl, nyh, nyl) := finish xh xl yh yl bxh bxl m.hi m.lo
  ret (nxh, nxl, nyh, nyl, pos + 48)

def affine (off len pos xh xl yh yl bxh bxl byh byl : Nat) : View Step :=
  let a : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  let b : Point := ⟨⟨bxh, bxl⟩, ⟨byh, byl⟩⟩
  let left := absent a
  let right := absent b
  let cancel := equal a.x b.x &&& (Adder.wiszero (equal a.y b.y) ||| isZero a.y)
  let out := stepResult (selectPoint left b (selectPoint right a infinity)) pos
  seq (m := View) (forLoop (Adder.wiszero (left ||| right ||| cancel)) out fun _ _ =>
    seq (finite off len pos xh xl yh yl bxh bxl byh byl) fun next => ret (.cont next)) fun result => ret result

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
def precompute (off len xh xl yh yl : Nat) : View (Array Nat × Nat) :=
  let q : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
  seq (m := View) (arrNew 256 0) fun table =>
  let table := putPoint table 1 q
  seq (m := View) (forLoop 62 (table, 96) fun j (table, pos) =>
    let k := j + 2
    let step := if k < 8 then 1 else 8
    let base := selectPoint (Adder.wlt k 8) q g
    let a := getPoint table (k - step)
    seq (advance off len pos a base) fun (x0, x1, y0, y1, cursor) =>
      ret (.cont (putPoint table k ⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩, cursor))) fun result => ret result

-- The Solidity schedule treats the high and low words separately. The high
-- word has leading zero bits. Bit 255 starts its own one-bit window.
def window (u : F) (j : Nat) : Nat :=
  let bits := (u.lo >>> j) ||| (u.hi >>> (Adder.wsub j 256))
  bits &&& Adder.choose (Adder.weq j 255) 1 7

def windowIndex (uh ul vh vl j : Nat) : Nat :=
  let active := Adder.weq (j % 3) (Adder.wlt 255 j)
  active * (8 * window ⟨uh, ul⟩ j + window ⟨vh, vl⟩ j)

def walk (off len uh ul vh vl : Nat) (table : Array Nat) (pos : Nat) :
    View (Nat × Nat × Nat) :=
  seq (m := View) (forLoop 384 (stepResult infinity pos) fun i acc =>
    let j := 383 - i
    let (xh, xl, yh, yl, cursor) := acc
    let a : Point := ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩
    seq (advance off len cursor a a) fun (xh, xl, yh, yl, cursor) =>
      let k := windowIndex uh ul vh vl j
      seq (advance off len cursor (getPoint table k) ⟨⟨xh, xl⟩, ⟨yh, yl⟩⟩) fun next =>
        ret (.cont next)) fun (xh, xl, _, _, cursor) =>
    ret (xh, xl, cursor)

def doubleScalar (off len uh ul vh vl qx ql qy qt : Nat) : View (Nat × Nat) :=
  adder_do
    let (table, pos) ← precompute off len qx ql qy qt
    let (xh, xl, cursor) ← walk off len uh ul vh vl table pos
    require! cursor == len, stringPayload "unused inverse hints"
    return (xh, xl)

@[external]
def verifyP384SignatureWithHints (hash signature pubKey inverseHints : BytesSlice) : View Bool :=
  seq (inputs signature pubKey) fun (r, s, q) =>
  let off := inverseHints.off
  let len := inverseHints.len
  let ok := valid r s q
  seq (m := View) (req (ok == 1 || len == 0) (stringPayload "unused inverse hints")) fun _ =>
  branch (ok = 0) (ret false) <|
  seq (readHash hash) fun h =>
  seq (nextHint off len 0) fun i =>
  seq (divide h.hi h.lo s.hi s.lo i.1 i.2) fun u =>
  seq (nextHint off len 48) fun j =>
  seq (divide r.hi r.lo s.hi s.lo j.1 j.2) fun v =>
  seq (doubleScalar off len u.1 u.2 v.1 v.2 q.x.hi q.x.lo q.y.hi q.y.lo) fun (xh, xl) =>
  let x : F := ⟨xh, xl⟩
  branch ((equal x r ||| equal x (plus r n)) = 1) (ret true) (ret false)
