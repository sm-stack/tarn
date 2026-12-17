import Tables
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps

-- Forward lanes are z₀..z₃ and c, inverse lanes are the four output rows.
@[adder_pure] abbrev rep5 : Nat := 1 + (1 <<< 51) + (1 <<< 102) + (1 <<< 153) + (1 <<< 204)
@[adder_pure] abbrev rep4 : Nat := 1 + (1 <<< 64) + (1 <<< 128) + (1 <<< 192)
@[adder_pure] private abbrev rootMask : Nat := 0x7fffff
@[adder_pure] private abbrev fieldBits : Nat := 55
@[adder_pure] private abbrev bias : Nat := rep5 * (3 * Q)

-- Shoup multiplication. Truncating the reciprocal to 25 bits keeps both
-- products in 51 bits for x < 8Q. The result is below 3Q per lane.
@[adder_pure] private def mul5 (x root : Nat) :=
  let w := root &&& rootMask
  let t := (root >>> 30) &&& 0x1ffffff
  x*w - ((((x*t) >>> 25) &&& (rep5*0x3ffffff))*Q)

-- Fold the unmultiplied inputs below 1.01Q before each pair of layers.
@[adder_pure] private def fold5 (x : Nat) := x - ((x >>> 23) &&& (rep5*7))*Q

-- Inverse biased differences are below 256Q. A 32-bit reciprocal
-- gives a result below 2Q, including for the final 1/N scaling.
@[adder_pure] def mul4 (x root : Nat) :=
  let w := root &&& rootMask
  let t := (root >>> 23) &&& 0xffffffff
  x*w - ((((x*t) >>> 32) &&& (rep4*0xffffffff))*Q)

-- FIPS 204 Algorithm 41, two Cooley-Tukey layers per pass. Insert
-- two zero bits at shift to find the first of four butterfly indices.
-- Thus i+3*d ≤ 255 in both transforms. Making the eight-bit range
-- explicit lets the layout pass prove the read and write bounds.
def forward (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut p := input
    for stage in [0:4] do
      let shift := 6 - 2*stage
      let start := ((1 <<< (2*stage))-1)/3
      for j in [0:64] do
        let group := j >>> shift
        let r := roots[start+group]
        let d := 1 <<< shift
        let i := (j + 3*(group <<< shift)) &&& (N-1)
        let i1 := (i+d) &&& (N-1)
        let i2 := (i1+d) &&& (N-1)
        let i3 := (i2+d) &&& (N-1)
        let a := fold5 p[i]
        let b := fold5 p[i1]
        let c := mul5 p[i2] r
        let e := mul5 p[i3] r
        let l := mul5 (b+e) (r >>> fieldBits)
        let h := mul5 (b+bias-e) (r >>> (2*fieldBits))
        p[i] := a+c+l
        p[i1] := a+c+bias-l
        p[i2] := a+bias-c+h
        p[i3] := a+bias-c+bias-h
    return p

-- Each row uses four ExpandA polynomials and NTT(2^D * t1) from the
-- authenticated prepared key. A multiple of Q prevents subtraction wrap.
private def dot (a t v : Nat) : View Nat := adder_do
  let mask := 0x3ffffff
  let z0 := v &&& mask
  let z1 := (v >>> 51) &&& mask
  let z2 := (v >>> 102) &&& mask
  let z3 := (v >>> 153) &&& mask
  let c := v >>> 204
  let lo := (← readU32 a)*z0 + (← readU32 (a+polyBytes))*z1
  let hi := (← readU32 (a+2*polyBytes))*z2 + (← readU32 (a+3*polyBytes))*z3
  return (lo + hi + Q * (1 <<< 28) - (← readU32 t)*c) % Q

def matrix (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut p := input
    for i in [0:N] do
      -- Eight little-index-first fields in each big-endian key word.
      let offset := (i ^^^ 7) * 4
      let a := matrixOffset + offset
      let t := trBytes + offset
      let v := p[i]
      let r0 ← dot a t v
      let r1 ← dot (a+rowBytes) (t+polyBytes) v
      let r2 ← dot (a+2*rowBytes) (t+2*polyBytes) v
      let r3 ← dot (a+3*rowBytes) (t+3*polyBytes) v
      p[i] := r0 ||| (r1 <<< 64) ||| (r2 <<< 128) ||| (r3 <<< 192)
    return p

-- Algorithm 42, Gentleman-Sande in reverse order. Swap the children
-- and reverse each difference to absorb the minus sign in the root.
def inverse (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut p := input
    for stage in [0:4] do
      let shift := 2*stage
      let last := ((1 <<< (8-shift))-1)/3 - 1
      let delta := (rep4 * Q) <<< shift
      for j in [0:64] do
        let group := j >>> shift
        let r := roots[last-group]
        let d := 1 <<< shift
        let i := (j + 3*(group <<< shift)) &&& (N-1)
        let i1 := (i+d) &&& (N-1)
        let i2 := (i1+d) &&& (N-1)
        let i3 := (i2+d) &&& (N-1)
        let a := p[i]
        let b := p[i1]
        let c := p[i2]
        let e := p[i3]
        let l := mul4 (b+delta-a) (r >>> (2*fieldBits))
        let h := mul4 (e+delta-c) (r >>> fieldBits)
        p[i] := a+b+c+e
        p[i1] := l+h
        p[i2] := mul4 (c+e+2*delta-a-b) r
        p[i3] := mul4 (h+2*delta-l) r
    return p
