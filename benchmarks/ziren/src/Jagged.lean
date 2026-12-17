import Chips
import Monomials
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (choose weq wlt wmod wdiv)
open E4 FS
set_option maxRecDepth 32000

namespace PCS

def makeBasis (input : Array Nat) (dst point n : Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    s[dst] := 1
    for i in [0:n] do
      let step := 1 <<< i
      for j in [0:(step &&& 1023)] do
        let x := s[point+i]
        let a := s[dst+j]
        let b := Fold.mul x a
        s[dst+j] := E4.sub a b
        s[dst+j+step] := b
    return s

-- Accumulate products before the four reductions. Each 128-bit lane
-- sums at most 565 terms below 2^66, so no carry crosses the midpoint.
@[adder_pure] def finishDot (ac bd both : Nat) :=
  let cross := both-ac-bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)

-- The two halves of the tensor use 163 and 402 openings. Skip slot 163.
def tensor (p scratch : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    -- Slots 0..9 hold challenges, 10..577 hold tensor weights.
    -- The join tables end at 1113, followed by the 51 point values.
    let mut s := scratch
    for j in [0:10] do
      s[Scratch.challenge j] := p[Tensor.challenge j]
    for j in [0:51] do
      s[Scratch.point j] := p[Tensor.point j]
    s[Scratch.weights 0] := 1
    for i in [0:10] do
      -- Traverse from the highest bit down. Only prefixes of the
      -- 567 requested weights need children. Descend in place.
      let count := 1 + (566 >>> (10-i))
      for j in [0:count] do
        let x := s[Scratch.challenge 9-i]
        let idx := count-1-j
        let a := s[Scratch.weights idx]
        let b := Fold.mul x a
        s[Scratch.weights (2*idx)] := E4.sub a b
        s[Scratch.weights 1+2*idx] := b
    let starts : Array Nat := #[46298,47570,49418,50066,50698,57154,57770,
      46938,48210,49610,50130,51482,57314,57898]
    let sizes : Array Nat := #[40,40,12,4,49,10,8,12,48,1,8,327,1,5]
    let mut ac := 0
    let mut bd := 0
    let mut both := 0
    let mut pos := Scratch.weights 0
    for i in [0:14] do
      pos := pos+weq i 7
      let offset := (starts[i]-openingBase) >>> 4
      for j in [0:(sizes[i] &&& 511)] do
        let (a,b) := splitPair s[pos+j]
        let (c,d) := splitPair p[offset+j]
        let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
        ac := ac + mulmod a c modulus
        bd := bd + mulmod b d modulus
        both := both + mulmod (a+b) (c+d) modulus
      pos := pos+sizes[i]
    s[Joined.total] := finishDot ac bd both
    return s

def tables (input : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let mut s := input
    let sizes : Array Nat := #[56,176,136,80]
    let mut pos := 0
    for i in [0:4] do
      for j in [0:5] do
        s[Scratch.pointA j] := s[Scratch.point 1+5*i+j]
        s[Scratch.pointB j] := s[Scratch.point 26+5*i+j]
      s ← makeBasis s (Scratch.basisA 0) (Scratch.pointA 0) 5
      s ← makeBasis s (Scratch.basisB 0) (Scratch.pointB 0) 5
      for j in [0:(sizes[i] &&& 255)] do
        let k := pos+j
        let row := joins[k / 24] >>> (10*(k % 24))
        s[Scratch.joins k] := Fold.mul s[Scratch.basisA (row &&& 31)] s[Scratch.basisB ((row >>> 5) &&& 31)]
      pos := pos+sizes[i]
    return s

-- The first makeBasis index is common to a whole bucket. Seven
-- remaining selectors fit in a word, with ten bits for the weight
-- and eight for each of the other three indices.
def bucket (s : Array Nat) (start count : Nat) : View Nat := adder_do
  unchecked do
    let mut ac := 0
    let mut bd := 0
    let mut both := 0
    for j in [0:count] do
      let i := start+j
      let row := monomials[wdiv i 7] >>> (34*wmod i 7)
      let x := s[row &&& 1023]
      let u := s[Joined.second ((row >>> 10) &&& 255)]
      let v := s[Joined.third ((row >>> 18) &&& 255)]
      let w := s[Joined.fourth ((row >>> 26) &&& 255)]
      let (a,b) := splitPair (Fold.mul x u)
      let (c,d) := splitPair (Fold.mul v w)
      let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
      ac := ac + mulmod a c modulus
      bd := bd + mulmod b d modulus
      both := both + mulmod (a+b) (c+d) modulus
    return finishDot ac bd both

def walk (input : Array Nat) : View (Nat × Nat) := adder_do
  unchecked do
    let s ← tables input
    let mut acc := 0
    let mut pos := 0
    for i in [0:49] do
      let n := bucketSizes[i]
      let term ← bucket s pos n
      acc := E4.add acc (Fold.mul term s[Joined.first i])
      pos := pos+n
    acc := Fold.mul acc (Fold.minus 1 (s[Scratch.point 0]))
    for i in [0:9] do
      let selectAt := choose (wlt i 5) (Scratch.point 21) (Scratch.point 41)
      acc := Fold.mul acc (Fold.minus 1 (s[selectAt+i]))
    -- tables preserves the tensor sum in slot 9.
    return (s[Joined.total], acc)

def evaluate (p : Array Nat) : View (Array Nat) := adder_do
  unchecked do
    let t ← tensor p Scratch.zeros
    let (v,w) ← walk t
    let mut result := p
    result[Tensor.total] := v
    result[Tensor.walked] := w
    return result

@[plain_fn] def answers (s : Array Nat) := (s[Tensor.total]!,s[Tensor.walked]!)
end PCS
