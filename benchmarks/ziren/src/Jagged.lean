import Chips
import Monomials
open Adder.Surface Adder.Surface.View Ziren
open Adder (choose weq wlt wmod wdiv)
open E4 FS
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace PCS

def makeBasis (input : Array Nat) (dst point n : Nat) : View (Array Nat) := do
  let mut s := input
  s := s.set! dst 1
  for i in [0:(n &&& 15)] do
    let step := 1 <<< i
    for j in [0:(step &&& 1023)] do
      let x := s[point+i]!
      let a := s[dst+j]!
      let b := Fold.mul x a
      s := s.set! (dst+j) (Fold.minus a b)
      s := s.set! (dst+j+step) b
  return s

-- Accumulate products before the four reductions. Each 128-bit lane
-- sums at most 565 terms below 2^66, so no carry crosses the midpoint.
def finishDot (ac bd both : Nat) :=
  let cross := both-ac-bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)

-- The two halves of the tensor use 163 and 402 openings. Skip slot 163.
def tensor (p scratch : Array Nat) : View (Array Nat) := do
  -- Slots 0..9 hold challenges, 10..577 hold tensor weights.
  -- The join tables end at 1113, followed by the 51 point values.
  let mut initial := scratch
  for j in [0:(localCount 10 p.size)] do
    initial := initial.set! j (p[891+j]!)
  for j in [0:(localCount 51 p.size)] do
    initial := initial.set! (1114+j) (p[840+j]!)
  let mut s := initial
  s := s.set! 10 1
  for i in [0:(localCount 10 p.size)] do
    -- Traverse from the highest bit down. Only prefixes of the
    -- 567 requested weights need children. Descend in place.
    let count := 1 + (566 >>> (10-i))
    for j in [0:(count &&& 511)] do
      let x := s[9-i]!
      let idx := count-1-j
      let a := s[10+idx]!
      let b := Fold.mul x a
      s := s.set! (10+2*idx) (Fold.minus a b)
      s := s.set! (11+2*idx) b
  let starts : Array Nat := #[46298,47570,49418,50066,50698,57154,57770,
    46938,48210,49610,50130,51482,57314,57898]
  let sizes : Array Nat := #[40,40,12,4,49,10,8,12,48,1,8,327,1,5]
  let mut ac := 0
  let mut bd := 0
  let mut both := 0
  let mut pos := 10
  for i in [0:(localCount 14 p.size)] do
    pos := pos+weq i 7
    let offset := (starts[i]!-openingBase) >>> 4
    for j in [0:(sizes[i]! &&& 511)] do
      let (a,b) := splitPair s[pos+j]!
      let (c,d) := splitPair p[offset+j]!
      let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
      ac := ac + mulmod a c modulus
      bd := bd + mulmod b d modulus
      both := both + mulmod (a+b) (c+d) modulus
    pos := pos+sizes[i]!
  s := s.set! 9 (finishDot ac bd both)
  return s

def tables (input : Array Nat) : View (Array Nat) := do
  let mut s := input
  let sizes : Array Nat := #[56,176,136,80]
  let mut pos := 0
  for i in [0:(localCount 4 s.size)] do
    for j in [0:(localCount 5 s.size)] do
      s := s.set! (1040+j) (s[1115+5*i+j]!)
      s := s.set! (1045+j) (s[1140+5*i+j]!)
    let a ← makeBasis s 1050 1040 5
    let b ← makeBasis a 1082 1045 5
    s := b
    for j in [0:(sizes[i]! &&& 255)] do
      let k := pos+j
      let row := joins[k / 24]! >>> (10*(k % 24))
      s := s.set! (590+k) (Fold.mul s[1050+(row &&& 31)]! s[1082+((row >>> 5) &&& 31)]!)
    pos := pos+sizes[i]!
  return s

-- The first makeBasis index is common to a whole bucket. Seven
-- remaining selectors fit in a word, with ten bits for the weight
-- and eight for each of the other three indices.
def bucket (s : Array Nat) (start count : Nat) : View Nat := do
  let mut ac := 0
  let mut bd := 0
  let mut both := 0
  for j in [0:(count &&& 127)] do
    let i := start+j
    let row := monomials[wdiv i 7]! >>> (34*wmod i 7)
    let x := s[row &&& 1023]!
    let u := s[646+((row >>> 10) &&& 255)]!
    let v := s[822+((row >>> 18) &&& 255)]!
    let w := s[958+((row >>> 26) &&& 255)]!
    let (a,b) := splitPair (Fold.mul x u)
    let (c,d) := splitPair (Fold.mul v w)
    let modulus := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
    ac := ac + mulmod a c modulus
    bd := bd + mulmod b d modulus
    both := both + mulmod (a+b) (c+d) modulus
  return finishDot ac bd both

def walk (input : Array Nat) : View (Nat × Nat) := do
  let s ← tables input
  let mut acc := 0
  let mut pos := 0
  for i in [0:(localCount 49 s.size)] do
    let n := bucketSizes[i]!
    let term ← bucket s pos n
    acc := Fold.plus acc (Fold.mul term s[590+i]!)
    pos := pos+n
  acc := Fold.mul acc (Fold.minus 1 (s[1114]!))
  for i in [0:(localCount 9 s.size)] do
    let selectAt := choose (wlt i 5) 1135 1155
    acc := Fold.mul acc (Fold.minus 1 (s[selectAt+i]!))
  -- tables preserves the tensor sum in slot 9.
  return (s[9]!, acc)

def evaluate (p : Array Nat) : View (Array Nat) := do
  let t ← tensor p (Array.replicate 1166 (0 : Nat))
  let (v,w) ← walk t
  return (p.set! 0 v).set! 1 w

def answers (s : Array Nat) := (s[0]!,s[1]!)
end PCS
