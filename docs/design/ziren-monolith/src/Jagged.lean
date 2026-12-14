import Chips
import Monomials
open Adder Adder.Prelude E4 FS
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option adder.kernelSeconds 24

namespace PCS

@[plain_fn] def makeBasis (input : Array Nat) (dst point n : Word) : May (Array Nat) := do
  let mut s := input
  s[dst] := 1
  for i in [0:(n &&& 15)] do
    let step := 1 <<< i
    let x := s[point+i]!
    for j in [0:(step &&& 1023)] do
      let a := s[dst+j]!
      let b := Fold.mul x a
      s[dst+j] := Fold.minus a b
      s[dst+j+step] := b
  return s

-- The two halves of the tensor use 163 and 402 openings. Skip slot 163.
@[plain_fn] def tensor (p scratch : Array Nat) : May (Array Nat) := do
  let mut initial := scratch
  for j in [0:(10+(p.size &&& 3))] do
    initial[j] := p[891+j]!
  for j in [0:(51+(p.size &&& 3))] do
    initial[2048+j] := p[840+j]!
  let mut s := initial
  s[1024] := 1
  for i in [0:(10+(p.size &&& 3))] do
    -- Traverse from the highest bit down. Only prefixes of the
    -- 567 requested weights need children. Descend in place.
    let x := s[9-i]!
    let count := 1 + (566 >>> (10-i))
    for j in [0:(count &&& 511)] do
      let idx := count-1-j
      let a := s[1024+idx]!
      let b := Fold.mul x a
      s[1024+2*idx] := Fold.minus a b
      s[1025+2*idx] := b
  for i in [0:(567+(p.size &&& 3))] do
    let dst := (tensorSlots[i / 25]! >>> (10*(i % 25))) &&& 1023
    s[dst] := s[1024+i]!
  let starts : Array Nat := #[46298,47570,49418,50066,50698,57154,57770,
    46938,48210,49610,50130,51482,57314,57898]
  let sizes : Array Nat := #[40,40,12,4,49,10,8,12,48,1,8,327,1,5]
  let mut total := 0
  let mut pos := 1024
  for i in [0:(14+(p.size &&& 3))] do
    pos := pos+weq i 7
    for j in [0:(sizes[i]! &&& 511)] do
      total := Fold.plus total (Fold.mul s[pos+j]! (p[((starts[i]!-44538) >>> 4)+j]!))
    pos := pos+sizes[i]!
  s[9] := total
  return s

@[plain_fn] def tables (input : Array Nat) : May (Array Nat) := do
  let mut s := input
  let sizes : Array Nat := #[56,176,136,80]
  let mut pos := 0
  for i in [0:(4+(s.size &&& 3))] do
    for j in [0:(5+(s.size &&& 3))] do
      s[1040+j] := s[2049+5*i+j]!
      s[1045+j] := s[2074+5*i+j]!
    let a ← makeBasis s 1050 1040 5
    let b ← makeBasis a 1082 1045 5
    s := b
    for j in [0:(sizes[i]! &&& 255)] do
      let k := pos+j
      let row := joins[k / 24]! >>> (10*(k % 24))
      s[590+k] := Fold.mul s[1050+(row &&& 31)]! s[1082+((row >>> 5) &&& 31)]!
    pos := pos+sizes[i]!
  return s

-- The first makeBasis index is common to a whole bucket. Seven
-- remaining selectors fit in a word, with ten bits for the weight
-- and eight for each of the other three indices.
@[plain_fn] def bucket (s : Array Nat) (start count : Word) : May Nat := do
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
    ac := ac + wmulmod a c modulus
    bd := bd + wmulmod b d modulus
    both := both + wmulmod (a+b) (c+d) modulus
  let cross := both-ac-bd
  let z0 := wmod ((ac &&& wide) + 3 * (bd >>> 128)) prime
  let z1 := wmod (cross &&& wide) prime
  let z2 := wmod ((ac >>> 128) + (bd &&& wide)) prime
  let z3 := wmod (cross >>> 128) prime
  return z0 + (z1 <<< 32) + (z2 <<< 64) + (z3 <<< 96)


@[plain_fn] def walk (input : Array Nat) : May Nat := do
  let s ← tables input
  let mut acc := 0
  let mut pos := 0
  for i in [0:(49+(s.size &&& 3))] do
    let n := bucketSizes[i]!
    let term ← bucket s pos n
    acc := Fold.plus acc (Fold.mul term s[590+i]!)
    pos := pos+n
  acc := Fold.mul acc (Fold.minus 1 (s[2048]!))
  for i in [0:(9+(s.size &&& 3))] do
    let selectAt := choose (wlt i 5) 2069 2089
    acc := Fold.mul acc (Fold.minus 1 (s[selectAt+i]!))
  return acc
@[plain_fn] def evaluate (p : Array Nat) : May (Array Nat) := do
  let t ← tensor p (zeros 2100)
  let v := t[9]!
  let w ← walk t
  return (p.set! 0 v).set! 1 w
@[plain_fn] def answers (s : Array Nat) := (s[0]!,s[1]!)
end PCS
