import Tables
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View
open scoped Adder.Surface.WordOps

@[adder_pure] private abbrev highMask := laneMask <<< 128
@[adder_pure] private abbrev bothRows : Nat := 1 + (1 <<< 128)
@[adder_pure] private abbrev duplicate : Nat := 1 + (1 <<< 64)

@[adder_pure] private def chi (x y z : Nat) := x ^^^ (Adder.wnot y &&& z)

-- Rows 0/1 and 2/3 share a word by column. The intervening 64-bit
-- gaps let multiplication by 2^64 + 1 duplicate both lanes at once.
-- Select the rotated 64-bit windows in their new pi positions. Chi
-- then runs on both rows simultaneously. Row 4 occupies its own words.
structure Lanes where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  a8 : Nat
  a9 : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat

@[adder_pure] private def keccakRound (s : Lanes) (rc : Nat) : Lanes :=
  let p0 := s.a0 ^^^ s.a5
  let c0 := p0 ^^^ (p0 >>> 128) ^^^ s.a10
  let p1 := s.a1 ^^^ s.a6
  let c1 := p1 ^^^ (p1 >>> 128) ^^^ s.a11
  let p2 := s.a2 ^^^ s.a7
  let c2 := p2 ^^^ (p2 >>> 128) ^^^ s.a12
  let p3 := s.a3 ^^^ s.a8
  let c3 := p3 ^^^ (p3 >>> 128) ^^^ s.a13
  let p4 := s.a4 ^^^ s.a9
  let c4 := p4 ^^^ (p4 >>> 128) ^^^ s.a14
  let d0 := (c4 ^^^ ((c1 * duplicate) >>> 63)) &&& laneMask
  let e0 := d0 * bothRows
  let x10 := (s.a10 ^^^ d0) * duplicate
  let x5 := (s.a5 ^^^ e0) * duplicate
  let x0 := (s.a0 ^^^ e0) * duplicate
  let d2 := (c1 ^^^ ((c3 * duplicate) >>> 63)) &&& laneMask
  let e2 := d2 * bothRows
  let x12 := (s.a12 ^^^ d2) * duplicate
  let x7 := (s.a7 ^^^ e2) * duplicate
  let x2 := (s.a2 ^^^ e2) * duplicate
  let d4 := (c3 ^^^ ((c0 * duplicate) >>> 63)) &&& laneMask
  let e4 := d4 * bothRows
  let x14 := (s.a14 ^^^ d4) * duplicate
  let x9 := (s.a9 ^^^ e4) * duplicate
  let x4 := (s.a4 ^^^ e4) * duplicate
  let d1 := (c0 ^^^ ((c2 * duplicate) >>> 63)) &&& laneMask
  let e1 := d1 * bothRows
  let x11 := (s.a11 ^^^ d1) * duplicate
  let x6 := (s.a6 ^^^ e1) * duplicate
  let x1 := (s.a1 ^^^ e1) * duplicate
  let d3 := (c2 ^^^ ((c4 * duplicate) >>> 63)) &&& laneMask
  let e3 := d3 * bothRows
  let x13 := (s.a13 ^^^ d3) * duplicate
  let x8 := (s.a8 ^^^ e3) * duplicate
  let x3 := (s.a3 ^^^ e3) * duplicate
  let b0 := (x0 &&& laneMask) ||| ((x3 <<< 92) &&& highMask)
  let b1 := ((x1 >>> 148) &&& laneMask) ||| ((x4 >>> 44) &&& highMask)
  let b2 := ((x7 >>> 21) &&& laneMask) ||| ((x5 <<< 67) &&& highMask)
  let b3 := ((x8 >>> 171) &&& laneMask) ||| ((x6 >>> 19) &&& highMask)
  let b4 := ((x14 >>> 50) &&& laneMask) ||| ((x12 <<< 125) &&& highMask)
  let v0 := chi b0 b1 b2 ^^^ rc
  let v1 := chi b1 b2 b3
  let v2 := chi b2 b3 b4
  let v3 := chi b3 b4 b0
  let v4 := chi b4 b0 b1
  let b0 := ((x1 >>> 63) &&& laneMask) ||| ((x4 <<< 91) &&& highMask)
  let b1 := ((x2 >>> 186) &&& laneMask) ||| ((x0 >>> 28) &&& highMask)
  let b2 := ((x8 >>> 39) &&& laneMask) ||| ((x6 <<< 74) &&& highMask)
  let b3 := ((x9 >>> 184) &&& laneMask) ||| ((x7 >>> 49) &&& highMask)
  let b4 := ((x10 >>> 46) &&& laneMask) ||| ((x13 <<< 120) &&& highMask)
  let v5 := chi b0 b1 b2
  let v6 := chi b1 b2 b3
  let v7 := chi b2 b3 b4
  let v8 := chi b3 b4 b0
  let v9 := chi b4 b0 b1
  let b0 := ((x2 >>> 2) &&& laneMask)
  let b1 := ((x3 >>> 137) &&& laneMask)
  let b2 := ((x9 >>> 25) &&& laneMask)
  let b3 := ((x5 >>> 151) &&& laneMask)
  let b4 := ((x11 >>> 62) &&& laneMask)
  let v10 := chi b0 b1 b2
  let v11 := chi b1 b2 b3
  let v12 := chi b2 b3 b4
  let v13 := chi b3 b4 b0
  let v14 := chi b4 b0 b1
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩

-- Pair adjacent rounds explicitly so all three permutations share
-- the same loop shape and the same order of round constants.
def rounds (input : Lanes) : View Lanes := adder_do
  let mut s := input
  -- Each pair reads two consecutive entries of the 24-word table.
  unchecked do
    for j in [0:roundCount/2] do
      let mid := keccakRound s roundConstants[2*j]
      s := keccakRound mid roundConstants[2*j+1]
    return s

@[adder_pure] def zeroState : Lanes := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

-- XOR the 17 rate lanes. Rows 0 and 1 share the first five words.
-- Row 3 contributes only its first two lanes. The rest is capacity.
@[adder_pure] def absorb (s : Lanes) (a b c d e f g h i j k l m n o p q : Nat) : Lanes :=
  ⟨s.a0 ^^^ a ^^^ (f <<< 128), s.a1 ^^^ b ^^^ (g <<< 128),
   s.a2 ^^^ c ^^^ (h <<< 128), s.a3 ^^^ d ^^^ (i <<< 128),
   s.a4 ^^^ e ^^^ (j <<< 128), s.a5 ^^^ k ^^^ (p <<< 128),
   s.a6 ^^^ l ^^^ (q <<< 128), s.a7 ^^^ m, s.a8 ^^^ n, s.a9 ^^^ o,
   s.a10, s.a11, s.a12, s.a13, s.a14⟩
