/-
The Poseidon2 permutation once more, as ordinary Lean functions of numbers:
the layers and the rounds of `Source.lean`, written with the arithmetic of
`Plain.lean`, a state of four numbers, and a fold over each table of round
constants. `plain_kernel` reads `permutePlain` as a kernel, with every
round written out.

This file is the source its bytecode is proved against. That it is the
permutation of `Source.lean` is not proved: the two are compiled apart.
-/
import Adder.Read
import Poseidon2.Consts

open Adder

namespace Poseidon2

abbrev Lanes := Nat × Nat × Nat × Nat

/-- External linear layer. -/
def externalLayer (s : Lanes) : Lanes :=
  let (a0, a1, a2, a3) := s
  let t0 := fadd a0 a1
  let t1 := fadd a2 a3
  let t2 := fadd (fadd a1 a1) t1
  let t3 := fadd (fadd a3 a3) t0
  let d1 := fadd t1 t1
  let t4 := fadd (fadd d1 d1) t3
  let d0 := fadd t0 t0
  let t5 := fadd (fadd d0 d0) t2
  (fadd t3 t5, t5, fadd t2 t4, t4)

def fifth (x : Nat) : Nat :=
  let x2 := fmul x x
  fmul (fmul x2 x2) x

def fullRoundPlain (s : Lanes) (rc : Nat × Nat × Nat × Nat) : Lanes :=
  let (s0, s1, s2, s3) := s
  let (c0, c1, c2, c3) := rc
  externalLayer (fifth (fadd s0 c0), fifth (fadd s1 c1), fifth (fadd s2 c2), fifth (fadd s3 c3))

/-- S-box on lane 0, then the internal layer: each lane scaled by its
    diagonal entry plus the lane sum. -/
def partialRoundPlain (d : Lanes) (s : Lanes) (rc : Nat) : Lanes :=
  let (s0, s1, s2, s3) := s
  let (d0, d1, d2, d3) := d
  let x := fifth (fadd s0 rc)
  let sum := fadd (fadd x s1) (fadd s2 s3)
  (fadd (fmul x d0) sum, fadd (fmul s1 d1) sum, fadd (fmul s2 d2) sum, fadd (fmul s3 d3) sum)

/-- The permutation of four numbers: the four arguments of a Solidity call
    `permute(uint256,uint256,uint256,uint256)`, each read as its residue. -/
def permutePlain (a0 a1 a2 a3 : Nat) : List Nat :=
  let s := externalLayer (a0, a1, a2, a3)
  let s := rcFullFirst.foldl fullRoundPlain s
  let s := rcPartial.foldl (partialRoundPlain diag) s
  let (o0, o1, o2, o3) := rcFullLast.foldl fullRoundPlain s
  [o0, o1, o2, o3]

plain_kernel permutePlain

end Poseidon2
