/-
`hashUpTo5(len, a0, a1, a2, a3, a4)`: the Poseidon2 sponge over two to five
field elements, as `Poseidon2T4.hashUpTo5` computes it. Poseidon2 over BN254
Fr, t = 4, d = 5, 8 full and 56 partial rounds.

Written as ordinary Lean functions of numbers, with the arithmetic of
`Plain.lean`: a state of four numbers, and a fold over each table of round
constants. This file and `Consts.lean` are the source the bytecode is
proved against.

The length goes in the capacity lane. The first three inputs are absorbed
and the state permuted; a length of four or five absorbs the rest and
permutes again. Any other length reverts with `InvalidHashLength()`. An
input that does not count for the length is absorbed as zero: it is
multiplied by the 0 or 1 of the comparison.

`permutation` is marked `@[plain_fn]`: its code is laid out once and each
use of it is a call. The second is one arm of a choice, so the code runs
it only for a length above three.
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

def sbox (x : Nat) : Nat :=
  let x2 := fmul x x
  fmul (fmul x2 x2) x

def fullRound (s : Lanes) (rc : Nat × Nat × Nat × Nat) : Lanes :=
  let (s0, s1, s2, s3) := s
  let (c0, c1, c2, c3) := rc
  externalLayer (sbox (fadd s0 c0), sbox (fadd s1 c1), sbox (fadd s2 c2), sbox (fadd s3 c3))

/-- S-box on lane 0, then the internal layer: each lane scaled by its
    diagonal entry plus the lane sum. -/
def partialRound (d : Lanes) (s : Lanes) (rc : Nat) : Lanes :=
  let (s0, s1, s2, s3) := s
  let (d0, d1, d2, d3) := d
  let x := sbox (fadd s0 rc)
  let sum := fadd (fadd x s1) (fadd s2 s3)
  (fadd (fmul x d0) sum, fadd (fmul s1 d1) sum, fadd (fmul s2 d2) sum, fadd (fmul s3 d3) sum)

/-- The permutation of four numbers, each read as its residue. A function
    of the kernel: laid out once, and called. -/
@[plain_fn] def permutation (a0 a1 a2 a3 : Nat) : Lanes :=
  let s := externalLayer (a0, a1, a2, a3)
  let s := rcFullFirst.foldl fullRound s
  let s := rcPartial.foldl (partialRound diag) s
  rcFullLast.foldl fullRound s

/-- The selector of `InvalidHashLength()`. -/
def invalidHashLength : Nat := 0x6f7b6c03

/-- The six arguments of a Solidity call
    `hashUpTo5(uint256,uint256,uint256,uint256,uint256,uint256)`. -/
def hashUpTo5 (len a0 a1 a2 a3 a4 : Nat) : Outcome :=
  .requireElse (wand (wlt 1 len) (wlt len 6)) invalidHashLength <|
  -- The first block: two inputs, a third from length three on, and the
  -- length times 2^64 in the capacity lane.
  let third := fmul (felt (wlt 2 len)) a2
  let capacity := fmul (felt len) (2 ^ 64)
  let (s0, s1, s2, s3) := permutation a0 a1 third capacity
  -- Up to three inputs are done. More absorb a fourth, and a fifth at length five.
  let short := wlt len 4
  let fifth := fmul (felt (weq len 5)) a4
  let (t0, _, _, _) := permutation (fadd s0 a3) (fadd s1 fifth) s2 s3
  .returns [choose short s0 t0]

plain_kernel hashUpTo5

end Poseidon2
