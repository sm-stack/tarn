/-
Poseidon over the BN254 scalar field with a state of four (T4): the hash of
three numbers that circom's library computes, and `PoseidonT4.hash` of
poseidon-solidity with it. Eight full rounds, four before and four after 56
partial ones, each as in `T3.lean` with a matrix of sixteen entries.

Written as ordinary Lean functions and read as a kernel by `plain_kernel`.
This file, `SBox.lean` and `Consts.lean` are the source the bytecode is
proved against. That it is the hash of the Poseidon paper for these
parameters is not proved: it agrees with the deployed library on the inputs
the example's check runs.
-/
import Adder.Read
import Poseidon.Consts
import Poseidon.SBox

open Adder

namespace Poseidon

abbrev Lanes4 := Nat × Nat × Nat × Nat

/-- Each lane becomes the sum, over every lane, of that lane times the entry
    the matrix has from it to this one. -/
def mix4 (s : Lanes4) : Lanes4 :=
  let ((a0, a1, a2, a3), (b0, b1, b2, b3), (c0, c1, c2, c3), (d0, d1, d2, d3)) := t4Matrix
  let (s0, s1, s2, s3) := s
  (fadd (fadd (fadd (fmul s0 a0) (fmul s1 b0)) (fmul s2 c0)) (fmul s3 d0),
   fadd (fadd (fadd (fmul s0 a1) (fmul s1 b1)) (fmul s2 c1)) (fmul s3 d1),
   fadd (fadd (fadd (fmul s0 a2) (fmul s1 b2)) (fmul s2 c2)) (fmul s3 d2),
   fadd (fadd (fadd (fmul s0 a3) (fmul s1 b3)) (fmul s2 c3)) (fmul s3 d3))

def fullRound4 (s k : Lanes4) : Lanes4 :=
  let (s0, s1, s2, s3) := s
  let (k0, k1, k2, k3) := k
  mix4 (fifth (fadd s0 k0), fifth (fadd s1 k1), fifth (fadd s2 k2), fifth (fadd s3 k3))

def partialRound4 (s k : Lanes4) : Lanes4 :=
  let (s0, s1, s2, s3) := s
  let (k0, k1, k2, k3) := k
  mix4 (fifth (fadd s0 k0), fadd s1 k1, fadd s2 k2, fadd s3 k3)

/-- The hash of three numbers: the arguments of a Solidity call
    `hash(uint256[3])`, each read as its residue. The state starts as zero
    and the three, and the hash is its lane 0 after the rounds. -/
def poseidonT4 (a b c : Nat) : Nat :=
  let s := t4FullFirst.foldl fullRound4 (0, a, b, c)
  let s := t4Partial.foldl partialRound4 s
  let s := t4FullLast.foldl fullRound4 s
  s.1

plain_kernel poseidonT4

end Poseidon
