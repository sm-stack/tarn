/-
Poseidon over the BN254 scalar field with a state of three (T3): the hash of
two numbers that circom's library computes, and `PoseidonT3.hash` of
poseidon-solidity with it. Eight full rounds, four before and four after 57
partial ones; a round adds its constants, raises to the fifth power (every
lane in a full round, lane 0 in a partial one) and multiplies by the matrix.

Written as ordinary Lean functions, with the arithmetic of `Plain.lean`, and
read as a kernel by `plain_kernel`. This file and `Consts.lean` are the
source the bytecode is proved against. That it is the hash of the Poseidon
paper for these parameters is not proved: it agrees with the deployed
library on the inputs the example's check runs.
-/
import Adder.Read
import Poseidon.Consts

open Adder

namespace Poseidon

abbrev Lanes3 := Nat × Nat × Nat

def fifth (x : Nat) : Nat :=
  let x2 := fmul x x
  fmul (fmul x2 x2) x

/-- Each lane becomes the sum, over every lane, of that lane times the entry
    the matrix has from it to this one. -/
def mix3 (s : Lanes3) : Lanes3 :=
  let ((a0, a1, a2), (b0, b1, b2), (c0, c1, c2)) := t3Matrix
  let (s0, s1, s2) := s
  (fadd (fadd (fmul s0 a0) (fmul s1 b0)) (fmul s2 c0),
   fadd (fadd (fmul s0 a1) (fmul s1 b1)) (fmul s2 c1),
   fadd (fadd (fmul s0 a2) (fmul s1 b2)) (fmul s2 c2))

def fullRound3 (s k : Lanes3) : Lanes3 :=
  let (s0, s1, s2) := s
  let (k0, k1, k2) := k
  mix3 (fifth (fadd s0 k0), fifth (fadd s1 k1), fifth (fadd s2 k2))

def partialRound3 (s k : Lanes3) : Lanes3 :=
  let (s0, s1, s2) := s
  let (k0, k1, k2) := k
  mix3 (fifth (fadd s0 k0), fadd s1 k1, fadd s2 k2)

/-- The hash of two numbers: the arguments of a Solidity call
    `hash(uint256[2])`, each read as its residue. The state starts as zero
    and the two, and the hash is its lane 0 after the rounds. -/
def poseidonT3 (a b : Nat) : Nat :=
  let s := t3FullFirst.foldl fullRound3 (0, a, b)
  let s := t3Partial.foldl partialRound3 s
  let s := t3FullLast.foldl fullRound3 s
  s.1

plain_kernel poseidonT3

end Poseidon
