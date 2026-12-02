/-
Poseidon2 over BN254 Fr, t = 4, d = 5, 8 full and 56 partial rounds, written
in the kernel language. This file is the source the bytecode is proved against.
-/
import Adder.Build
import Poseidon2.Consts

open Adder

namespace Poseidon2

abbrev State := V × V × V × V

/-- External linear layer. -/
def external (s : State) : K State := do
  let (a0, a1, a2, a3) := s
  let t0 ← a0 + a1
  let t1 ← a2 + a3
  let t2 ← (← a1 + a1) + t1
  let t3 ← (← a3 + a3) + t0
  let d1 ← t1 + t1
  let t4 ← (← d1 + d1) + t3
  let d0 ← t0 + t0
  let t5 ← (← d0 + d0) + t2
  let r0 ← t3 + t5
  let r2 ← t2 + t4
  return (r0, t5, r2, t4)

def sbox (x : V) : K V := do
  let x2 ← x * x
  (← x2 * x2) * x

def fullRound (s : State) (rc : Nat × Nat × Nat × Nat) : K State := do
  let (s0, s1, s2, s3) := s
  let (c0, c1, c2, c3) := rc
  let y0 ← sbox (← s0 + (← const c0))
  let y1 ← sbox (← s1 + (← const c1))
  let y2 ← sbox (← s2 + (← const c2))
  let y3 ← sbox (← s3 + (← const c3))
  external (y0, y1, y2, y3)

/-- S-box on lane 0, then the internal layer: each lane scaled by its diagonal entry plus the lane sum. -/
def partialRound (d : State) (s : State) (rc : Nat) : K State := do
  let (s0, s1, s2, s3) := s
  let (d0, d1, d2, d3) := d
  let x ← sbox (← s0 + (← const rc))
  let sum ← (← x + s1) + (← s2 + s3)
  let n0 ← (← x * d0) + sum
  let n1 ← (← s1 * d1) + sum
  let n2 ← (← s2 * d2) + sum
  let n3 ← (← s3 * d3) + sum
  return (n0, n1, n2, n3)

/-- The permutation of the four arguments of a Solidity call
    `permute(uint256,uint256,uint256,uint256)`. The selector is not examined. -/
def permute : K (List V) := do
  let a0 ← arg 0
  let a1 ← arg 1
  let a2 ← arg 2
  let a3 ← arg 3
  let s ← external (a0, a1, a2, a3)
  let s ← rcFullFirst.foldlM fullRound s
  let d : State := (← const diag.1, ← const diag.2.1, ← const diag.2.2.1, ← const diag.2.2.2)
  let s ← rcPartial.foldlM (partialRound d) s
  let (o0, o1, o2, o3) ← rcFullLast.foldlM fullRound s
  return [o0, o1, o2, o3]

end Poseidon2
