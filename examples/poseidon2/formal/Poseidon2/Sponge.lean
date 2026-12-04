/-
`hashUpTo5(len, a0, a1, a2, a3, a4)`: the Poseidon2 sponge over two to five
field elements, as `Poseidon2T4.hashUpTo5` computes it. The length goes in
the capacity lane. The first three inputs are absorbed and the state
permuted; a length of four or five absorbs the rest and permutes again. Any
other length reverts with `InvalidHashLength()`.

The second permutation is one arm of a choice, so the code runs it only for a
length above three. An input that does not count for the length is absorbed
as zero: it is multiplied by the 0 or 1 of the comparison.
-/
import Adder.Build
import Poseidon2.Source

open Adder

namespace Poseidon2

/-- The selector of `InvalidHashLength()`. -/
def invalidHashLength : Nat := 0x6f7b6c03

/-- The permutation of a state, given the diagonal of the internal layer. -/
def permuteState (d : State) (s : State) : K State := do
  let s ← external s
  let s ← rcFullFirst.foldlM fullRound s
  let s ← rcPartial.foldlM (partialRound d) s
  rcFullLast.foldlM fullRound s

/-- `x` where the 0-or-1 word `flag` is 1, zero where it is 0. -/
def counted (flag : Word) (x : V) : K V := do
  (← flag.toField) * x

/-- The six arguments of a Solidity call
    `hashUpTo5(uint256,uint256,uint256,uint256,uint256,uint256)`. The length
    is read again wherever it is used, rather than kept. -/
def hashUpTo5 : K (List V) := do
  let len ← argWord 0
  requireElse (← both (← below (← num 1) len) (← below len (← num 6))) invalidHashLength
  let d : State := (← const diag.1, ← const diag.2.1, ← const diag.2.2.1, ← const diag.2.2.2)
  -- The first block: two inputs, a third from length three on, and the
  -- length times 2^64 in the capacity lane.
  let third ← counted (← below (← num 2) len) (← arg 3)
  let capacity ← (← len.toField) * (← const (2 ^ 64))
  let (s0, s1, s2, s3) ← permuteState d (← arg 1, ← arg 2, third, capacity)
  -- Up to three inputs are done. More absorb a fourth, and a fifth at length five.
  let short ← below (← argWord 0) (← num 4)
  let fifth ← counted (← equal (← argWord 0) (← num 5)) (← arg 5)
  let (t0, _, _, _) ← permuteState d (← s0 + (← arg 4), ← s1 + fifth, s2, s3)
  return [← ite short s0 t0]

/-- The permutation as a function of the kernel: its code is laid out once,
    and each use of it is a call. The diagonal is the function's own. -/
def permutation : K Fn :=
  fnOf 4 0 fun xs _ =>
    match xs with
    | [a, b, c, e] => do
      let d : State := (← const diag.1, ← const diag.2.1, ← const diag.2.2.1, ← const diag.2.2.2)
      let (s0, s1, s2, s3) ← permuteState d (a, b, c, e)
      return ([s0, s1, s2, s3], [])
    | _ => pure ([], [])

/-- `hashUpTo5` with the permutation called: the same sponge, where the two
    permutations are one stretch of code. -/
def hashUpTo5Called : K (List V) := do
  let permute ← permutation
  let len ← argWord 0
  requireElse (← both (← below (← num 1) len) (← below len (← num 6))) invalidHashLength
  let third ← counted (← below (← num 2) len) (← arg 3)
  let capacity ← (← len.toField) * (← const (2 ^ 64))
  let (s, _) ← permute.call [← arg 1, ← arg 2, third, capacity] []
  match s with
  | [s0, s1, s2, s3] => do
    let short ← below (← argWord 0) (← num 4)
    let fifth ← counted (← equal (← argWord 0) (← num 5)) (← arg 5)
    let (t, _) ← permute.call [← s0 + (← arg 4), ← s1 + fifth, s2, s3] []
    match t with
    | t0 :: _ => return [← ite short s0 t0]
    | [] => return []
  | _ => return []

end Poseidon2
