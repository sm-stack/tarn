/-
Loops written with `for`: three functions of the examples and tests, each
with its `iterate` written as `for ... in [0:n]`. The reader handles the Merkle
functions (`formal/Tarn/Surface/DoArr.lean`, `For.lean`).

- `verify` is `Merkle.verify`: a body with no `if`, the index not read.
- `verifyAt` is `Merkle.verifyAt`, with the order of a pair chosen by an
  `if` that assigns, where the example writes `choose`: the `if` is read
  as the choice of each value assigned.
- `rounds` is `Control.roundsPlain`: a requirement before the loop, and a
  table read by the turns left, which a `for` writes `n - i`. Its explicit
  Prog kernel uses the field table operation and proves the same outcome.

What it does not do: a `for` is not unrolled, so the first two are held to
the examples' kernels as written, not to the unrolled ones their artifacts
are; nothing here breaks or raises inside a loop.
-/
import Tarn.Surface.Read
import Merkle.Verify
import Control.Rounds

open Tarn

namespace Do

/-- `verify(bytes32[] proof, bytes32 root, bytes32 leaf)`: 1 where hashing
    the leaf with each word of the proof in turn gives the root. -/
def verify (cd : Call) (off root leaf : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut node := leaf
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    node := Merkle.hashPair cd node (cd at_)
    at_ := wadd at_ 32
  return [weq node root]

plain_kernel verify

/-- `verifyAt(bytes32[] proof, bytes32 root, bytes32 leaf, uint256 index)`:
    the path of the leaf at `index`. At each level the lowest bit of the
    index says which side the node is on. -/
def verifyAt (cd : Call) (off root leaf index : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut node := leaf
  let mut index := index
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    let mut left := node
    let mut right := cd at_
    if wand index 1 ≠ 0 then
      left := cd at_
      right := node
    node := keccak cd [left, right]
    index := wshr 1 index
    at_ := wadd at_ 32
  return [weq node root]

plain_kernel verifyAt

/-- `rounds(x, n)`: from `x` as a field element, `n` times: add the turn's
    constant and raise to the fifth power. It reverts with no data where
    `n` is more than the sixteen constants there are. -/
def rounds (x n : Nat) : May (List Nat) := kernel_do
  let start := felt x
  if n ≥ 17 then throw []
  let mut y := start
  for i in [0:n] do
    let z := fadd y (entryAt Control.roundConstants (n - i))
    let z2 := fmul z z
    let z4 := fmul z2 z2
    y := fmul z4 z
  return [y]

-- The field table is a scalar Prog operation. Keep its layout test and
-- relate the countdown directly to the source for-loop.
def rounds.expr : Prog :=
  .let_ (.arg 4) <| .let_ (.arg 36) <| .let_ (.felt (.var 0)) <|
  .req (.op2 .lt (.var 1) (.num 17)) [] <|
  .loop (.var 1) [.var 2] [false] [] []
    (.let_ (.fadd false false (.var 0) (.pick Control.roundConstants)) <|
     .let_ (.fmul false false (.var 1) (.var 1)) <|
     .let_ (.fmul false false (.var 2) (.var 2)) <|
     .let_ (.fmul false false (.var 3) (.var 1)) <|
     .ret [.var 4])
    (.ret [.var 3])

def rounds.kernel := Prog.kernel P rounds.expr

private def step (r y : Nat) :=
  let z := fadd y (entryAt Control.roundConstants r)
  let z2 := fmul z z
  fmul (fmul z2 z2) z

theorem rounds.outcome (cd : Call) :
    rounds.kernel.outcome cd = Outcome.of (rounds (cd 4) (cd 36)) := by
  rw [rounds.kernel, outcome_plain P cd _ (by decide +kernel)]
  change Outcome.require (wlt (cd 36) 17) [] (.returns [iterate (cd 36) (felt (cd 4)) step]) = _
  conv => rhs; arg 1; unfold rounds; tarn_normalize
  unfold Outcome.require wlt
  by_cases h : cd 36 < 17
  · simp only [h, ite_true, show ¬ cd 36 ≥ 17 from Nat.not_le_of_lt h, ite_false]
    have turns (k y : Nat) (hk : k ≤ cd 36) :
        loopExc (ε := List Nat) (fun r a => .ok (.yield (step (min r (cd 36)) a))) k y =
          .ok (iterate k y step) := by
      induction k generalizing y with
      | zero => rfl
      | succ k ih =>
        rw [loopExc, iterate, Nat.min_eq_left hk]
        exact ih _ (by omega)
    change _ = Outcome.of (Except.bind (loopExc (ε := List Nat)
      (fun r a => .ok (.yield (step (min r (cd 36)) a))) (cd 36) (felt (cd 4))) (fun y => .ok [y]))
    rw [turns _ _ (Nat.le_refl _)]
    rfl
  · simp only [h, ite_false, show cd 36 ≥ 17 from Nat.le_of_not_lt h, ite_true]
    rfl
end Do
