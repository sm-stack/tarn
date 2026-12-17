/-
Loops written with `for`: three functions of the examples and tests, each
with its `iterate` written as `for ... in [0:n]`, read by the reader of `do`
functions (`formal/Adder/Surface/Do.lean`, `For.lean`).

- `verify` is `Merkle.verify`: a body with no `if`, the index not read.
- `verifyAt` is `Merkle.verifyAt`, with the order of a pair chosen by an
  `if` that assigns, where the example writes `choose`: the `if` is read
  as the choice of each value assigned.
- `rounds` is `Control.roundsPlain`: a requirement before the loop, and a
  table read by the turns left, which a `for` writes `n - i`.

What it does not do: a `for` is not unrolled, so the first two are held to
the examples' kernels as written, not to the unrolled ones their artifacts
are; nothing here breaks or raises inside a loop.
-/
import Adder.Surface.Read
import Merkle.Verify
import Control.Rounds

open Adder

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

plain_kernel rounds

end Do
