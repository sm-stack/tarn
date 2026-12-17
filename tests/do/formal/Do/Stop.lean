/-
Loops a turn may leave: a `for` with `break` and with `throw` in its body,
read by the reader of `do` functions (`formal/Adder/Surface/DoArr.lean`).

- `sumUntil` adds the words of an array up to the first zero word, and
  raises where a word is over a limit: a `break` and a `throw`, each under
  an `if`, before the turn's assignments.
- `firstOver` is the index of the first word over a limit, or the length:
  a `break` on one side of an `if` and an assignment on the other.
- `mixUntil` folds the hash of each word with a salt, up to the first zero
  word: a turn that calls a function, and hashes a word no turn changes.
- `largest` is the largest of a floor and the words: a `for` with no
  `break`, whose `if` chooses between two words that are both there. The
  other three have their choices laid out as branches of the turn; this
  one the code keeps as a mask, the dearer way of the branch being dearer.
- `sumOdd` adds the odd words up to the first zero word, and raises where
  an odd word is over a limit: a `throw` inside a side of an `if` that
  also assigns, so the turn has a branch that joins between its two ways
  out.

What it does not do: a loop in a loop, a turn that raises two errors (the
library's test has one, `ReadTest.lean`).
-/
import Adder.Surface.Read

open Adder

namespace Do

/-- Four bytes to raise: an error's selector, written here for the test. -/
def TooBig : List Nat := selectorBytes 0x8aa0e18c

/-- `sumUntil(uint256[] xs, uint256 limit)`: the sum modulo 2^256 of the
    words before the first zero, raising `TooBig` at a word over `limit`
    that comes before it. -/
def sumUntil (cd : Call) (off limit : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut acc := 0
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    let x := cd at_
    if x = 0 then break
    if x > limit then throw TooBig
    acc := wadd acc x
    at_ := wadd at_ 32
  return [acc]

plain_kernel sumUntil

/-- `firstOver(uint256[] xs, uint256 limit)`: how many words come before
    the first one over `limit`. -/
def firstOver (cd : Call) (off limit : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut n := 0
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    if cd at_ > limit then break
    else n := wadd n 1
    at_ := wadd at_ 32
  return [n]

plain_kernel firstOver

/-- What a turn of `mixUntil` does with a hash: a function of the kernel,
    called. -/
@[plain_fn] def blend (acc h : Nat) : Nat := wadd (wmul acc 3) h

/-- `mixUntil(uint256[] xs, uint256 salt)`: the words before the first
    zero, each hashed after `salt` and blended into what the ones before
    it gave. -/
def mixUntil (cd : Call) (off salt : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut acc := 0
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    let x := cd at_
    if x = 0 then break
    acc := blend acc (keccak cd [salt, x])
    at_ := wadd at_ 32
  return [acc]

plain_kernel mixUntil

/-- `largest(uint256[] xs, uint256 floor)`: the largest of `floor` and the
    words. Both sides of its `if` are there before the test, so the choice
    costs less computed than jumped to: the turn the code keeps a mask in. -/
def largest (cd : Call) (off floor : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut m := floor
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    let x := cd at_
    if x > m then m := x
    at_ := wadd at_ 32
  return [m]

plain_kernel largest

/-- `sumOdd(uint256[] xs, uint256 limit)`: the sum modulo 2^256 of the odd
    words before the first zero, raising `TooBig` at an odd word over
    `limit` that comes before it. Its `throw` is inside a side of an `if`
    that also assigns: the turn's code branches and joins, and then
    leaves where that side raised. -/
def sumOdd (cd : Call) (off limit : Nat) : May (List Nat) := kernel_do
  let start := wadd off 4
  let mut acc := 0
  let mut at_ := wadd start 32
  for _ in [0:cd start] do
    let x := cd at_
    if x = 0 then break
    if wand x 1 ≠ 0 then
      if x > limit then throw TooBig
      acc := wadd acc x
    at_ := wadd at_ 32
  return [acc]

plain_kernel sumOdd

end Do
