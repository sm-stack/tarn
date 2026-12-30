/- Loops in loops: one that the reader refuses, and three that it reads. One has a
   literal as its count, one a `break` in the innermost loop alone and one lies in
   the turn of a loop that writes a list. What compiles is in tests/nested and
   tests/lists. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

storage! NestedTest { next : Mapping U256 U256 }

namespace Test.Tx.Nested

/-- The answer of each turn needs a loop, as in an oracle that returns an array. -/
def listed (ages : CallArray U256) : Tx (List Nat) := tarn_do
  Core.req (decide (ages.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:ages.len] do
    let mut found ← ages.item i
    for j in [0:8] do
      if (Word256.ofNat j : U256) = found then break
      found ← NestedTest.next.get found
    out := out ++ [found.val]
  returnBytes (encoded [.ofWords out])
#guard_msgs in contract listeds [listed "listed(uint256[])(uint256[])"]

-- An end of the method from inside a loop.
/-- error: tarn_do: return inside a loop is unsupported, use break -/
#guard_msgs (error, drop warning) in
def leaves (n : U256) : Tx (List Nat) := tarn_do
  for i in [0:n.val] do
    for j in [0:n.val] do
      if j = i then return [j]
  return [0]

/-- A literal count: read without going through its turns, each of which has
    two ways on. -/
def literal (n x : U256) : Tx (List Nat) := tarn_do
  let mut low : U256 := x
  for _ in [0:n.val] do
    for j in [0:256] do
      if low < (Word256.ofNat j : U256) then
        low ← NestedTest.next.get low
      else
        low ← NestedTest.next.get (Word256.ofNat j)
  return [low.val]
#guard_msgs in contract literals [literal "literal(uint256,uint256)(uint256)"]

/-- Only the innermost loop has a way out, which is none of the loops around it. -/
def within (n : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for _ in [0:n.val] do
    for _ in [0:n.val] do
      for k in [0:n.val] do
        if (Word256.ofNat k : U256) = sum then break
        sum ← sum + (1 : U256)
  return [sum.val]
#guard_msgs in contract withins [within "within(uint256)(uint256)"]

end Test.Tx.Nested
