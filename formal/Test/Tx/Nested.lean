/- Loops in loops: one that the reader refuses, and three that it reads. One has a
   literal as its count, one a `break` in the innermost loop alone and one lies in
   the turn of a loop that writes a list. What compiles is in tests/nested and
   tests/lists. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! NestedTest { next : Mapping U256 U256 }

namespace Test.Tx.Nested

/-- The answer of each turn needs a loop, as in an oracle that returns an array. -/
@[external "listed(uint256[])(uint256[])"]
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
#guard_msgs in tx_dispatch listeds [listed]

-- An end of the method from inside a loop.
/-- error: tarn_do: return inside a loop is unsupported, use break -/
#guard_msgs (error, drop warning) in
@[external "leaves(uint256)(uint256)"]
def leaves (n : U256) : Tx (List Nat) := tarn_do
  for i in [0:n.val] do
    for j in [0:n.val] do
      if j = i then return [j]
  return [0]

/-- A literal count: read without going through its turns, each of which has
    two ways on. -/
@[external "literal(uint256,uint256)(uint256)"]
def literal (n x : U256) : Tx (List Nat) := tarn_do
  let mut low : U256 := x
  for _ in [0:n.val] do
    for j in [0:256] do
      if low < (Word256.ofNat j : U256) then
        low ← NestedTest.next.get low
      else
        low ← NestedTest.next.get (Word256.ofNat j)
  return [low.val]
#guard_msgs in tx_dispatch literals [literal]

/-- Only the innermost loop has a way out, which is none of the loops around it. -/
@[external "within(uint256)(uint256)"]
def within (n : U256) : Tx (List Nat) := tarn_do
  let mut sum : U256 := 0
  for _ in [0:n.val] do
    for _ in [0:n.val] do
      for k in [0:n.val] do
        if (Word256.ofNat k : U256) = sum then break
        sum ← sum + (1 : U256)
  return [sum.val]
#guard_msgs in tx_dispatch withins [within]

end Test.Tx.Nested
