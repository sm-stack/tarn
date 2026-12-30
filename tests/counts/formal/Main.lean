/- Loops that write a list or a table and whose count is made from a length. The
   source has no test that such a count is small: the check works it out from the
   operations and from the tests that there are. The names are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Counts

/-- Whether a word is there twice: a table with twice as many slots as there are
    elements or more, by a power of two. A slot has the index of an element and
    1, or 0. -/
@[external "twice(uint256[])(bool)"]
def twice (xs : CallArray U256) : Tx Bool := tarn_do
  let size := wshl (wsub 256 (wclz (wmul 2 xs.len))) 1
  let mut t : Array U256 := #[]
  for _ in [0:size] do
    t := t.push 0
  let mut found := false
  for i in [0:xs.len] do
    let x ← xs.item i
    let mut slot : U256 := Word256.ofNat (wand x.val (wsub size 1))
    let mut taken : U256 := 0
    for _ in [0:size] do
      taken ← Checked.get t slot.val
      if taken = 0 then break
      if (← xs.item (wsub taken.val 1)) = x then break
      slot := Word256.ofNat (wand (wadd slot.val 1) (wsub size 1))
    if taken = 0 then t ← Checked.set t slot.val (Word256.ofNat (wadd i 1))
    else
      found := true
      break
  return found

/-- A sum and a quotient: three bytes for each word of the answer. -/
@[external "groups(bytes)(bytes32[])"]
def groups (data : CallBytes) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:wdiv (wadd data.len 2) 3] do
    out := out ++ [wshr 232 (← argument (wadd data.off (wmul 3 i))).val]
  returnBytes (wordsBytes [32, wdiv (wadd data.len 2) 3] ++ wordsBytes out)

/-- A sum of two lengths, and a product: each word of both, and its place. -/
@[external "joined(uint256[],uint256[])(bytes32)"]
def joined (xs ys : CallArray U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:wadd xs.len ys.len] do
    let x ← if i < xs.len then xs.item i else ys.item (wsub i xs.len)
    out := out ++ [x.val]
  for i in [0:wmul 3 xs.len] do
    out := out ++ [i]
  return [← hashBytes (wordsBytes out)]

/-- Counts that no test bounds: the low bits of a word, its high bits and what
    is left of it. -/
@[external "bits(uint256)(bytes32)"]
def bits (n : U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:wand n.val 63] do
    out := out ++ [i]
  for i in [0:wshr 250 n.val] do
    out := out ++ [wadd 100 i]
  for i in [0:wmod n.val 10] do
    out := out ++ [wadd 200 i]
  return [← hashBytes (wordsBytes out)]

/-- Tests in the turn: of a count against another word, and one from below for a
    difference. -/
@[external "part(uint256[])(bytes32)"]
def part (xs : CallArray U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let n ← xs.item i
    Core.req (decide (n.val ≤ xs.len)) []
    for j in [0:n.val] do
      out := out ++ [j]
    Core.req (decide (2 ≤ xs.len)) []
    for j in [0:wsub xs.len 2] do
      out := out ++ [wadd 100 j]
  return [← hashBytes (wordsBytes out)]

/-- A loop in a turn, whose count has to be closer: half of the elements. -/
@[external "halves(uint256[])(bytes32)"]
def halves (xs : CallArray U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    for j in [0:wshr 1 xs.len] do
      out := out ++ [wadd i (← xs.item j).val]
  return [← hashBytes (wordsBytes out)]

/-- A test before the list is open, against a word that a mask bounds. The mask of
    the count says nothing more, and no code has it. -/
@[external "masked(uint256,uint256)(bytes32)"]
def masked (a b : U256) : Tx (List Nat) := do
  let supplied := wand a.val 0xffffffff
  let total := b.val
  Core.req (decide (supplied ≥ total)) []
  let mut out : List Nat := []
  for i in [0:wand total 0xffffffff] do
    out := out ++ [wmul 32 i]
  return [← hashBytes (wordsBytes out)]

/-- The same with no mask of the count. -/
@[external "supplied(uint256,uint256)(bytes32)"]
def supplied (a b : U256) : Tx (List Nat) := do
  Core.req (decide (wand a.val 0xffffffff ≥ b.val)) []
  let mut out : List Nat := []
  for i in [0:b.val] do
    out := out ++ [wadd 3 i]
  return [← hashBytes (wordsBytes out)]

/-- Two tests with a word between them, the one that is bounded last. -/
@[external "between(uint256,uint256,uint256)(bytes32)"]
def between (a b c : U256) : Tx (List Nat) := do
  Core.req (decide (a.val ≤ b.val)) []
  Core.req (decide (b.val < wshr 224 c.val)) []
  let mut out : List Nat := []
  for i in [0:a.val] do
    out := out ++ [wadd 2 i]
  return [← hashBytes (wordsBytes out)]

end Counts

open Counts
set_option Elab.async false in
tx_dispatch Counts.dispatch [twice, groups, joined, bits, part, halves, masked, supplied, between]
