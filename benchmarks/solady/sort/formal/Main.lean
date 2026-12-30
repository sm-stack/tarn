-- SPDX-License-Identifier: MIT
/- LibSort.sol of Solady: what puts an array in order, and what reads or joins
   arrays that are. The original has the arrays in memory and changes some of
   them in place. Here they lie in the calldata and a new one is returned.
   `sort` is a Shell sort and not the quicksort of the original, which needs a
   stack. `groupSum` and `clean` are not here: README.md says why. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

namespace Sorted

/-- The next word. An index stays below 2^64. -/
def next (i : U256) : U256 := Word256.ofNat (wadd i.val 1)

/-! ### In order or not -/

@[external "isSorted(uint256[])(bool)"]
def isSorted (a : CallArray U256) : Tx Bool := tarn_do
  if a.len < 2 then return true
  let mut last ← a.item 0
  let mut result := true
  for i in [0:wsub a.len 1] do
    let x ← a.item (wadd i 1)
    if x < last then
      result := false
      break
    last := x
  return result

@[external "isSortedAndUniquified(uint256[])(bool)"]
def isSortedAndUniquified (a : CallArray U256) : Tx Bool := tarn_do
  if a.len < 2 then return true
  let mut last ← a.item 0
  let mut result := true
  for i in [0:wsub a.len 1] do
    let x ← a.item (wadd i 1)
    if x ≤ last then
      result := false
      break
    last := x
  return result

/-! ### Where an element is -/

/-- Whether `needle` is in an array that is in order, and its index. If it is
    not, the index of the last element below it, or 0. The places `l` to `h`,
    from 1 on, are left to look at. -/
def search (a : CallArray U256) (needle : U256) : Tx (Bool × Nat) := tarn_do
  let mut found := false
  let mut l : U256 := 1
  let mut h : U256 := Word256.ofNat a.len
  for _ in [0:256] do
    if h < l then break
    let index : U256 := Word256.ofNat (wshr 1 (wadd l.val h.val))
    let x ← a.item (wsub index.val 1)
    if x = needle then
      found := true
      h := index
      break
    if x < needle then l := next index
    else h := Word256.ofNat (wsub index.val 1)
  return (found, if h.val = 0 then 0 else wsub h.val 1)

@[external "searchSorted(uint256[],uint256)(bool,uint256)"]
def searchSorted (a : CallArray U256) (needle : U256) : Tx (List Nat) := tarn_do
  let (found, index) ← search a needle
  return [if found then 1 else 0, index]

@[external "inSorted(uint256[],uint256)(bool)"]
def inSorted (a : CallArray U256) (needle : U256) : Tx Bool := tarn_do
  let (found, _) ← search a needle
  return found

/-! ### Putting in order -/

/-- `x` goes to its place among the elements of `t` that are `gap` apart, from
    `place` down. Each that is larger moves up by `gap`. -/
def insert (t : Array U256) (gap place : Nat) (x : U256) : Tx (Array U256) := tarn_do
  let mut t := t
  let mut hole : U256 := Word256.ofNat place
  for _ in [0:wdiv place gap] do
    let below := wsub hole.val gap
    let y ← Checked.get t below
    if y ≤ x then break
    t ← Checked.set t hole.val y
    hole := Word256.ofNat below
  Checked.set t hole.val x

/-- The elements are put in order as they are read. `last` is the largest. -/
@[external "insertionSort(uint256[])(uint256[])"]
def insertionSort (a : CallArray U256) : Tx (List Nat) := tarn_do
  let mut t : Array U256 := #[]
  let mut last : U256 := 0
  for i in [0:a.len] do
    let x ← a.item i
    if last ≤ x then last := x
    else t ← insert t 1 (wsub i 1) x
    t := t.push last
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

/-- A pass for each gap, from a third of the length to 1. An array that is in
    order takes none. -/
def shellSort (a : CallArray U256) : Tx (List Nat) := tarn_do
  let mut t : Array U256 := #[]
  let mut last : U256 := 0
  let mut ordered := true
  for i in [0:a.len] do
    let x ← a.item i
    if x < last then ordered := false
    last := x
    t := t.push x
  let mut gap : U256 := if ordered then 1 else Word256.ofNat t.size
  for _ in [0:64] do
    if gap = 1 then break
    gap := Word256.ofNat (wadd (wdiv gap.val 3) 1)
    for i in [0:wsub t.size gap.val] do
      let place := wadd i gap.val
      t ← insert t gap.val place (← Checked.get t place)
  returnBytes (encoded [.ofWords (t.toList.map (·.val))])

@[external "sort(uint256[])(uint256[])"]
def sort (a : CallArray U256) : Tx (List Nat) := tarn_do
  if a.len ≤ 24 then insertionSort a else shellSort a

/-! ### Twice the same -/

/-- A hash table with more slots than there are elements. A slot has the index
    of an element and 1, or 0. An element is looked for from the slot of its
    hash on, up to the first that is free. -/
@[external "hasDuplicate(uint256[])(bool)"]
def hasDuplicate (a : CallArray U256) : Tx Bool := tarn_do
  let size := wadd (wmul 2 a.len) 1
  Core.req (decide (size < 2^64)) []
  let mut t : Array U256 := #[]
  for _ in [0:size] do
    t := t.push 0
  let mut found := false
  for i in [0:a.len] do
    let x ← a.item i
    let hash := wmulmod x.val 0x100000000000000000000000000000051 (2^256 - 0xbd)
    let mut slot : U256 := Word256.ofNat (wmod hash t.size)
    let mut taken : U256 := 0
    for _ in [0:size] do
      taken ← Checked.get t slot.val
      if taken = 0 then break
      if (← a.item (wsub taken.val 1)) = x then break
      slot := Word256.ofNat (wmod (wadd slot.val 1) t.size)
    if taken = 0 then t ← Checked.set t slot.val (next (Word256.ofNat i))
    else
      found := true
      break
  return found

/-! ### New arrays -/

/-- An array of `n` words. -/
def array (n : U256) (words : List Nat) : Tx (List Nat) := returnBytes (wordsBytes [32, n.val] ++ wordsBytes words)

@[external "copy(uint256[])(uint256[])"]
def copy (a : CallArray U256) : Tx (List Nat) := tarn_do
  let words : CallBytes := ⟨a.off, wmul 32 a.len⟩
  returnBytes (encoded [.ofItems a.len (← words.bytes)])

@[external "reverse(uint256[])(uint256[])"]
def reverse (a : CallArray U256) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:a.len] do
    out := out ++ [(← a.item (wsub (wsub a.len 1) i)).val]
  returnBytes (encoded [.ofWords out])

/-- The elements that are not equal to the one before. -/
@[external "uniquifySorted(uint256[])(uint256[])"]
def uniquifySorted (a : CallArray U256) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  let mut n : U256 := 0
  let mut last : U256 := 0
  for i in [0:a.len] do
    let x ← a.item i
    if i = 0 ∨ x ≠ last then
      out := out ++ [x.val]
      n := next n
      last := x
  array n out

/-- The elements of `a` that are not in `b`. -/
@[external "difference(uint256[],uint256[])(uint256[])"]
def difference (a b : CallArray U256) : Tx (List Nat) := tarn_do
  Core.req (decide (wadd a.len b.len < 2^64)) []
  let mut out : List Nat := []
  let mut n : U256 := 0
  let mut i : U256 := 0
  let mut j : U256 := 0
  for _ in [0:wadd a.len b.len] do
    if a.len ≤ i.val then break
    let u ← a.item i.val
    if b.len ≤ j.val then
      out := out ++ [u.val]
      n := next n
      i := next i
    else
      let v ← b.item j.val
      if u = v then
        i := next i
        j := next j
      else if v < u then
        j := next j
      else
        out := out ++ [u.val]
        n := next n
        i := next i
  array n out

/-- The elements that are in both. -/
@[external "intersection(uint256[],uint256[])(uint256[])"]
def intersection (a b : CallArray U256) : Tx (List Nat) := tarn_do
  Core.req (decide (wadd a.len b.len < 2^64)) []
  let mut out : List Nat := []
  let mut n : U256 := 0
  let mut i : U256 := 0
  let mut j : U256 := 0
  for _ in [0:wadd a.len b.len] do
    if a.len ≤ i.val ∨ b.len ≤ j.val then break
    let u ← a.item i.val
    let v ← b.item j.val
    if u = v then
      out := out ++ [u.val]
      n := next n
      i := next i
      j := next j
    else if v < u then
      j := next j
    else
      i := next i
  array n out

/-- The elements that are in one or in both. -/
@[external "union(uint256[],uint256[])(uint256[])"]
def union (a b : CallArray U256) : Tx (List Nat) := tarn_do
  Core.req (decide (wadd a.len b.len < 2^64)) []
  let mut out : List Nat := []
  let mut n : U256 := 0
  let mut i : U256 := 0
  let mut j : U256 := 0
  for _ in [0:wadd a.len b.len] do
    if a.len ≤ i.val then
      if b.len ≤ j.val then break
      out := out ++ [(← b.item j.val).val]
      j := next j
    else
      let u ← a.item i.val
      if b.len ≤ j.val then
        out := out ++ [u.val]
        i := next i
      else
        let v ← b.item j.val
        if u = v then
          out := out ++ [u.val]
          i := next i
          j := next j
        else if v < u then
          out := out ++ [v.val]
          j := next j
        else
          out := out ++ [u.val]
          i := next i
    n := next n
  array n out

end Sorted

open Sorted

tx_dispatch dispatch [isSorted, isSortedAndUniquified, searchSorted, inSorted, insertionSort, sort, hasDuplicate,
  copy, reverse, uniquifySorted, difference, intersection, union]
