-- SPDX-License-Identifier: MIT
/- LibSort.sol of Solady: what reads or joins arrays that are in order. The
   original has the arrays in memory and changes some of them in place. Here
   they lie in the calldata and a new one is returned. What puts an array in
   order, `sort`, `insertionSort`, `groupSum` and `hasDuplicate`, is not here:
   README.md says why. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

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

/-! ### New arrays -/

/-- An array of `n` words. -/
def array (n : U256) (words : List Nat) : Tx (List Nat) := returnBytes (wordsBytes [32, n.val] ++ wordsBytes words)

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

tx_dispatch dispatch [isSorted, isSortedAndUniquified, searchSorted, inSorted, reverse, uniquifySorted, difference,
  intersection, union]
