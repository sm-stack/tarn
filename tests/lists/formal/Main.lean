/- Lists that are open while another loop runs: one in the turn of the loop that
   writes the list, which may add to it, and one after that loop. In `chain` the
   loop around writes none. The names are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Lists

error! Late (at_ : U256)

storage! Book { times : Mapping U256 U256 }

/-- The first of `n` rising times that is no less than `t`. -/
def search (t n : U256) : Tx U256 := tarn_do
  let mut lo : U256 := 0
  let mut hi : U256 := n
  for _ in [0:16] do
    if lo ≥ hi then break
    let sum ← lo + hi
    let mid ← sum / (2 : U256)
    let at_ ← Book.times.get mid
    if at_ < t then lo ← mid + (1 : U256)
    else hi := mid
  return lo

@[external "set(uint256[])()"]
def set (times : CallArray U256) : Tx Unit := do
  for i in [0:times.len] do
    Book.times.set (Word256.ofNat i) (← times.item i)

/-- The search is a loop in the turn, and adds nothing to the list. -/
@[external "observe(uint256[],uint256)(uint256[])"]
def observe (ago : CallArray U256) (n : U256) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:ago.len] do
    let lo ← search (← ago.item i) n
    Core.req (decide (lo.val < n.val)) (Late lo)
    out := out ++ [lo.val]
  returnBytes (encoded [.ofWords out])

/-- Two arrays in one answer: the second loop goes on with the list of the
    first one, behind the length of its own array. -/
@[external "both(uint256[],uint256)(uint256[],uint256[])"]
def both (ago : CallArray U256) (n : U256) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:ago.len] do
    out := out ++ [(← search (← ago.item i) n).val]
  out := out ++ [ago.len]
  for i in [0:ago.len] do
    out := out ++ [(← Book.times.get (← search (← ago.item i) n)).val]
  returnBytes (wordsBytes [0x40, wadd 0x60 (wmul 32 ago.len), ago.len] ++ wordsBytes out)

/-- The loop in the turn adds to the list, by a count that is a constant. -/
@[external "chunks(uint256[])(bytes)"]
def chunks (xs : CallArray U256) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    for j in [0:4] do
      out := out ++ [wand (wshr (wmul 64 j) x.val) (2^64-1)]
  returnBytes (wordsBytes [xs.len] ++ wordsBytes out)

/-- Two lists of the turn, each hashed, and a list of all turns that three loops
    and the turn itself add to. -/
@[external "orders(uint256[],uint256[],uint256[],address)()"]
def orders (salts offer asked : CallArray U256) (to : Address) : Tx Unit := tarn_do
  let mut all : List Nat := []
  let mut n : U256 := 0
  for i in [0:salts.len] do
    let salt ← salts.item i
    let mut offers : List Nat := []
    for j in [0:offer.len] do
      let x ← offer.item j
      offers := offers ++ [← hashBytes (wordsBytes [1, x.val, salt.val])]
    let left ← hashBytes (wordsBytes offers)
    let mut items : List Nat := []
    for j in [0:asked.len] do
      items := items ++ [(← asked.item j).val]
    let right ← hashBytes (wordsBytes [2] ++ wordsBytes items)
    all := all ++ [salt.val, ← hashBytes (wordsBytes [left, right])]
    for j in [0:offer.len] do
      let x ← offer.item j
      if x = salt then break
      all := all ++ [3, x.val]
      n ← n + (1 : U256)
    for j in [0:asked.len] do
      all := all ++ [4, (← asked.item j).val]
      n ← n + (1 : U256)
  succeed (← Tx.call to.val 0 (← gas) (bytesOf 4 0x4ce34aa2 ++ (wordsBytes [0x20, n.val] ++ wordsBytes all)))

/-- A loop in a loop in a loop. The innermost one calls, and starts the list
    again. -/
@[external "deep(uint256[],address)()"]
def deep (xs : CallArray U256) (to : Address) : Tx Unit := tarn_do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    for j in [0:xs.len] do
      let x ← xs.item j
      for k in [0:3] do
        let r ← Tx.call to.val 0 (← gas) (wordsBytes [x.val, k])
        succeed r
        out := out ++ [x.val, k]
        if x = 5 then
          out := [← hashBytes (wordsBytes out)]
      out := out ++ [i]
  logBytes [1] (wordsBytes out)

/-- Two lists: one loop in the turn adds to the upper one, and the sum of
    another goes to the lower one. A loop between the logs adds to neither, and
    the last one goes on with the lower list. -/
@[external "two(uint256[],uint256[])()"]
def two (xs ys : CallArray U256) : Tx Unit := tarn_do
  let mut a : List Nat := []
  let mut b : List Nat := []
  let mut last : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    let mut sum : U256 := 0
    for j in [0:ys.len] do
      a := a ++ [(← ys.item j).val]
    for j in [0:ys.len] do
      sum ← sum + (← ys.item j)
    a := a ++ [x.val]
    b := b ++ [sum.val]
  logBytes [1] (wordsBytes a)
  for j in [0:ys.len] do
    let y ← ys.item j
    if y = 0 then break
    last := y
  for j in [0:ys.len] do
    b := b ++ [(← ys.item j).val, last.val]
  logBytes [2] (wordsBytes b)

/-- Another loop goes on with the list on one way of an `if`. -/
@[external "more(uint256[],uint256[],bool)()"]
def more (xs ys : CallArray U256) (all : Bool) : Tx Unit := tarn_do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    if x = 0 then break
    out := out ++ [x.val]
  if all then
    for j in [0:ys.len] do
      out := out ++ [(← ys.item j).val, j]
    logBytes [2] (wordsBytes [7] ++ wordsBytes out)
  else
    logBytes [1] (wordsBytes out)

/-- The loop around writes no list. Each turn has one of its own and hashes it
    behind the hash of the turn before. -/
@[external "chain(uint256[],uint256[])(uint256)"]
def chain (salts xs : CallArray U256) : Tx U256 := tarn_do
  let mut last : U256 := 0
  for i in [0:salts.len] do
    let salt ← salts.item i
    let mut out : List Nat := []
    for j in [0:xs.len] do
      out := out ++ [(← xs.item j).val, salt.val]
    last := Word256.ofNat (← hashBytes (wordsBytes [last.val] ++ wordsBytes out))
  return last

tx_dispatch dispatch [set, observe, both, chunks, orders, deep, two, more, chain]

end Lists
