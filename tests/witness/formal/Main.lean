/- Methods whose code was right and whose witness was not found: a length that a
   mask bounds before its test does, a list that a loop writes on one side of an
   `if` after the test of its count, and a loop that writes a list below more
   words than a SWAP reaches. The names are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Found

/-- Bytes whose place the first argument says, as assembly reads them: the
    length has a mask and no test of its own. -/
def masked (at_ : U256) : View CallBytes := do
  return ⟨wadd at_.val 36, wand (← View.argument (wadd at_.val 4)).val 0xffffffff⟩
tx_inline masked

/-- The bytes go to an account behind three words, and their hash comes back. -/
@[external "asked(uint256,address)(bool,bytes32)"]
def asked (at_ : U256) (to : Address) : Tx (List Nat) := do
  let data ← masked at_
  let r ← Tx.static to.val (W-2) (bytesOf 4 0x1626ba7e ++ wordsBytes [1, 0x40, data.len] ++ (← data.bytes))
  return [boolWord r.1, ← hashBytes (← data.bytes)]

/-- A loop writes a list of at most 255 pairs. -/
@[external "pairs(uint256)()"]
def pairs (n : U256) : Tx Unit := do
  let count := wand n.val 0xff
  Core.req (decide (count < 2^59)) []
  let mut out : List Nat := []
  for i in [0:count] do
    out := out ++ [(← View.argument (wadd 36 (wmul 32 i))).val, i]
  logBytes [1] (wordsBytes out)

/-- The count is tested before the `if` and the list is written on one side. -/
@[external "either(uint256[],bool)(uint256)"]
def either (xs : CallArray U256) (listed : Bool) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  if listed then
    let mut out : List Nat := []
    for i in [0:xs.len] do
      out := out ++ [i, (← xs.item i).val]
    logBytes [1] (wordsBytes out)
    return [1]
  else
    sstore 1 xs.len
    return [2]

/-- Eighteen words of storage, more than a SWAP reaches, stay on the stack
    through two loops that write a list. Each is stored again after them. -/
@[external "deep(uint256[])()"]
def deep (xs : CallArray U256) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let w1 ← sload 1
  let w2 ← sload 2
  let w3 ← sload 3
  let w4 ← sload 4
  let w5 ← sload 5
  let w6 ← sload 6
  let w7 ← sload 7
  let w8 ← sload 8
  let w9 ← sload 9
  let w10 ← sload 10
  let w11 ← sload 11
  let w12 ← sload 12
  let w13 ← sload 13
  let w14 ← sload 14
  let w15 ← sload 15
  let w16 ← sload 16
  let w17 ← sload 17
  let w18 ← sload 18
  sstore 0 1
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, wadd x.val w3]
  logBytes [1] (wordsBytes out)
  let mut more : List Nat := []
  for i in [0:xs.len] do
    more := more ++ [wxor (← xs.item i).val w7]
  logBytes [2] (wordsBytes [w9] ++ wordsBytes more)
  sstore 33 (wadd w1 1)
  sstore 34 (wadd w2 2)
  sstore 35 (wadd w3 3)
  sstore 36 (wadd w4 4)
  sstore 37 (wadd w5 5)
  sstore 38 (wadd w6 6)
  sstore 39 (wadd w7 7)
  sstore 40 (wadd w8 8)
  sstore 41 (wadd w9 9)
  sstore 42 (wadd w10 10)
  sstore 43 (wadd w11 11)
  sstore 44 (wadd w12 12)
  sstore 45 (wadd w13 13)
  sstore 46 (wadd w14 14)
  sstore 47 (wadd w15 15)
  sstore 48 (wadd w16 16)
  sstore 49 (wadd w17 17)
  sstore 50 (wadd w18 18)

tx_dispatch dispatch [asked, pairs, either, deep]

end Found
