/- Lists that a loop writes with more than one word a turn, that a turn starts
   anew, that go to more than one taker and that lie open while a turn hashes,
   calls and logs other bytes. The names are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Stacked

error! Missing (at_ : U256)

/-- Five words a turn, one of them below 2^160, and two before them all. -/
@[external "received(uint256[],address)()"]
def received (amounts : CallArray U256) (to : Address) : Tx Unit := do
  Core.req (decide (amounts.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:amounts.len] do
    let amount ← amounts.item i
    out := out ++ [2, to.val, i, amount.val, 7]
  logBytes [1] (wordsBytes [1, amounts.len] ++ wordsBytes out)

/-- The same bytes logged and sent to two accounts, and no word is computed
    twice. -/
@[external "twice(uint256[],address,address)()"]
def twice (amounts : CallArray U256) (first second : Address) : Tx Unit := do
  Core.req (decide (amounts.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:amounts.len] do
    let amount ← amounts.item i
    out := out ++ [amount.val]
  logBytes [1] (wordsBytes [amounts.len] ++ wordsBytes out)
  let r ← Tx.call first.val 0 (← gas) (bytesOf 4 0x01e4d72a ++ (wordsBytes [amounts.len] ++ wordsBytes out))
  succeed r
  let s ← Tx.call second.val 0 (← gas) (bytesOf 4 0x17b1f942 ++ (wordsBytes [amounts.len] ++ wordsBytes out))
  succeed s

/-- Six words a turn between words before them and words behind them, and an
    error with an argument while the list is open. -/
@[external "executed(uint256[],address)()"]
def executed (amounts : CallArray U256) (to : Address) : Tx Unit := do
  Core.req (decide (amounts.len < 2^59)) []
  let mut items : List Nat := []
  for i in [0:amounts.len] do
    let amount ← amounts.item i
    Core.req (decide (amount.val ≠ 0)) (Missing (Word256.ofNat i))
    items := items ++ [1, 5, ← caller, to.val, 0, amount.val]
  succeed (← Tx.call to.val 0 (← gas) (bytesOf 4 0x4ce34aa2 ++
    (wordsBytes [0x20, wadd amounts.len 2, 2, 3] ++ wordsBytes items ++ wordsBytes [1, 2, 3, 4, 0, 5])))

/-- The words since the last zero. -/
@[external "since(uint256[])()"]
def since (xs : CallArray U256) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    if x.val = 0 then
      out := []
    out := out ++ [x.val]
  logBytes [1] (wordsBytes out)

/-- The hash of hashes, as EIP-712 has it for an array of structs. -/
@[external "digest(uint256[])(bytes32)"]
def digest (xs : CallArray U256) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  let mut hashes : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    hashes := hashes ++ [← hashBytes (wordsBytes [1, 2, x.val])]
  return [← hashBytes (wordsBytes hashes)]

/-- Two calls a turn and a log. The list has whether the first succeeded and how
    many bytes the second returned. The failure of the second is the method's. -/
@[external "asked(uint256[],address)()"]
def asked (xs : CallArray U256) (to : Address) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    let r ← Tx.call to.val i (← gas) (wordsBytes [x.val, i])
    let s ← Tx.static to.val (W-2) (bytesOf 4 0x01e4d72a ++ wordsBytes [x.val])
    succeed s
    logBytes [2, x.val] (wordsBytes [i])
    out := out ++ [boolWord r.1, ← replySize s.2]
  logBytes [1] (wordsBytes out)

/-- Two words for an even number, one for an odd one, none for a zero and an end
    after 7. What was there before a 5 is dropped. -/
@[external "mixed(uint256[])(bytes)"]
def mixed (xs : CallArray U256) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  let mut sum : U256 := 0
  for i in [0:xs.len] do
    let x ← xs.item i
    sum := Word256.ofNat (wadd sum.val x.val)
    if x.val = 0 then
      pure ()
    else if x.val = 5 then
      out := []
    else if x.val = 7 then
      out := out ++ [7, sum.val]
      break
    else if wand x.val 1 = 0 then
      out := out ++ [i, x.val]
    else
      out := out ++ [x.val]
  returnBytes (wordsBytes [sum.val] ++ wordsBytes out)

/-- Bytes of the calldata behind the words of a loop. -/
@[external "behind(uint256[],bytes)()"]
def behind (xs : CallArray U256) (data : CallBytes) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, i]
  logBytes [1] (wordsBytes [xs.len] ++ wordsBytes out ++ (← data.bytes))

/-- Asks the first account and, if that fails, the second one for the same. The
    whole reply of the one that did it goes back. -/
@[external "either(uint256[],address,address)(bytes)"]
def either (xs : CallArray U256) (one other : Address) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val]
  let r ← Tx.call one.val 0 (← gas) (wordsBytes [xs.len] ++ wordsBytes out)
  if r.1 then relay r.2
  else do
    let s ← Tx.call other.val 0 (← gas) (wordsBytes [xs.len] ++ wordsBytes out)
    succeed s
    relay s.2

/-- A turn hashes bytes of any length and logs a whole reply. -/
@[external "noted(uint256[],address,bytes)(bytes32)"]
def noted (xs : CallArray U256) (to : Address) (data : CallBytes) : Tx (List Nat) := do
  Core.req (decide (xs.len < 2^59)) []
  let mut hashes : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    let hash ← hashBytes (wordsBytes [x.val, i] ++ (← data.bytes))
    let r ← Tx.call to.val 0 (← gas) (bytesOf 32 hash ++ (← data.bytes))
    let n ← replySize r.2
    Core.req (decide (n < 2^64)) []
    logBytes [2] (wordsBytes [n] ++ replyBytes r.2)
    hashes := hashes ++ [hash]
  return [← hashBytes (wordsBytes hashes)]

/-- The answer to the bytes of a list is read only if it is long enough. -/
@[external "answered(uint256[],address)()"]
def answered (xs : CallArray U256) (to : Address) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, i]
  let r ← Tx.call to.val 0 (← gas) (wordsBytes [xs.len] ++ wordsBytes out)
  let size ← replySize r.2
  let x : U256 ← if 32 ≤ size then replyWord r.2 0 else pure 0
  sstore 1 x.val

/-- A log of a list, and then a word that one way of an `if` changes. -/
@[external "changed(uint256[],bool)()"]
def changed (xs : CallArray U256) (more : Bool) : Tx Unit := do
  Core.req (decide (xs.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val, i]
  logBytes [1] (wordsBytes [xs.len] ++ wordsBytes out)
  let mut x : U256 := 7
  if more then
    sstore 3 4
    x := 8
  sstore 1 x.val

tx_dispatch dispatch [received, twice, executed, since, digest, asked, mixed, behind, either, noted, answered, changed]

end Stacked
