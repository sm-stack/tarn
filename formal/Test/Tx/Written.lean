/- Sources that write bytes in a way that no buffer has a rule for: each is
   refused where it is read, with the reason. The loop whose count nothing
   bounds is refused by the search (Test/Tx/Buffer). What compiles is in
   tests/dynamic, tests/pieces, tests/stacked, tests/pair, tests/lists and
   tests/memtable. -/
import Tarn.Tx.Dispatch

namespace Test.Tx.Written
open Tarn hiding dispatch
open Tarn.Tx

-- 256 is no byte.
@[external "big()()"]
def big : Tx (List Nat) := tarn_do
  returnBytes [256]
/--
error: bytes are made of words, bytes of the calldata or of a reply and the list that a loop wrote, not [256]
-/
#guard_msgs in tx_dispatch bigs [big]

@[external "bigLog()()"]
def bigLog : Tx (List Nat) := tarn_do
  logBytes [] [256]
  return []
/--
error: bytes are made of words, bytes of the calldata or of a reply and the list that a loop wrote, not [256]
-/
#guard_msgs in tx_dispatch bigLogs [bigLog]

-- 33 bytes are no part of a word.
@[external "wide(uint256)(uint256)"]
def wide (x : U256) : Tx (List Nat) := tarn_do
  return [← hashBytes (bytesOf 33 x.val)]
/--
error: bytes are made of words, bytes of the calldata or of a reply and the list that a loop wrote, not bytesOf 33
-/
#guard_msgs (substring := true) in tx_dispatch wides [wide]

-- `hashBytes` takes any number of words.
@[external "eight(uint256)(uint256)"]
def eight (x : U256) : Tx (List Nat) := tarn_do
  return [← Core.hashPacked [(x.val,0,32), (1,0,32), (2,0,32), (3,0,32), (4,0,32), (5,0,32), (6,0,32), (7,0,32)]]
/-- error: a hash takes at most seven parts -/
#guard_msgs in tx_dispatch eights [eight]

@[external "reply(bytes)(bytes)"]
def reply (x : CallBytes) : Tx (List Nat) := tarn_do
  let r ← Tx.call 5 0 (← gas) (encoded [.ofBytes (← x.bytes)])
  returnBytes r.2
/--
error: a list that a method holds is not bytes to write, unless a loop wrote it. `Tx.relay` returns a whole reply
-/
#guard_msgs in tx_dispatch replies [reply]

@[external "unread(bytes)(bytes)"]
def unread (x : CallBytes) : Tx (List Nat) := tarn_do
  let r ← Tx.call 5 0 (← gas) (← x.bytes)
  returnBytes (replyBytes r.2)
/--
error: the bytes of a reply are written once their length is known: `let n ← replySize r.2` and `Core.req (decide (n < 2^64)) []` before them
-/
#guard_msgs in tx_dispatch unreads [unread]

@[external "early(bytes)(bytes,bytes)"]
def early (x : CallBytes) : Tx (List Nat) := tarn_do
  let y ← x.bytes
  let r ← Tx.call 5 0 (← gas) y
  let n ← replySize r.2
  Core.req (decide (n < 2^64)) []
  returnBytes (encoded [.ofBytes (replyBytes r.2), .ofBytes y])
/-- error: the bytes of a reply are the last tail of `encoded` -/
#guard_msgs in tx_dispatch earlies [early]

-- The place of the second tail would be the length of the bytes before it.
@[external "behind(bytes32[],bytes)(bytes32[],bytes)"]
def behind (slots : CallArray Bytes32) (x : CallBytes) : Tx (List Nat) := tarn_do
  let y ← x.bytes
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val]
  returnBytes (encoded [.ofBytes y, .ofWords out])
/--
error: the list that a loop wrote comes right after words, and once
-/
#guard_msgs in tx_dispatch behinds [behind]

@[external "stop(bytes32[])(bytes32[])"]
def stop (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val]
    if s.val = 0 then break
  returnBytes (encoded [.ofWords out])
/--
error: how many words a list has is known after a loop in which each turn adds one and a turn that leaves adds none. Count them in a variable, and write `wordsBytes [32, count] ++ wordsBytes out` in place of `encoded [.ofWords out]`
-/
#guard_msgs in tx_dispatch stops [stop]

@[external "odd(bytes32[])(bytes32[])"]
def odd (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    if s.val ≠ 0 then out := out ++ [s.val]
  returnBytes (encoded [.ofWords out])
/--
error: how many words a list has is known after a loop in which each turn adds one and a turn that leaves adds none. Count them in a variable, and write `wordsBytes [32, count] ++ wordsBytes out` in place of `encoded [.ofWords out]`
-/
#guard_msgs in tx_dispatch odds [odd]

@[external "store(bytes32[])(bytes32[])"]
def store (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    sstore 1 s.val
    out := out ++ [s.val]
  returnBytes (encoded [.ofWords out])
/--
error: while a loop writes a list or a table, and until that is handed over or indexed for the last time, a method can read, check, choose, loop, hash, log, call and end. It writes no storage, and no two of its paths meet
-/
#guard_msgs in tx_dispatch stores [store]

-- A word of the reply that the same turn asked for.
@[external "word(bytes32[],address)()"]
def word_ (slots : CallArray Bytes32) (to : Address) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    let r ← Tx.call to.val 0 (← gas) (wordsBytes [s.val])
    out := out ++ [(← replyWord r.2 0).val, i]
  logBytes [1] (wordsBytes out)
tx_dispatch words_ [word_]

-- The reply of the call before the loop is gone in the second turn.
@[external "gone(bytes32[],address)()"]
def gone (slots : CallArray Bytes32) (to : Address) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let first ← Tx.call to.val 0 (← gas) (wordsBytes [1])
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    let n ← replySize first.2
    let r ← Tx.call to.val 0 (← gas) (wordsBytes [s.val])
    succeed r
    out := out ++ [n, i]
  logBytes [1] (wordsBytes out)
/--
error: a reply from before a loop is read in it or after it, and the loop makes a call
-/
#guard_msgs in tx_dispatch gones [gone]

@[external "three(bytes32[])()"]
def three (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  let mut last : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
    other := other ++ [i, i]
    last := last ++ [i]
  logBytes [1] (wordsBytes out)
  logBytes [1] (wordsBytes other)
  logBytes [1] (wordsBytes last)
/--
error: a loop writes at most two lists
-/
#guard_msgs in tx_dispatch threes [three]

-- The list that goes last starts again in a turn, with the other one above it.
@[external "lowAnew(bytes32[])()"]
def lowAnew (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
    other := [i]
  logBytes [1] (wordsBytes out)
  logBytes [1] (wordsBytes other)
/--
error: of two lists that a loop writes the one that is handed over last lies under the other. A turn only adds words to it: it neither starts it again nor hands it over
-/
#guard_msgs in tx_dispatch lowAnews [lowAnew]

-- A turn hands over the list that goes last.
@[external "lowEarly(bytes32[])()"]
def lowEarly (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
    other := other ++ [i]
    logBytes [2] (wordsBytes other)
  logBytes [1] (wordsBytes out)
  logBytes [1] (wordsBytes other)
/--
error: of two lists that a loop writes the one that is handed over last lies under the other. A turn only adds words to it: it neither starts it again nor hands it over
-/
#guard_msgs in tx_dispatch lowEarlies [lowEarly]

-- One list goes before and after the other.
@[external "again(bytes32[])()"]
def again (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
    other := other ++ [i]
  logBytes [1] (wordsBytes out)
  logBytes [1] (wordsBytes other)
  logBytes [1] (wordsBytes out)
/--
error: of two lists that a loop writes the one that is handed over last lies under the other: hand the other over for the last time before it
-/
#guard_msgs in tx_dispatch agains [again]

-- Nothing takes the second list after the loop.
@[external "single(bytes32[])()"]
def single (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
    other := other ++ [i]
    logBytes [2] (wordsBytes other)
  logBytes [1] (wordsBytes out)
/--
error: each of two lists that a loop writes is handed over after the loop
-/
#guard_msgs in tx_dispatch singles [single]

-- Both lists in the bytes of one log.
@[external "joined(bytes32[])()"]
def joined (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
    other := other ++ [i]
  logBytes [1] (wordsBytes out ++ wordsBytes other)
/--
error: the list that a loop wrote comes right after words, and once
-/
#guard_msgs in tx_dispatch joineds [joined]

-- The list with something behind it, and then without.
@[external "less(bytes32[])()"]
def less (slots : CallArray Bytes32) : Tx Unit := do
  Core.req (decide (slots.len < 2^59)) []
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val, i]
  logBytes [1] (wordsBytes out ++ wordsBytes [3, 4])
  logBytes [1] (wordsBytes out)
/--
error: a list was handed over with other bytes behind it before. Those lie there: hand it over with nothing behind it first
-/
#guard_msgs in tx_dispatch lesses [less]

-- A loop in the turn adds to the list that is handed over last.
@[external "lower(bytes32[])()"]
def lower (slots : CallArray Bytes32) : Tx Unit := tarn_do
  let mut out : List Nat := []
  let mut other : List Nat := []
  for i in [0:slots.len] do
    out := out ++ [i]
    for j in [0:slots.len] do
      other := other ++ [(← slots.item j).val]
  logBytes [1] (wordsBytes out)
  logBytes [2] (wordsBytes other)
/--
error: of two lists that a loop writes the one that is handed over last lies under the other. A turn only adds words to it: it neither starts it again nor hands it over
-/
#guard_msgs in tx_dispatch lowers [lower]

-- A list in a turn that writes a list, itself in a turn that writes a list.
@[external "third(bytes32[])()"]
def third (slots : CallArray Bytes32) : Tx Unit := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let mut mid : List Nat := []
    for j in [0:slots.len] do
      let mut own : List Nat := []
      for k in [0:slots.len] do
        own := own ++ [(← slots.item k).val, i, j]
      mid := mid ++ [← hashBytes (wordsBytes own)]
    out := out ++ [← hashBytes (wordsBytes mid)]
  logBytes [1] (wordsBytes out)
/-- error: a loop writes a list while two others lie open -/
#guard_msgs in tx_dispatch thirds [third]

-- Two lists of a turn while the list of all turns lies open.
@[external "twoOn(bytes32[])()"]
def twoOn (slots : CallArray Bytes32) : Tx Unit := tarn_do
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let mut a : List Nat := []
    let mut b : List Nat := []
    for j in [0:slots.len] do
      let s ← slots.item j
      a := a ++ [s.val]
      b := b ++ [i, j]
    out := out ++ [← hashBytes (wordsBytes a), ← hashBytes (wordsBytes b)]
  logBytes [1] (wordsBytes out)
/-- error: a loop that writes two lists starts while another list lies open -/
#guard_msgs in tx_dispatch twoOns [twoOn]

-- Paths meet while the list lies open and another loop is to come.
set_option tarn.joins 0 in
@[external "meets(bytes32[])()"]
def meets (slots : CallArray Bytes32) : Tx Unit := tarn_do
  let mut out : List Nat := []
  let mut sum : U256 := 0
  for i in [0:slots.len] do
    out := out ++ [(← slots.item i).val]
  for i in [0:slots.len] do
    if i = 3 then sum := 1
    out := out ++ [i, sum.val]
  logBytes [1] (wordsBytes out)
  if sum = 1 then sstore 1 1 else sstore 2 1
  sstore 3 sum.val
/--
error: no rule for a second loop between one that writes a list and a place where paths meet. Hand the list over before it
-/
#guard_msgs in set_option tarn.joins 0 in tx_dispatch meetings [meets]

/-! ### An array that is a table

One loop makes it with a `push` at the end of each turn. Later ones read and
write its words. -/
section
open Tarn.Surface

-- It grows only in the loop that makes it.
@[external "later(uint256[])()"]
def later (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  for _ in [0:3] do
    t := t.push 1
  sstore 0 (← Checked.get t 0).val
/--
error: a table grows in the loop that makes it, by one element at the end of each turn: `t := t.push x`
-/
#guard_msgs in tx_dispatch laters [later]

-- A turn that adds a word or none.
@[external "someTurns(uint256[])()"]
def someTurns (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    if i = 1 then t := t.push (← xs.item i)
  sstore 0 (← Checked.get t 0).val
/--
error: each turn of a loop that makes a table adds one element to it: `t := t.push x`
-/
#guard_msgs in tx_dispatch somes [someTurns]

-- Words that the source lists.
@[external "literal(uint256[])()"]
def literal (xs : CallArray U256) : Tx Unit := do
  let t : Array U256 := #[1,2]
  sstore 1 (← Checked.get t xs.len).val
/--
error: an element is read or written of an array that no loop made, or of a table as it was before a write. Start with `let mut t : Array U256 := #[]` and add one element in each turn, `t := t.push x`
-/
#guard_msgs in tx_dispatch literals [literal]

-- The table from before a write.
@[external "old(uint256[])()"]
def old (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  let before := t
  t ← Checked.set t 0 5
  sstore 0 (← Checked.get before 0).val
/--
error: an element is read or written of an array that no loop made, or of a table as it was before a write. Start with `let mut t : Array U256 := #[]` and add one element in each turn, `t := t.push x`
-/
#guard_msgs in tx_dispatch olds [old]

-- A write in a turn that the next turn does not see.
@[external "lost(uint256[])()"]
def lost (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  let u ← Checked.set t 0 9
  for i in [0:3] do
    let _ ← Checked.set u i 9
    logWords [] [i]
  sstore 1 (← Checked.get u 0).val
/--
error: an element of a table was written, and what follows uses the table from before that. Write `t ← Checked.set t i x`
-/
#guard_msgs in tx_dispatch losts [lost]

-- Two of them.
@[external "twoTables(uint256[])()"]
def twoTables (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  let mut u : Array U256 := #[]
  for i in [0:xs.len] do
    u := u.push (← xs.item i)
  sstore 0 (← Checked.get t 0).val
  sstore 1 (← Checked.get u 0).val
/--
error: a loop makes a table while a list or another table is there
-/
#guard_msgs in tx_dispatch twos [twoTables]

-- A list while the table is there.
@[external "listed(uint256[])()"]
def listed (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  let mut out : List Nat := []
  for i in [0:t.size] do
    out := out ++ [(← Checked.get t i).val]
  logBytes [] (wordsBytes out)
/--
error: a loop writes a list while a table is there
-/
#guard_msgs in tx_dispatch listeds [listed]

-- A write to storage before the last use.
@[external "storedEarly(uint256[])()"]
def storedEarly (xs : CallArray U256) : Tx Unit := do
  let mut t : Array U256 := #[]
  for i in [0:xs.len] do
    t := t.push (← xs.item i)
  sstore 0 1
  sstore 1 (← Checked.get t 0).val
/--
error: while a loop writes a list or a table, and until that is handed over or indexed for the last time, a method can read, check, choose, loop, hash, log, call and end. It writes no storage, and no two of its paths meet
-/
#guard_msgs in tx_dispatch storedEarlies [storedEarly]

end

end Test.Tx.Written
