/- Sources that write bytes in a way that no buffer has a rule for: each is
   refused where it is read, with the reason. The loop whose count nothing
   bounds is refused by the search (Test/Tx/Buffer). What compiles is in
   tests/dynamic and tests/pieces. -/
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
  Core.req (decide (slots.len < 2^64)) []
  let y ← x.bytes
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val]
  returnBytes (encoded [.ofBytes y, .ofWords out])
/--
error: the list that a loop wrote comes right after words, and nothing follows it
-/
#guard_msgs in tx_dispatch behinds [behind]

@[external "stop(bytes32[])(bytes32[])"]
def stop (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  Core.req (decide (slots.len < 2^64)) []
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    out := out ++ [s.val]
    if s.val = 0 then break
  returnBytes (encoded [.ofWords out])
/--
error: a turn that has added its word to the list ends there. Keep what tells it to stop in a variable and `break` first in the next turn
-/
#guard_msgs in tx_dispatch stops [stop]

@[external "odd(bytes32[])(bytes32[])"]
def odd (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  Core.req (decide (slots.len < 2^64)) []
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    if s.val ≠ 0 then out := out ++ [s.val]
  returnBytes (encoded [.ofWords out])
/--
error: a turn of a loop that writes a list adds a word or leaves the loop: `break` where there is none to add
-/
#guard_msgs in tx_dispatch odds [odd]

@[external "store(bytes32[])(bytes32[])"]
def store (slots : CallArray Bytes32) : Tx (List Nat) := tarn_do
  Core.req (decide (slots.len < 2^64)) []
  let mut out : List Nat := []
  for i in [0:slots.len] do
    let s ← slots.item i
    sstore 1 s.val
    out := out ++ [s.val]
  returnBytes (encoded [.ofWords out])
/--
error: while a loop writes a list, and until the list is handed over, a method can read, check and choose the word that a turn adds
-/
#guard_msgs in tx_dispatch stores [store]

end Test.Tx.Written
