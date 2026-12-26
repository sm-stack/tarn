/- Sources that write bytes in a way that no buffer has a rule for: each is
   refused where it is read, with the reason. The loop whose count nothing
   bounds is refused by the search (Test/Tx/Buffer). What compiles is in
   tests/dynamic. -/
import Tarn.Tx.Dispatch

namespace Test.Tx.Written
open Tarn hiding dispatch
open Tarn.Tx

-- 256 is no byte.
@[external "big()()"]
def big : Tx (List Nat) := tarn_do
  returnBytes [256]
/-- error: bytes are made of words, bytes of the calldata and the list that a loop wrote, not [256] -/
#guard_msgs in tx_dispatch bigs [big]

@[external "bigLog()()"]
def bigLog : Tx (List Nat) := tarn_do
  logBytes [] [256]
  return []
/-- error: bytes are made of words, bytes of the calldata and the list that a loop wrote, not [256] -/
#guard_msgs in tx_dispatch bigLogs [bigLog]

@[external "reply(bytes)(bytes)"]
def reply (x : CallBytes) : Tx (List Nat) := tarn_do
  let r ← Tx.call 5 0 (← gas) (encoded [.ofBytes (← x.bytes)])
  returnBytes r.2
/--
error: a list that a method holds is not bytes to write, unless a loop wrote it. `Tx.relay` returns a whole reply
-/
#guard_msgs in tx_dispatch replies [reply]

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
    if s.val = 0 then break
    out := out ++ [s.val]
  returnBytes (encoded [.ofWords out])
/--
error: a loop that writes a list ends after its last turn: no `break` and no return inside it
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
error: each turn of a loop that writes a list adds one word to its end: `out := out ++ [x]`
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
