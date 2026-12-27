/- A table with a fallback whose methods end in each way: with no result, with a
   word, with bytes and in a revert with bytes. The build finds them by halves of
   their selectors, so each end stands before the fallback in the code. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Ends

storage! S {
  handler : Address,
  sum : U256,
  notes : Mapping U256 U256
}

/-- What no method takes goes to the handler with a byte after it. -/
def forwarded : Tx (List Nat) := do
  Core.req (decide ((← Core.callSize) < 2^64)) []
  let to ← S.handler.get
  let r ← Tx.call to.val 0 (← gas) ((← Tx.calldata) ++ bytesOf 1 0xff)
  succeed r
  relay r.2

@[payable] def paid : Tx Unit := tarn_do
  S.sum.set (← (← S.sum.get) + (1 : U256))

@[external "setHandler(address)()"]
def setHandler (to : Address) : Tx Unit := S.handler.set to

@[external "put(uint256,uint256)()"]
def put (at_ value : U256) : Tx Unit := S.notes.set at_ value

@[external "clear(uint256)()"]
def clear (at_ : U256) : Tx Unit := do
  if (← S.notes.get at_) ≠ 0 then S.notes.set at_ 0

@[external "note(uint256)(uint256)"]
def note (at_ : U256) : Tx U256 := S.notes.get at_

@[external "sum()(uint256)"]
def sum : Tx U256 := S.sum.get

/-- Bytes in a log, and no result. -/
@[external "tell(uint256,bytes)()"]
def tell (topic : U256) (data : CallBytes) : Tx Unit := do
  logBytes [topic.val] (← data.bytes)

/-- Bytes returned. -/
@[external "echo(bytes)(bytes)"]
def echo (data : CallBytes) : Tx (List Nat) := do
  returnBytes (encoded [.ofBytes (← data.bytes)])

/-- Bytes returned on one way, and a revert with bytes on the other. -/
@[external "ask(address,bytes)(bytes)"]
def ask (to : Address) (data : CallBytes) : Tx (List Nat) := do
  let r ← Tx.static to.val (W-2) (← data.bytes)
  let n ← replySize r.2
  Core.req (decide (n < 2^64)) []
  if r.1 then returnBytes (encoded [.ofBytes (replyBytes r.2)])
  else throw (wordsBytes [n] ++ replyBytes r.2)

/-- A revert with bytes, always. -/
@[external "refuse(bytes)()"]
def refuse (data : CallBytes) : Tx (List Nat) := do
  throw (wordsBytes [0x7e] ++ (← data.bytes))

tx_dispatch dispatch [setHandler, put, clear, note, sum, tell, echo, ask, refuse] receive paid fallback forwarded

end Ends
