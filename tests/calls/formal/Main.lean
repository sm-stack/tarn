/- Each kind of call of unknown code, once, and each thing that is read of a
   reply. The contract is made for the checker's rules and does nothing
   useful. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

storage! Calls { count : U256, last : U256, target : Address }

abbrev value_ : Nat := 0x3fa4f245
abbrev add_ : Nat := 0x771602f7

-- The slot is written, the call is made and the slot is read again. The
-- callee may have changed it.
@[external "pay(address,uint256)(uint256)"]
def pay (to : Address) (amount : U256) : Tx U256 := tarn_do
  let count ← Calls.count.get
  let next ← count + (1 : U256)
  Calls.count.set next
  let r ← Tx.call to.val amount.val 50000 []
  succeed r
  let now ← Calls.count.get
  return now

/-- Two words sent as they are, and the first word of the reply. -/
@[external "send(address,uint256,uint256)(uint256)"]
def send (to : Address) (x y : U256) : Tx U256 := tarn_do
  let (ok, data) ← Tx.call to.val 0 (W - 2) (wordsBytes [x.val, y.val])
  Core.req ok []
  let size ← replySize data
  Core.req (32 ≤ size) []
  let word ← replyWord data 0
  Calls.last.set word
  return word

@[external "borrow(address,uint256,uint256)(uint256)"]
def borrow (code : Address) (x y : U256) : Tx (List Nat) := tarn_do
  let r ← Tx.callcode code.val x.val (W - 1) (callData add_ [x.val, y.val])
  succeed r
  relay r.2

/-- Another account's word plus ours. It writes nothing. -/
@[external "sum(address,uint256)(uint256)"]
def sum (other : Address) (off : U256) : Query U256 := tarn_do
  let size ← Query.codeSize other.val
  Core.req (0 < size) []
  let r ← Query.static other.val (W - 2) (callData value_ [])
  Query.succeed r
  let n ← Query.replySize r.2
  Core.req (32 ≤ n) []
  let word ← Query.replyWord r.2 off.val
  return word

/-- The slot is read on both sides of a STATICCALL, under which nobody can
    write it. The second read costs nothing, unlike the one in `pay`. -/
@[external "around(address)(uint256)"]
def around (other : Address) : Tx U256 := tarn_do
  let before ← Calls.last.get
  let r ← Tx.static other.val (W - 2) (callData value_ [])
  succeed r
  let n ← replySize r.2
  Core.req (32 ≤ n) []
  let word ← replyWord r.2 0
  let now ← Calls.last.get
  let part ← word + before
  let all ← part + now
  return all

@[external "setTarget(address)()"]
def setTarget (to : Address) : Tx (List Nat) := tarn_do
  Calls.target.set to
  return []

def got : Tx Unit := tarn_do
  let value ← received
  Calls.last.set value

/-- Everything else runs the target's code here. -/
@[payable]
def forward : Tx (List Nat) := tarn_do
  let to ← Calls.target.get
  let data ← Tx.calldata
  let r ← Tx.delegate to.val (W - 1) data
  succeed r
  relay r.2

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

tx_dispatch dispatch [pay, send, borrow, sum, around, setTarget] receive got fallback forward
