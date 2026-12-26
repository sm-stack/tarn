/- Bytes put together from pieces: what is shorter than a word, the bytes that
   a call returned and a list whose loop stops early. The names are those of
   Safe's and the order is of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Pieces

storage! S {
  modules : Mapping Address Address,
  handler : Address
}

/-- The calldata and the 20 bytes of the caller go to the handler, and what it
    returns goes back. -/
def forwarded : Tx (List Nat) := do
  Core.req (decide ((← Core.callSize) < 2^64)) []
  let to ← S.handler.get
  let r ← Tx.call to.val 0 (← gas) ((← Tx.calldata) ++ bytesOf 20 (← caller))
  succeed r
  relay r.2

/-- 0x1901 and two hashes: 66 bytes. -/
@[external "encodeTransactionData(bytes32,bytes32)(bytes)"]
def encode (domain hash : Bytes32) : Tx (List Nat) := do
  returnBytes (encoded [.ofBytes (bytesOf 2 0x1901 ++ bytesOf 32 domain.val ++ bytesOf 32 hash.val)])

/-- The hash of the same bytes. -/
@[external "transactionHash(bytes32,bytes32)(bytes32)"]
def digest (domain hash : Bytes32) : Tx (List Nat) := do
  return [← hashBytes (bytesOf 2 0x1901 ++ bytesOf 32 domain.val ++ bytesOf 32 hash.val)]

/-- Whether a call succeeded and what it returned. -/
@[external "execute(address,bytes)(bool,bytes)"]
def execute (to : Address) (data : CallBytes) : Tx (List Nat) := do
  let r ← Tx.call to.val 0 (← gas) (← data.bytes)
  let n ← replySize r.2
  Core.req (decide (n < 2^64)) []
  returnBytes (encoded [.word (boolWord r.1), .ofBytes (replyBytes r.2)])

/-- Runs code of another account here and takes back what it did: a revert
    with whether it succeeded, how many bytes it returned and those. -/
@[external "simulateAndRevert(address,bytes)()"]
def simulate (to : Address) (data : CallBytes) : Tx (List Nat) := do
  let r ← Tx.delegate to.val (← gas) (← data.bytes)
  let n ← replySize r.2
  Core.req (decide (n < 2^64)) []
  throw (wordsBytes [boolWord r.1, n] ++ replyBytes r.2)

/-- `n` slots from `from_` on, as bytes. -/
@[external "getStorageAt(uint256,uint256)(bytes)"]
def slots (from_ n : U256) : Tx (List Nat) := do
  Core.req (decide (n.val < 2^59)) []
  let mut out : List Nat := []
  for i in [0:n.val] do
    let w ← readSlot (wadd from_.val i)
    out := out ++ [w.val]
  returnBytes (encoded [.ofBytes (wordsBytes out)])

/-- At most `n` modules of the list after `start`, and where the next page
    starts: 1 where the list is over, else the last of these. -/
@[external "getModulesPaginated(address,uint256)(address[],address)"]
def page (start : Address) (n : U256) : Tx (List Nat) := do
  Core.req (decide (n.val < 2^64)) []
  let mut next ← S.modules.get start
  let mut last := start
  let mut out : List Nat := []
  for _ in [0:n.val] do
    if next = 0 then break
    if next = 1 then break
    out := out ++ [next.val]
    last := next
    next ← S.modules.get next
  let after := if next = 1 then next else last
  returnBytes (encoded [.ofWords out, .word after.val])

/-- What the first call returned goes into the second, and what that returned
    goes back. -/
@[external "relayed(address,address)(bytes)"]
def relayed (first second : Address) : Tx (List Nat) := do
  let r ← Tx.static first.val (W-2) []
  let n ← replySize r.2
  Core.req (decide (n < 2^64)) []
  let s ← Tx.call second.val 0 (← gas) (replyBytes r.2)
  let k ← replySize s.2
  Core.req (decide (k < 2^64)) []
  returnBytes (encoded [.ofBytes (replyBytes s.2)])

@[external "setHandler(address)()"]
def setHandler (to : Address) : Tx Unit := S.handler.set to

@[external "enable(address)()"]
def enable (module : Address) : Tx Unit := do
  Core.req (module ≠ 0 ∧ module ≠ 1) []
  let first ← S.modules.get 1
  S.modules.set module (if first = 0 then 1 else first)
  S.modules.set 1 module

tx_dispatch dispatch [encode, digest, execute, simulate, slots, page, relayed, setHandler, enable]
  fallback forwarded

end Pieces
