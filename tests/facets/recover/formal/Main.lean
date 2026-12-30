/- A contract that a test splits at a limit made up there, so that the method
   that asks ecrecover is in a facet. The REVERT after that call lies inside of a
   sequence that the layout keeps whole, and needs room for a mark as well. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Recover

event! Signed (indexed signer : Address) (total : U256)
error! NotASigner (v : U256)

storage! S { total : U256, count : Mapping Address U256 }

@[external "total()(uint256)"]
def total : View U256 := S.total.get

@[external "add(uint256)(uint256)"]
def add (x : U256) : Tx U256 := do
  let old ← S.total.get
  let new ← old + x
  S.total.set new
  return new

/-- Adds `x` for whoever signed `digest`. The nth call for one signer needs an
    `x` of at least n. -/
@[external "sign(bytes32,uint8,bytes32,bytes32,uint256)(address)"]
def sign (digest : Bytes32) (v : U256) (r s : Bytes32) (x : U256) : Tx Address := do
  let word ← Tx.recover digest.val v.val r.val s.val
  Core.req (word ≠ 0) (NotASigner v)
  let signer := Address.ofWord word
  let count ← S.count.get signer
  let next ← count + (1 : U256)
  Core.req (next.val ≤ x.val) []
  S.count.set signer next
  let old ← S.total.get
  let new ← old + x
  S.total.set new
  Signed.emit signer new
  return signer

tx_dispatch dispatch [total, add, sign]

end Recover
