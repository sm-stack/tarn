/- Calls of a token that may answer with no data, as USDT does. A call counts
   if it did not fail and its answer is a true word, or is empty and the token
   has code. Any other answer reverts with an error of the caller's, and a
   call that failed reverts with the token's own data.

   Nothing here says what the token did. A balance after the call is the
   token's to tell. The error is OpenZeppelin's. To have it in its ABI a
   contract declares its own with `error!` and passes it. -/
import Tarn.Tx.Schema
import Tarn.Tx.Answers

namespace Tarn.Tx.Std.SafeERC20
open Surface

abbrev failed.signature : String := "SafeERC20FailedOperation(address)"
abbrev failed.selector : Nat := 0x5274afe7
def failed (token : Address) : List Nat := callData failed.selector [token.val]

/-- What the answer `data` of a call that did not fail has to be. -/
def answered (token : Address) (data refusal : List Nat) : Tx Unit :=
  replySize data >>= fun size =>
    if size = 0 then codeSize token.val >>= fun code => Core.req (code ≠ 0) refusal
    else Core.req (32 ≤ size) refusal >>= fun _ => replyWord data 0 >>= fun word => Core.req (word.val = 1) refusal

/-- Calls the token with all the gas and no value. -/
def confirmed (token : Address) (input refusal : List Nat) : Tx Unit := do
  let left ← gas
  let reply ← call token.val 0 left input
  succeed reply
  answered token reply.2 refusal

abbrev transfer.signature : String := "transfer(address,uint256)"
abbrev transfer.selector : Nat := 0xa9059cbb
def transfer (token dst : Address) (amount : U256) (refusal : Address → List Nat := failed) : Tx Unit :=
  confirmed token (callData transfer.selector [dst.val,amount.val]) (refusal token)

abbrev transferFrom.signature : String := "transferFrom(address,address,uint256)"
abbrev transferFrom.selector : Nat := 0x23b872dd
def transferFrom (token src dst : Address) (amount : U256) (refusal : Address → List Nat := failed) : Tx Unit :=
  confirmed token (callData transferFrom.selector [src.val,dst.val,amount.val]) (refusal token)

abbrev approve.signature : String := "approve(address,uint256)"
abbrev approve.selector : Nat := 0x095ea7b3
/-- Some tokens refuse to change an allowance that is not zero. Approve zero
    first for those. -/
def approve (token spender : Address) (amount : U256) (refusal : Address → List Nat := failed) : Tx Unit :=
  confirmed token (callData approve.selector [spender.val,amount.val]) (refusal token)

/-- For a Spec: when a call that did not fail counts, `t` being the state after it. -/
def Counts (allowed : Allowed) (token : Address) (t : Own) (data : List Nat) : Prop :=
  (data.length % W = 0 ∧ ∃ size, allowed (.codeSize token.val) t size ∧ size % W ≠ 0) ∨
  (32 ≤ data.length % W ∧ replyAt data 0 = 1)

end Tarn.Tx.Std.SafeERC20

tx_inline Tarn.Tx.Std.SafeERC20.failed
tx_inline Tarn.Tx.Std.SafeERC20.answered
tx_inline Tarn.Tx.Std.SafeERC20.confirmed
tx_inline Tarn.Tx.Std.SafeERC20.transfer
tx_inline Tarn.Tx.Std.SafeERC20.transferFrom
tx_inline Tarn.Tx.Std.SafeERC20.approve
