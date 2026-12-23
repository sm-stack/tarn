/- A flash lender as in ERC-3156. The borrower is called with the bytes that
   came with the loan, after four words, and has to answer with the hash that
   the standard names. There is no lock: the lender keeps no state of its own. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

/-- `keccak256("ERC3156FlashBorrower.onFlashLoan")`. -/
abbrev MAGIC : Nat := 0x439148f0bbc682ca079e46d6e2c2f0c1e3b820f1a291b069d8882abf8cf18dd9

error! Refused (token : Address)
error! NotAccepted

/-- A token has to answer with the word 1. -/
def told (token : Address) (r : Bool × List Nat) : Tx Unit := do
  succeed r
  Core.req (32 ≤ (← replySize r.2)) (Refused token)
  Core.req ((← replyWord r.2 0).val = 1) (Refused token)

/-- Nine basis points, rounded down. -/
def feeOf (amount : U256) : Tx U256 := do return (← (← amount * (9 : U256)) / (10000 : U256))

@[external "flashFee(address,uint256)(uint256)"]
def flashFee (_token : Address) (amount : U256) : Tx U256 := feeOf amount

@[external "flashLoan(address,address,uint256,bytes)(bool)"]
def flashLoan (receiver token : Address) (amount : U256) (data : CallBytes) : Tx (List Nat) := do
  let fee ← feeOf amount
  let self ← address
  told token (← call token.val 0 (← gas) (callData 0xa9059cbb [receiver.val, amount.val]))
  let input ← Tx.forward 0x23e30c8b [← caller, token.val, amount.val, fee.val] data
  let r ← call receiver.val 0 (← gas) input
  succeed r
  Core.req (32 ≤ (← replySize r.2)) NotAccepted
  Core.req ((← replyWord r.2 0).val = MAGIC) NotAccepted
  let owed ← amount + fee
  told token (← call token.val 0 (← gas) (callData 0x23b872dd [receiver.val, self, owed.val]))
  return [1]

tx_dispatch dispatch [flashFee, flashLoan]
