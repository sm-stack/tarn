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

interface! IERC20 {
  "transfer(address,uint256)(bool)" (to : Address) (amount : U256) : Bool
  "transferFrom(address,address,uint256)(bool)" (from : Address) (to : Address) (amount : U256) : Bool
}

interface! IERC3156FlashBorrower {
  "onFlashLoan(address,address,uint256,uint256,bytes)(bytes32)"
    (initiator : Address) (token : Address) (amount : U256) (fee : U256) (data : CallBytes) : Bytes32
}

/-- Nine basis points, rounded down. -/
def feeOf (amount : U256) : Tx U256 := do return (← (← amount * (9 : U256)) / (10000 : U256))

@[external "flashFee(address,uint256)(uint256)"]
def flashFee (_token : Address) (amount : U256) : Tx U256 := feeOf amount

@[external "flashLoan(address,address,uint256,bytes)(bool)"]
def flashLoan (receiver token : Address) (amount : U256) (data : CallBytes) : Tx (List Nat) := do
  let fee ← feeOf amount
  let self := Address.ofWord (← address)
  let sent ← IERC20.transfer token receiver amount
  Core.req sent (Refused token)
  let answer ← IERC3156FlashBorrower.onFlashLoan receiver (Address.ofWord (← caller)) token amount fee data
  Core.req (answer.val = MAGIC) NotAccepted
  let repaid ← IERC20.transferFrom token receiver self (← amount + fee)
  Core.req repaid (Refused token)
  return [1]

tx_dispatch dispatch [flashFee, flashLoan]
