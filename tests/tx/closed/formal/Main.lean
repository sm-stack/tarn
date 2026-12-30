/- Word inputs and two widths of STATICCALL address. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

@[external "sha2(bytes32)(bytes32)"]
def sha2Word (b : Bytes32) : Tx Bytes32 := do
  let digest ← Tx.precompile .sha256 [b.val]
  return Word256.ofNat digest

@[external "verify(uint256)(uint256)"]
def p256 (x : U256) : Tx U256 := do
  let result ← Tx.precompile .p256Verify [x.val,0,0,0,0]
  return Word256.ofNat result

tx_dispatch dispatch [sha2Word, p256]
