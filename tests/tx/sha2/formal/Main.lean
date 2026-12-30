/- The four SHA-256 overloads from the stateless Solady fixture. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

def digest (off len : Nat) : Tx Bytes32 := do
  return Word256.ofNat (← Tx.precompileSlice .sha256 off len)

def between (b : CallBytes) (first last : U256) : Tx Bytes32 := do
  if last ≤ first then return ← digest 0 0
  digest (wadd b.off first.val) (wsub last.val first.val)

@[external "sha2(bytes32)(bytes32)"]
def sha2Word (b : Bytes32) : Tx Bytes32 := do
  return Word256.ofNat (← Tx.precompile .sha256 [b.val])

@[external "sha2(bytes,uint256,uint256)(bytes32)"]
def sha2Part (b : CallBytes) (first last : U256) : Tx Bytes32 := do
  let mut last := last
  if b.len < last.val then last := Word256.ofNat b.len
  between b first last

@[external "sha2(bytes,uint256)(bytes32)"]
def sha2From (b : CallBytes) (first : U256) : Tx Bytes32 := between b first (Word256.ofNat b.len)

@[external "sha2(bytes)(bytes32)"]
def sha2All (b : CallBytes) : Tx Bytes32 := digest b.off b.len

tx_dispatch dispatch [sha2Word, sha2Part, sha2From, sha2All]
