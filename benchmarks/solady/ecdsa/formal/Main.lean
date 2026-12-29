-- SPDX-License-Identifier: MIT
/- ECDSA.sol of Solady: who signed a hash, the hash of a message with the
   prefix of Ethereum, and one hash for all forms of a signature. The original
   reads a signature from memory or from the calldata. Here both read the
   calldata. `emptySignature` is not here: it makes an argument for a call
   inside of Solidity. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Ecdsa

error! InvalidSignature

/-- The order of the curve, and its half rounded up. -/
abbrev N : Nat := 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
abbrev HALF_N_PLUS_1 : Nat := 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a1

/-! In the short form of ERC-2098 the highest bit of `s` says which `v`. -/

def vOf (vs : Nat) : Nat := wadd (wshr 255 vs) 27
def sOf (vs : Nat) : Nat := wshr 1 (wshl 1 vs)

/-- The `v`, `r` and `s` of a signature of 64 or 65 bytes. -/
def parts (sig : CallBytes) : Tx (Nat × Nat × Nat) := do
  let r ← View.argument sig.off
  let s ← View.argument (wadd sig.off 32)
  if sig.len = 64 then return (vOf s.val, r.val, sOf s.val)
  let v ← View.argument (wadd sig.off 64)
  return (wbyte 0 v.val, r.val, s.val)

/-! ### Who signed -/

/-- The signer. Without one it reverts. -/
def signer (hash v r s : Nat) : Tx Address := do
  let who ← Tx.recover hash v r s
  Core.req (who ≠ 0) InvalidSignature
  return Address.ofWord who

/-- The signer, or the address 0. -/
def trySigner (hash v r s : Nat) : Tx Address := do
  return Address.ofWord (← Tx.recover hash v r s)

def signerOf (hash : Bytes32) (sig : CallBytes) : Tx Address := do
  Core.req (sig.len = 64 ∨ sig.len = 65) InvalidSignature
  let (v, r, s) ← parts sig
  signer hash.val v r s

def trySignerOf (hash : Bytes32) (sig : CallBytes) : Tx Address := do
  if sig.len = 64 ∨ sig.len = 65 then
    let (v, r, s) ← parts sig
    trySigner hash.val v r s
  else return 0

@[external "recover(bytes32,bytes)(address)"]
def recoverBytes (hash : Bytes32) (sig : CallBytes) : Tx Address := signerOf hash sig

@[external "recoverCalldata(bytes32,bytes)(address)"]
def recoverCalldata (hash : Bytes32) (sig : CallBytes) : Tx Address := signerOf hash sig

@[external "recover(bytes32,bytes32,bytes32)(address)"]
def recoverShort (hash r vs : Bytes32) : Tx Address := signer hash.val (vOf vs.val) r.val (sOf vs.val)

@[external "recover(bytes32,uint8,bytes32,bytes32)(address)"]
def recoverParts (hash : Bytes32) (v : U256) (r s : Bytes32) : Tx Address := signer hash.val v.val r.val s.val

@[external "tryRecover(bytes32,bytes)(address)"]
def tryRecoverBytes (hash : Bytes32) (sig : CallBytes) : Tx Address := trySignerOf hash sig

@[external "tryRecoverCalldata(bytes32,bytes)(address)"]
def tryRecoverCalldata (hash : Bytes32) (sig : CallBytes) : Tx Address := trySignerOf hash sig

@[external "tryRecover(bytes32,bytes32,bytes32)(address)"]
def tryRecoverShort (hash r vs : Bytes32) : Tx Address := trySigner hash.val (vOf vs.val) r.val (sOf vs.val)

@[external "tryRecover(bytes32,uint8,bytes32,bytes32)(address)"]
def tryRecoverParts (hash : Bytes32) (v : U256) (r s : Bytes32) : Tx Address := trySigner hash.val v.val r.val s.val

/-! ### The hash of a message -/

/-- "\x19Ethereum Signed Message:\n" -/
abbrev PREFIX : Nat := 0x19457468657265756d205369676e6564204d6573736167653a0a

@[external "toEthSignedMessageHash(bytes32)(bytes32)"]
def ethHash (hash : Bytes32) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (bytesOf 26 PREFIX ++ bytesOf 2 0x3332 ++ bytesOf 32 hash.val))

/-- The decimal digit of `n` at the place `ten`, in ASCII. -/
def digit (n ten : Nat) : List Nat := bytesOf 1 (wadd 48 (wmod (wdiv n ten) 10))

/-- The hash of a message behind its prefix and its length. -/
def prefixed (length : List Nat) (message : CallBytes) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (bytesOf 26 PREFIX ++ length ++ (← message.bytes)))

/-- As in the original a length has six digits at most. -/
@[external "toEthSignedMessageHash(bytes)(bytes32)"]
def ethHashOf (message : CallBytes) : Tx Bytes32 := do
  let n := message.len
  if n < 10 then prefixed (digit n 1) message
  else if n < 100 then prefixed (digit n 10 ++ digit n 1) message
  else if n < 1000 then prefixed (digit n 100 ++ digit n 10 ++ digit n 1) message
  else if n < 10000 then prefixed (digit n 1000 ++ digit n 100 ++ digit n 10 ++ digit n 1) message
  else if n < 100000 then
    prefixed (digit n 10000 ++ digit n 1000 ++ digit n 100 ++ digit n 10 ++ digit n 1) message
  else
    Core.req (n < 1000000) []
    prefixed (digit n 100000 ++ digit n 10000 ++ digit n 1000 ++ digit n 100 ++ digit n 10 ++ digit n 1) message

/-! ### One hash for all forms of a signature -/

/-- The hash of `r`, `s` and `v` as 65 bytes. -/
def packed (v r s : Nat) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (bytesOf 32 r ++ bytesOf 32 s ++ bytesOf 1 v))

/-- The same for the `s` in the lower half of the order. -/
def low (v r s : Nat) : Tx Bytes32 := do
  if s < HALF_N_PLUS_1 then packed v r s else packed (wxor v 7) r (wsub N s)

/-- Of a signature with another length than 64 or 65 it is a hash that no
    signature has. -/
def canonicalOf (sig : CallBytes) : Tx Bytes32 := do
  if sig.len = 64 ∨ sig.len = 65 then
    let (v, r, s) ← parts sig
    low v r s
  else return Word256.ofNat (wxor (← hashBytes (← sig.bytes)) 0xd62f1ab2)

@[external "canonicalHash(bytes)(bytes32)"]
def canonicalHash (sig : CallBytes) : Tx Bytes32 := canonicalOf sig

@[external "canonicalHashCalldata(bytes)(bytes32)"]
def canonicalHashCalldata (sig : CallBytes) : Tx Bytes32 := canonicalOf sig

@[external "canonicalHash(bytes32,bytes32)(bytes32)"]
def canonicalHashShort (r vs : Bytes32) : Tx Bytes32 := packed (vOf vs.val) r.val (sOf vs.val)

@[external "canonicalHash(uint8,bytes32,bytes32)(bytes32)"]
def canonicalHashParts (v : U256) (r s : Bytes32) : Tx Bytes32 := low v.val r.val s.val

end Ecdsa

open Ecdsa

tx_dispatch dispatch [recoverBytes, recoverCalldata, recoverShort, recoverParts, tryRecoverBytes, tryRecoverCalldata,
  tryRecoverShort, tryRecoverParts, ethHash, ethHashOf, canonicalHash, canonicalHashCalldata, canonicalHashShort,
  canonicalHashParts]
