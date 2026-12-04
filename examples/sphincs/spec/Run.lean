/-
Not EthLib's: runs the specification kept here on one signature.

  lake env lean --run Run.lean <public key hex> <message hex> <signature hex>

prints `true`, `false`, or why the bytes are no key, message or signature.
The hash is EthLib's own Keccak-256 (`hashId`), computed in Lean. This is
how the verifier's known answers are run against the definition it follows.
-/
import EthLib.Cryptography.Sphincs.Verify
import EthLib.Cryptography.Sphincs.Serialization

open EthLib.Cryptography.Sphincs

/-- The bytes a string of hex digits writes, or nothing. -/
def bytesOfHex (text : String) : Option ByteArray := do
  let digits := match text.toList with
    | '0' :: 'x' :: rest => rest
    | all => all
  let value (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
    else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
    else none
  let rec go : List Char → ByteArray → Option ByteArray
    | [], out => some out
    | hi :: lo :: rest, out => do go rest (out.push (UInt8.ofNat (16 * (← value hi) + (← value lo))))
    | _, _ => none
  go digits ByteArray.empty

def main (args : List String) : IO UInt32 := do
  let [key, message, signature] := args | do
    IO.eprintln "usage: <public key hex> <message hex> <signature hex>"
    return 1
  let (some key, some message, some signature) := (bytesOfHex key, bytesOfHex message, bytesOfHex signature) | do
    IO.eprintln "not hex"
    return 1
  let .ok key := decodePublicKey key | do
    IO.println "no public key"
    return 0
  let some message := EthLib.Cryptography.HashSig.unpackBytes? 32 message | do
    IO.println "no message"
    return 0
  let .ok signature := decodeSignature signature | do
    IO.println "no signature"
    return 0
  IO.println (verify key message signature)
  return 0
