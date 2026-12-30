-- SPDX-License-Identifier: MIT
/- EfficientHashLib.sol of Solady: KECCAK256 and SHA2-256 of words and of a
   part of some bytes. The original reads bytes from memory or from the
   calldata. Here both read the calldata. `malloc`, `set` and `free` are not
   here, since they are about the memory of a caller in Solidity. The overloads
   that take `uint256` are the same functions as those of `bytes32`. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx

namespace Hash

/-- The hash of these words, one after another. -/
def ofWords (words : List Nat) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (wordsBytes words))

def hash1 (a : Bytes32) : Tx Bytes32 :=
  ofWords [a.val]

def hash2 (a b : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val]

def hash3 (a b c : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val]

def hash4 (a b c d : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val]

def hash5 (a b c d e : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val]

def hash6 (a b c d e f : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val]

def hash7 (a b c d e f g : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val]

def hash8 (a b c d e f g h : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val]

def hash9 (a b c d e f g h i : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val]

def hash10 (a b c d e f g h i j : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val]

def hash11 (a b c d e f g h i j k : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val]

def hash12 (a b c d e f g h i j k l : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val, l.val]

def hash13 (a b c d e f g h i j k l m : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val, l.val, m.val]

def hash14 (a b c d e f g h i j k l m n : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val, l.val, m.val, n.val]

/-- The words of an array as bytes. -/
def raw (words : CallArray Bytes32) : CallBytes := ⟨words.off, wshl 5 words.len⟩

/-- The hash of the elements, without their number. -/
def hashArray (words : CallArray Bytes32) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (← (raw words).bytes))

/-! ### Bytes that are one word -/

def same (a : Bytes32) (b : CallBytes) : Tx Bool := do
  let word ← View.argument b.off
  if b.len = 32 ∧ word.val = a.val then return true else return false

def eqWord (a : Bytes32) (b : CallBytes) : Tx Bool := same a b

def eqBytes (a : CallBytes) (b : Bytes32) : Tx Bool := same b a

/-! ### A part of some bytes -/

def whole (b : CallBytes) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (← b.bytes))

/-- The hash of the bytes from `first` up to `last`, which is not past their
    end, and of none if `last` is no higher. -/
def between (b : CallBytes) (first last : U256) : Tx Bytes32 := do
  if last ≤ first then return Word256.ofNat (← hashBytes [])
  whole ⟨wadd b.off first.val, wsub last.val first.val⟩

/-- The same with any `last`, which is cut to the length. -/
def part (b : CallBytes) (first last : U256) : Tx Bytes32 := do
  let mut last := last
  if b.len < last.val then last := Word256.ofNat b.len
  between b first last

/-- The hash of the bytes from `first` on. -/
def rest (b : CallBytes) (first : U256) : Tx Bytes32 := between b first (Word256.ofNat b.len)

def hashPart (b : CallBytes) (first last : U256) : Tx Bytes32 := part b first last

def hashFrom (b : CallBytes) (first : U256) : Tx Bytes32 := rest b first

def hashAll (b : CallBytes) : Tx Bytes32 := whole b

def hashCalldataPart (b : CallBytes) (first last : U256) : Tx Bytes32 := part b first last

def hashCalldataFrom (b : CallBytes) (first : U256) : Tx Bytes32 := rest b first

def hashCalldata (b : CallBytes) : Tx Bytes32 := whole b

/-! ### SHA2-256 at precompile address 2 -/

def sha2Word (b : Bytes32) : Tx Bytes32 := do
  return Word256.ofNat (← Tx.precompile .sha256 [b.val])

def sha2All (b : CallBytes) : Tx Bytes32 := do
  return Word256.ofNat (← Tx.precompileSlice .sha256 b.off b.len)

def sha2Between (b : CallBytes) (first last : Nat) : Tx Bytes32 :=
  sha2All ⟨wadd b.off first, if first < last then wsub last first else 0⟩

def sha2Part (b : CallBytes) (first last : U256) : Tx Bytes32 :=
  sha2Between b first.val (min b.len last.val)

def sha2From (b : CallBytes) (first : U256) : Tx Bytes32 :=
  sha2Between b first.val b.len

end Hash

open Hash

contract dispatch [hash1 "hash(bytes32)(bytes32)", hash2 "hash(bytes32,bytes32)(bytes32)", hash3 "hash(bytes32,bytes32,bytes32)(bytes32)", hash4 "hash(bytes32,bytes32,bytes32,bytes32)(bytes32)", hash5 "hash(bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash6 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash7 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash8 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash9 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash10 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash11 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash12 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hash13 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)",
  hash14 "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)", hashArray "hash(bytes32[])(bytes32)", eqWord "eq(bytes32,bytes)(bool)", eqBytes "eq(bytes,bytes32)(bool)", hashPart "hash(bytes,uint256,uint256)(bytes32)", hashFrom "hash(bytes,uint256)(bytes32)", hashAll "hash(bytes)(bytes32)", hashCalldataPart "hashCalldata(bytes,uint256,uint256)(bytes32)", hashCalldataFrom "hashCalldata(bytes,uint256)(bytes32)", hashCalldata "hashCalldata(bytes)(bytes32)",
  sha2Word "sha2(bytes32)(bytes32)",
  sha2Part "sha2(bytes,uint256,uint256)(bytes32)",
  sha2From "sha2(bytes,uint256)(bytes32)",
  sha2All "sha2(bytes)(bytes32)"]
