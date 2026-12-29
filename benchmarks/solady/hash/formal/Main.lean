-- SPDX-License-Identifier: MIT
/- EfficientHashLib.sol of Solady: KECCAK256 of words, of an array and of a
   part of some bytes. The original reads bytes from memory or from the
   calldata. Here both read the calldata. `malloc`, `set` and `free` are not
   here, since they are about the memory of a caller in Solidity, and neither is
   `sha2`. The overloads that take `uint256` are the same functions as those of
   `bytes32`. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Hash

/-- The hash of these words, one after another. -/
def ofWords (words : List Nat) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (wordsBytes words))

@[external "hash(bytes32)(bytes32)"]
def hash1 (a : Bytes32) : Tx Bytes32 :=
  ofWords [a.val]

@[external "hash(bytes32,bytes32)(bytes32)"]
def hash2 (a b : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val]

@[external "hash(bytes32,bytes32,bytes32)(bytes32)"]
def hash3 (a b c : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash4 (a b c d : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash5 (a b c d e : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash6 (a b c d e f : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash7 (a b c d e f g : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash8 (a b c d e f g h : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash9 (a b c d e f g h i : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash10 (a b c d e f g h i j : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash11 (a b c d e f g h i j k : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash12 (a b c d e f g h i j k l : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val, l.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash13 (a b c d e f g h i j k l m : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val, l.val, m.val]

@[external "hash(bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32,bytes32)(bytes32)"]
def hash14 (a b c d e f g h i j k l m n : Bytes32) : Tx Bytes32 :=
  ofWords [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val, i.val, j.val, k.val, l.val, m.val, n.val]

/-- The words of an array as bytes. -/
def raw (words : CallArray Bytes32) : CallBytes := ⟨words.off, wshl 5 words.len⟩

/-- The hash of the elements, without their number. -/
@[external "hash(bytes32[])(bytes32)"]
def hashArray (words : CallArray Bytes32) : Tx Bytes32 := do
  return Word256.ofNat (← hashBytes (← (raw words).bytes))

/-! ### Bytes that are one word -/

def same (a : Bytes32) (b : CallBytes) : Tx Bool := do
  let word ← View.argument b.off
  if b.len = 32 ∧ word.val = a.val then return true else return false

@[external "eq(bytes32,bytes)(bool)"]
def eqWord (a : Bytes32) (b : CallBytes) : Tx Bool := same a b

@[external "eq(bytes,bytes32)(bool)"]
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

@[external "hash(bytes,uint256,uint256)(bytes32)"]
def hashPart (b : CallBytes) (first last : U256) : Tx Bytes32 := part b first last

@[external "hash(bytes,uint256)(bytes32)"]
def hashFrom (b : CallBytes) (first : U256) : Tx Bytes32 := rest b first

@[external "hash(bytes)(bytes32)"]
def hashAll (b : CallBytes) : Tx Bytes32 := whole b

@[external "hashCalldata(bytes,uint256,uint256)(bytes32)"]
def hashCalldataPart (b : CallBytes) (first last : U256) : Tx Bytes32 := part b first last

@[external "hashCalldata(bytes,uint256)(bytes32)"]
def hashCalldataFrom (b : CallBytes) (first : U256) : Tx Bytes32 := rest b first

@[external "hashCalldata(bytes)(bytes32)"]
def hashCalldata (b : CallBytes) : Tx Bytes32 := whole b

end Hash

open Hash

tx_dispatch dispatch [hash1, hash2, hash3, hash4, hash5, hash6, hash7, hash8, hash9, hash10, hash11, hash12, hash13,
  hash14, hashArray, eqWord, eqBytes, hashPart, hashFrom, hashAll, hashCalldataPart, hashCalldataFrom, hashCalldata]
