/- Solidity call data and ABI argument encoding. -/
import Tarn.Tx.Calls

namespace Tarn.Tx

/-- The input of a typed call: the four bytes of the selector, then the
    argument words. -/
def callData (sel : Nat) (args : List Nat) : List Nat := bytesOf 4 sel ++ wordsBytes args

/-- The zeros that fill `n` bytes up to whole words. -/
protected def padding (n : Nat) : List Nat := List.replicate ((32 - n % 32) % 32) 0

/-- A selector and words, then `len` bytes of the calldata and zeros up to
    whole words. -/
protected def packed (sel : Nat) (words : List Nat) (off len : Nat) : Tx (List Nat) := fun cd s =>
  .pure (callData sel words ++ bytesAt cd.data off len ++ Tx.padding len) s

/-- An argument as the ABI lays it out: a word of the head, or bytes after the
    head, for which the head has the place. -/
inductive Arg where
  | word (x : Nat)
  | tail (bs : List Nat)

/-- The words of the head, where the next tail starts at `next`. -/
def Arg.head : List Arg → Nat → List Nat
  | [], _ => []
  | .word x :: as, next => x :: head as next
  | .tail bs :: as, next => next :: head as (next + bs.length)

def Arg.tails : List Arg → List Nat
  | [] => []
  | .word _ :: as => tails as
  | .tail bs :: as => bs ++ tails as

/-- Solidity's `abi.encode`. -/
def encoded (as : List Arg) : List Nat := wordsBytes (Arg.head as (32 * as.length)) ++ Arg.tails as

/-- The tail of a `bytes`, and of an array of words. -/
def Arg.ofBytes (bs : List Nat) : Arg := .tail (wordsBytes [bs.length] ++ bs ++ Tx.padding bs.length)
def Arg.ofWords (ws : List Nat) : Arg := .tail (wordsBytes (ws.length :: ws))

/-- A struct with a member that has a tail. It is laid out as arguments are,
    and its places count from its own start. A struct of words has no tail: its
    members are words of the head that it is in. -/
def Arg.ofStruct (members : List Arg) : Arg := .tail (encoded members)

/-- An array of `n` elements without tails, which are the bytes `bs`. -/
def Arg.ofItems (n : Nat) (bs : List Nat) : Arg := .tail (wordsBytes [n] ++ bs)

/-- An array of `n` elements that have tails each. Their places count from
    behind the length. -/
def Arg.ofArray (n : Nat) (items : List Arg) : Arg := .tail (wordsBytes [n] ++ encoded items)

end Tarn.Tx
