/- Bytes behind a list, where the source works their length out: a mask, a
   shift or a sum. `CallBytes.bytes` tests the length and copies as many bytes,
   and each of the two says it anew. The list is still open there. The names
   are of no contract. -/
import Tarn

open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

namespace Lengths

/-- Logs `n` words of the calldata from byte 100 on, and then `len` bytes of it
    from byte 68 on. -/
def joined (n : U256) (len : Nat) : Tx Unit := tarn_do
  let mut words : List Nat := []
  for i in [0:wand n.val 0xffffffff] do
    words := words ++ [(← argument (wadd 100 (wmul 32 i))).val]
  let bytes : CallBytes := ⟨68, len⟩
  logBytes [n.val] (wordsBytes words ++ (← bytes.bytes))

def masked (n size : U256) : Tx Unit := joined n (wand size.val 0xffffffff)

def field (n size : U256) : Tx Unit := joined n (wshr 224 size.val)

def sum (n size : U256) : Tx Unit := joined n (wadd (wand size.val 0xffff) (wmul 2 (wand n.val 0xff)))

/-- The length as it comes, which can be too large. -/
def whole (n size : U256) : Tx Unit := joined n size.val

/-- Each side of an `if` has its own test, with the list open around both. -/
def sides (n size x : U256) : Tx Unit := tarn_do
  let mut words : List Nat := []
  for i in [0:wand n.val 0xffffffff] do
    words := words ++ [(← argument (wadd 100 (wmul 32 i))).val]
  let bytes : CallBytes := ⟨68, wand size.val 0xffffffff⟩
  let mut out := wordsBytes words
  if x < 5 then
    out := out ++ (← bytes.bytes)
  else
    out := out ++ bytesOf 1 x.val ++ (← bytes.bytes)
  logBytes [x.val] out

/-- The test comes before the list. -/
def early (n size : U256) : Tx Unit := tarn_do
  let bytes : CallBytes := ⟨68, wand size.val 0xffffffff⟩
  let last ← bytes.bytes
  let mut words : List Nat := []
  for i in [0:wand n.val 0xffffffff] do
    words := words ++ [(← argument (wadd 100 (wmul 32 i))).val]
  logBytes [n.val] (wordsBytes words ++ last)

/-- Two lengths behind one list, one of them twice, and again in a hash. -/
def twice (n size other : U256) : Tx (List Nat) := tarn_do
  let mut words : List Nat := []
  for i in [0:wand n.val 0xffffffff] do
    words := words ++ [(← argument (wadd 100 (wmul 32 i))).val]
  let one : CallBytes := ⟨68, wand size.val 0xffffffff⟩
  let two : CallBytes := ⟨36, wand other.val 0xffff⟩
  let hash ← hashBytes (wordsBytes words ++ (← one.bytes) ++ (← two.bytes) ++ (← one.bytes))
  return [← hashBytes ((← one.bytes) ++ wordsBytes [hash])]

contract dispatch [masked "masked(uint256,uint256)()", field "field(uint256,uint256)()", sum "sum(uint256,uint256)()", whole "whole(uint256,uint256)()", sides "sides(uint256,uint256,uint256)()", early "early(uint256,uint256)()", twice "twice(uint256,uint256,uint256)(uint256)"]

end Lengths
