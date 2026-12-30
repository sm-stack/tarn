-- SPDX-License-Identifier: MIT
/- Solady Base64. Read groups from calldata and collect the answer in
   words. Like the original, decode does not check the alphabet. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Base64

/-- The two halves of the alphabet. BYTE gives zero outside its word. -/
def letter (safe : Bool) (i : Nat) : Nat :=
  let first := 0x4142434445464748494a4b4c4d4e4f505152535455565758595a616263646566
  let last := if safe then 0x6768696a6b6c6d6e6f707172737475767778797a303132333435363738392d5f
              else 0x6768696a6b6c6d6e6f707172737475767778797a303132333435363738392b2f
  wadd (wbyte i first) (wbyte (wsub i 32) last)

/-- Four characters from the high three bytes. Clear any bits past the
    input before looking up the last significant character. -/
def quartet (safe bare : Bool) (left x : Nat) : Nat :=
  let pad := if bare then 0 else 61
  let a := letter safe (wshr 250 x)
  let b := letter safe (wand (wshr 244 x) (if left = 1 then 48 else 63))
  let c := letter safe (wand (wshr 238 x) (if left = 2 then 60 else 63))
  let d := letter safe (wmod (wshr 232 x) 64)
  let third := wadd (wmul (wlt 1 left) c) (wmul (wlt left 2) pad)
  let fourth := wadd (wmul (wlt 2 left) d) (wmul (wlt left 3) pad)
  wadd (wadd (wshl 24 a) (wshl 16 b)) (wadd (wshl 8 third) fourth)

/-- Return the full words followed by the low `used` bytes of the last
    one, with zeros up to the next word. -/
def finish (size used : Nat) (out : List Nat) (last : U256) : Tx (List Nat) := do
  let body := wordsBytes [32, size] ++ wordsBytes out
  if used = 0 then returnBytes body
  else returnBytes (body ++ bytesOf 32 (wshl (wmul 8 (wsub 32 used)) last.val))

def encodeWith (data : CallBytes) (safe bare : Bool) : Tx (List Nat) := do
  let groups := wdiv (wadd data.len 2) 3
  Core.req (decide (groups < 2^64)) []
  let mut out : List Nat := []
  let mut last : U256 := 0
  for i in [0:groups] do
    let at_ := wmul 3 i
    let x ← argument (wadd data.off at_)
    let q := quartet safe bare (wsub data.len at_) x.val
    last := Word256.ofNat (wadd (wshl 32 last.val) q)
    if wmod i 8 = 7 then out := out ++ [last.val]
  let full := wmul 4 groups
  let size := if bare then wsub full (wsub (wmul 3 groups) data.len) else full
  finish size (wmod full 32) out last

@[external "encode(bytes)(string)"]
def encode (data : CallBytes) : Tx (List Nat) := encodeWith data false false

@[external "encode(bytes,bool)(string)"]
def encodeSafe (data : CallBytes) (safe : Bool) : Tx (List Nat) := encodeWith data safe false

@[external "encode(bytes,bool,bool)(string)"]
def encodeMode (data : CallBytes) (safe bare : Bool) : Tx (List Nat) := encodeWith data safe bare

/-- The inverse table at ASCII 32, 64 and 96. Both alphabets and the
    comma of RFC 3501 have entries. -/
def value (c : Nat) : Nat :=
  let low := 0x00000000000000000000003e3f3e003f3435363738393a3b3c3d000000000000
  let high := 0x00000102030405060708090a0b0c0d0e0f10111213141516171819000000003f
  let lower := 0x001a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132330000000000
  wadd (wbyte (wsub c 32) low) (wadd (wbyte (wsub c 64) high) (wbyte (wsub c 96) lower))

def triple (x : Nat) : Nat :=
  wadd (wadd (wshl 18 (value (wbyte 0 x))) (wshl 12 (value (wbyte 1 x))))
    (wadd (wshl 6 (value (wbyte 2 x))) (value (wbyte 3 x)))

/-- Count either of the last two equals signs only for whole quartets. -/
def decodedSize (n endWord : Nat) : Nat :=
  let full := wmul 3 (wdiv n 4)
  let rem := wmod n 4
  if rem = 0 then
    wsub full (wadd (if wbyte 30 endWord = 61 then 1 else 0) (if wbyte 31 endWord = 61 then 1 else 0))
  else wadd full (wsub rem 1)

def unpack (data : CallBytes) : Tx (List Nat) := do
  let endWord ← argument (wsub (wadd data.off data.len) 32)
  let size := decodedSize data.len endWord.val
  let groups := wdiv (wadd size 2) 3
  Core.req (decide (groups < 2^64)) []
  let mut out : List Nat := []
  let mut last : U256 := 0
  for i in [0:groups] do
    let x ← argument (wadd data.off (wmul 4 i))
    let start := wmul 3 i
    let left := wsub size start
    let n := if left < 3 then left else 3
    let part := wshr (wmul 8 (wsub 3 n)) (triple x.val)
    let room := wsub 32 (wmod start 32)
    if room ≤ n then
      let top := wshr (wmul 8 (wsub n room)) part
      out := out ++ [wadd (wshl (wmul 8 room) last.val) top]
      last := Word256.ofNat part
    else
      last := Word256.ofNat (wadd (wshl (wmul 8 n) last.val) part)
  finish size (wmod size 32) out last

/-- `string` has the layout of `bytes` but a selector of its own. Follow
    its offset and check that both the length and the string are there. -/
@[external "decode(string)(bytes)"]
def decode : Tx (List Nat) := do
  let size ← Core.callSize
  let off ← argument 4
  Core.req (decide (36 ≤ size ∧ off.val < 2^64 ∧ wadd 36 off.val ≤ size)) []
  let n ← argument (wadd 4 off.val)
  Core.req (decide (n.val < 2^64 ∧ wadd (wadd 36 off.val) n.val ≤ size)) []
  unpack ⟨wadd 36 off.val, n.val⟩

end Base64

open Base64
set_option Elab.async false in
tx_dispatch dispatch [encode, encodeSafe, encodeMode, raw Base64.decode]
