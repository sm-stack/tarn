-- SPDX-License-Identifier: MIT
/- LibBit.sol of Solady: the bits and bytes of a word. What looks for the
   highest or the lowest bit is that of src/utils/clz, where CLZ (EIP-7939,
   Osaka) finds it. The functions of `bytes` in memory are not here. -/
import Words
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Solady

abbrev MAX : U256 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- The index of the highest bit that is set, 256 for the word 0. -/
def highest (x : U256) : U256 := xor (xor 255 (clz x)) (mul 255 (iszero x))

/-- The bytes in the other order: halves are swapped at each size. -/
def turned (x : U256) : Tx U256 := do
  let m0 : U256 := 0x0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
  let m1 := xor m0 (shl 32 m0)
  let m2 := xor m1 (shl 16 m1)
  let m3 := xor m2 (shl 8 m2)
  let r := or (and m3 (shr 8 x)) (shl 8 (and m3 x))
  let r := or (and m2 (shr 16 r)) (shl 16 (and m2 r))
  let r := or (and m1 (shr 32 r)) (shl 32 (and m1 r))
  let r := or (and m0 (shr 64 r)) (shl 64 (and m0 r))
  return or (shr 128 r) (shl 128 r)

/-- `x` with its low `s` bits cleared. -/
def cleared (x s : U256) : U256 := shl s (shr s x)

@[external "fls(uint256)(uint256)"]
def fls (x : U256) : Tx U256 := return highest x

@[external "clz(uint256)(uint256)"]
def zeros (x : U256) : Tx U256 := return clz x

/-- The index of the lowest bit that is set, 256 for the word 0: `x & -x` has
    no other. -/
@[external "ffs(uint256)(uint256)"]
def ffs (x : U256) : Tx U256 := do
  let x := and x (add (not x) 1)
  return highest x

/-- How many bits are set: sums of 2, 4 and 8 bits, then of all bytes. -/
@[external "popCount(uint256)(uint256)"]
def popCount (x : U256) : Tx U256 := do
  let isMax := eq x MAX
  let x := sub x (and (shr 1 x) (div MAX 3))
  let x := add (and x (div MAX 5)) (and (shr 2 x) (div MAX 5))
  let x := and (add x (shr 4 x)) (div MAX 17)
  -- 256 does not fit into the highest byte.
  return or (shl 8 isMax) (shr 248 (mul x (div MAX 255)))

/-- How many of the 32 bytes are 0. -/
@[external "countZeroBytes(uint256)(uint256)"]
def countZeroBytes (x : U256) : Tx U256 := do
  let m : U256 := 0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f
  return byte 0 (mul (shr 7 (not m)) (shr 7 (not (or (or (add (and x m) m) x) m))))

/-- Whether exactly one bit is set. -/
@[external "isPo2(uint256)(bool)"]
def isPo2 (x : U256) : Tx (List Nat) := return [(iszero (add (and x (sub x 1)) (iszero x))).val]

@[external "reverseBits(uint256)(uint256)"]
def reverseBits (x : U256) : Tx U256 := do
  let m0 : U256 := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let m1 := xor m0 (shl 2 m0)
  let m2 := xor m1 (shl 1 m1)
  let r ← turned x
  let r := or (and m2 (shr 1 r)) (shl 1 (and m2 r))
  let r := or (and m1 (shr 2 r)) (shl 2 (and m1 r))
  return or (and m0 (shr 4 r)) (shl 4 (and m0 r))

@[external "reverseBytes(uint256)(uint256)"]
def reverseBytes (x : U256) : Tx U256 := turned x

/-- The bits that two words have in common from the top, and zeros below. -/
@[external "commonBitPrefix(uint256,uint256)(uint256)"]
def commonBitPrefix (x y : U256) : Tx U256 := do
  let s := sub 256 (clz (xor x y))
  return cleared x s

/-- The same for digits of four bits. -/
@[external "commonNibblePrefix(uint256,uint256)(uint256)"]
def commonNibblePrefix (x y : U256) : Tx U256 := do
  let s := shl 2 (sub 64 (shr 2 (clz (xor x y))))
  return cleared x s

/-- The same for bytes. -/
@[external "commonBytePrefix(uint256,uint256)(uint256)"]
def commonBytePrefix (x y : U256) : Tx U256 := do
  let s := shl 3 (sub 32 (shr 3 (clz (xor x y))))
  return cleared x s

end Solady

open Solady

tx_dispatch dispatch [fls, zeros, ffs, popCount, countZeroBytes, isPo2, reverseBits, reverseBytes, commonBitPrefix, commonNibblePrefix, commonBytePrefix]
