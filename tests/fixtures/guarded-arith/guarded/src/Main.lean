import Tarn
open scoped Tarn.Surface.Unchecked
open Tarn.Surface

-- The loop reader takes a Nat for the mutable word.
def refineRoot (y seed : Nat) : May Nat := kernel_do
  let mut z := seed
  for _ in [0:256] do
    let x := Tarn.wshr 1 (Tarn.wadd (Tarn.wdiv y z) z)
    if x >= z then break
    z := x
  return z

def isqrt [CallCtx] (y : U256) : May U256 := kernel_do
  if y <= 3 then return if y == 0 then 0 else 1
  -- Start at the next power of two above the root.
  let seed := (1 : U256) <<< (((257 : U256) - y.clz) >>> 1)
  let z ← refineRoot y.val seed.val
  return ⟨Tarn.wadd z 0, Nat.mod_lt _ (by decide)⟩

def checkedMul (a b : U256) : May U256 := kernel_do
  if a == 0 then return 0
  let c := a * b
  require! c / a == b, Tarn.wordBytes 0x11
  return c

def computeSwapOut [CallCtx] (amountIn reserveIn reserveOut : U256) : May U256 := kernel_do
  require! amountIn > 0, Tarn.wordBytes 0x30
  require! reserveIn > 0, Tarn.wordBytes 0x31
  require! reserveOut > 0, Tarn.wordBytes 0x31
  let inWithFee ← checkedMul amountIn 997
  let num ← checkedMul inWithFee reserveOut
  let scaled ← checkedMul reserveIn 1000
  let den := scaled + inWithFee
  require! den >= scaled, Tarn.wordBytes 0x11
  require! den > 0, Tarn.wordBytes 0x13
  return num / den

contract [isqrt "isqrt(uint256)(uint256)", computeSwapOut "computeSwapOut(uint256,uint256,uint256)(uint256)"]
