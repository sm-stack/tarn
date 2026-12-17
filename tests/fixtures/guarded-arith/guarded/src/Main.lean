import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder.Surface

-- The loop reader takes a Nat for the mutable word.
def refineRoot (y seed : Nat) : May Nat := kernel_do
  let mut z := seed
  for _ in [0:256] do
    let x := Adder.wshr 1 (Adder.wadd (Adder.wdiv y z) z)
    if x >= z then break
    z := x
  return z

@[external "isqrt(uint256)(uint256)"]
def isqrt [CallCtx] (y : U256) : May U256 := kernel_do
  if y <= 3 then return if y == 0 then 0 else 1
  -- Start at the next power of two above the root.
  let seed := (1 : U256) <<< (((257 : U256) - y.clz) >>> 1)
  let z ← refineRoot y.val seed.val
  return ⟨Adder.wadd z 0, Nat.mod_lt _ (by decide)⟩

def checkedMul (a b : U256) : May U256 := kernel_do
  if a == 0 then return 0
  let c := a * b
  require! c / a == b, Adder.wordBytes 0x11
  return c

@[external "computeSwapOut(uint256,uint256,uint256)(uint256)"]
def computeSwapOut [CallCtx] (amountIn reserveIn reserveOut : U256) : May U256 := kernel_do
  require! amountIn > 0, Adder.wordBytes 0x30
  require! reserveIn > 0, Adder.wordBytes 0x31
  require! reserveOut > 0, Adder.wordBytes 0x31
  let inWithFee ← checkedMul amountIn 997
  let num ← checkedMul inWithFee reserveOut
  let scaled ← checkedMul reserveIn 1000
  let den := scaled + inWithFee
  require! den >= scaled, Adder.wordBytes 0x11
  require! den > 0, Adder.wordBytes 0x13
  return num / den
