import Tarn
open scoped Tarn.Surface.Unchecked
open Tarn

open scoped Tarn.Prelude in
error! InvalidProof

def increment (x : U256) : May U256 := kernel_do
  if x < 1 then revert! InvalidProof
  return x + 1

def equal (x y : Bytes32) : May Bool := kernel_do
  return x == y

def recipient (a : Address) : May Address := kernel_do
  return a

def combine (a b : Fp 97) : May (Fp 97) := kernel_do
  return a * b + a - b

contract [increment "increment(uint256)(uint256)", equal "equal(bytes32,bytes32)(bool)", recipient "recipient(address)(address)", combine "combine(uint256,uint256)(uint256)"]
