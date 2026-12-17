import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder

open scoped Adder.Prelude in
error! InvalidProof()

@[external "increment(uint256)(uint256)"]
def increment (x : U256) : May U256 := kernel_do
  if x < 1 then revert! InvalidProof
  return x + 1

@[external "equal(bytes32,bytes32)(bool)"]
def equal (x y : Bytes32) : May Bool := kernel_do
  return x == y

@[external "recipient(address)(address)"]
def recipient (a : Address) : May Address := kernel_do
  return a

@[external "combine(uint256,uint256)(uint256)"]
def combine (a b : Fp 97) : May (Fp 97) := kernel_do
  return a * b + a - b
