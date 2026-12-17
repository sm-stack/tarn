import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder
open Adder.Prelude (BytesSlice)

@[external "next(uint256)(uint256)"]
def next (x : U256) : U256 := x + 1

@[external "pair(uint256,uint256)(uint256,uint256)"]
def pair (x y : U256) : May (U256 × U256) := kernel_do
  return (x + y, x * y)

@[external "ping()()"]
def ping : Unit := ()

@[external "equal(bytes32,bytes32)(bool)"]
def equal (a b : Bytes32) : Bool := a == b

@[external "words(uint256[])(uint256[])"]
def words (xs : CallArray U256) : CallArray U256 := xs

@[external "echo(bytes)(bytes)"]
def echo (data : BytesSlice) : May BytesSlice := kernel_do
  return data
