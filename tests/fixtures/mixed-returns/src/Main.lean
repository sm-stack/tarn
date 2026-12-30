import Tarn
open scoped Tarn.Surface.Unchecked
open Tarn
open Tarn.Prelude (CallBytes)

def next (x : U256) : U256 := x + 1

def pair (x y : U256) : May (U256 × U256) := kernel_do
  return (x + y, x * y)

def ping : Unit := ()

def equal (a b : Bytes32) : Bool := a == b

def words (xs : CallArray U256) : CallArray U256 := xs

def echo (data : CallBytes) : May CallBytes := kernel_do
  return data

contract Mixed [next "next(uint256)(uint256)", pair "pair(uint256,uint256)(uint256,uint256)", ping "ping()()", equal "equal(bytes32,bytes32)(bool)", words "words(uint256[])(uint256[])", echo "echo(bytes)(bytes)"]
