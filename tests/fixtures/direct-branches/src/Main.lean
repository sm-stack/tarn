import Adder.Prelude
open Adder.Surface

set_option adder.closedFrames true

@[plain_fn] def divide (x y : U256) : View U256 := adder_do
  return ← x / y

@[external] def conditional (x y : U256) : View U256 := adder_do
  if x.val < 10 then
    divide x y
  else
    return x

@[external] def subtract (x y : U256) : View U256 := adder_do
  return ← x - y

@[plain_fn] def minus (x y : U256) : View U256 := adder_do
  return ← x - y

@[external] def chooseCall (x y : U256) : View U256 := adder_do
  let n ← x + y
  if x.val < 10 then
    divide n y
  else
    minus n x
