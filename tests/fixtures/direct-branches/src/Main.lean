import Tarn.Prelude
open Tarn.Surface

@[internal] def divide (x y : U256) : Pure U256 := tarn_do
  return ← x / y

@[external] def conditional (x y : U256) : Pure U256 := tarn_do
  if x.val < 10 then
    divide x y
  else
    return x

@[external] def subtract (x y : U256) : Pure U256 := tarn_do
  return ← x - y

@[internal] def minus (x y : U256) : Pure U256 := tarn_do
  return ← x - y

@[external] def chooseCall (x y : U256) : Pure U256 := tarn_do
  let n ← x + y
  if x.val < 10 then
    divide n y
  else
    minus n x
