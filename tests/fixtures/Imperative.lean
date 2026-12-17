import Adder.Prelude
open Adder.Prelude

def imperative (seed : Word) : May (List Word) := kernel_do
  let mut xs := zeros 8
  for i in [0:8] do
    xs[i] := seed + i
  let mut ys := zeros xs.size
  for i in [0:xs.size] do
    ys[i] := xs[i] * 2
  let n := if xs.size < ys.size then xs.size else ys.size
  let mut zs := zeros n
  for i in [0:n] do
    zs[i] := xs[i] + ys[i]
  let mut total := 0
  for i in [0:zs.size] do
    total := total + zs[i]
  let mut small := 1
  for i in [0:zs.size] do
    small := small &&& (zs[i] < 100)
  let mut found := 0
  for i in [0:zs.size] do
    found := found ||| (zs[i] == 12)
  return [total, small, found]
