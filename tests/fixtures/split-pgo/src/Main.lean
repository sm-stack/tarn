import Adder.Prelude
open Adder Adder.Prelude

def checkedStep (x : Word) : May Word := kernel_do
  require! (0 < x)
  return x + 1

@[internal] def rounds (x : Word) : Word := Id.run kernel_do
  let mut y := x
  for _ in [0:4] do
    y := wadd (wmul y 2) 1
  return y

@[internal] def advance (x : Word) : Word := rounds x + 1

@[internal] def finish (x : Word) : Word :=
  let x := (x + 3) * (x + 4)
  let x := (x + 4) * (x + 5)
  let x := (x + 5) * (x + 6)
  let x := (x + 6) * (x + 7)
  let x := (x + 7) * (x + 8)
  let x := (x + 8) * (x + 9)
  let x := (x + 9) * (x + 10)
  let x := (x + 10) * (x + 11)
  let x := (x + 11) * (x + 12)
  let x := (x + 12) * (x + 13)
  let x := (x + 13) * (x + 14)
  let x := (x + 14) * (x + 15)
  let x := (x + 15) * (x + 16)
  let x := (x + 16) * (x + 17)
  let x := (x * 3) ^^^ 0x4000000000000000000000000000000000000000000000000000000000000001
  let x := (x * 3) ^^^ 0x4000000000000000000000000000000000000000000000000000000000000002
  let x := (x * 3) ^^^ 0x4000000000000000000000000000000000000000000000000000000000000003
  let x := (x * 3) ^^^ 0x4000000000000000000000000000000000000000000000000000000000000004
  let x := (x * 3) ^^^ 0x4000000000000000000000000000000000000000000000000000000000000005
  x

def splitLoop (cd : Call) : May (List Word) := kernel_do
  let mut a := zeros 2
  a[0] := cd 0
  let start ← checkedStep a[0]!
  let mut y := start - 1
  for _ in [0:16] do
    y := advance y
  return [finish y, y]
