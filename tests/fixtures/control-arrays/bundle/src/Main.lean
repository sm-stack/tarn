import Adder.Prelude
open Adder Adder.Prelude

@[plain_fn] def mix (x : Word) : Word :=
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
  x

def check (cd : Call) : May (List Word) := kernel_do
  let mut a := zeros 4
  a[0] := cd 0
  let mut y := a[0]!
  for i in [0:32] do
    y := y * 3 + i
  return [mix y, y]
