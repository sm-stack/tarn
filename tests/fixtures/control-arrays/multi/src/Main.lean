import Adder.Prelude
open Adder Adder.Prelude

@[plain_fn] def combine (a b : Array Word) (scale : Word) : Word × Array Word × Array Word :=
  let x := a[1]! + b[0]! * scale
  let x := (x + 2) * (x + 3)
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
  let x := (x + 17) * (x + 18)
  let x := (x + 18) * (x + 19)
  let x := (x + 19) * (x + 20)
  let x := (x + 20) * (x + 21)
  let x := (x + 21) * (x + 22)
  (x, a.set! 0 (x + 1), b.set! 1 (x + 2))

def multi (cd : Call) : May (List Word) := kernel_do
  let mut a := zeros 2
  let mut b := zeros 3
  a[1] := cd 0
  b[0] := cd 32
  let (x, u, v) := combine a b (cd 64)
  return [x, u[0]!, u[1]!, v[0]!, v[1]!]
