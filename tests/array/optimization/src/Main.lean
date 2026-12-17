import Adder.Prelude

open Adder.Prelude

@[plain_fn] def pairStep (x y : Word) : Word × Word :=
  (x ^^^ y, (x >>> 1) ||| y)

def mix (cd : Call) : May (List Word) := kernel_do
  require! matchSelector cd 0xb4bb58fb 2
  let mut a := Array.replicate 9 0
  let mut b := Array.replicate 9 0
  a := a.set! 3 (arg0 cd)
  b := b.set! 3 (arg1 cd)
  for i in [0:4] do
    for j in [0:8] do
      let (x, y) := pairStep a[3]! b[3]!
      a := a.set! 8 (x + j)
      b := b.set! 8 (y + i)
      a := a.set! 3 (a[8]! + y)
      b := b.set! 3 (b[8]! ^^^ x)
  return [a[3]!, b[3]!]
