import Tarn.Prelude
open Tarn Tarn.Prelude

/- A guard before an array in a project that is a bundle. The cheapest bundle
   keeps the word of `a[0]` on the stack and has no proof: `GenArr` takes the
   JUMPDEST where the guard lands for the one that marks this read. The bytes
   are right, and the next bundle has a proof. -/

@[internal] def f1 (x : Word) : Word := (x + 1) * (x + 7) + 1
@[internal] def f2 (x : Word) : Word := (x + 2) * (x + 8) + 2
@[internal] def f3 (x : Word) : Word := (x + 3) * (x + 9) + 3
@[internal] def f4 (x : Word) : Word := (x + 4) * (x + 10) + 4
@[internal] def f5 (x : Word) : Word := (x + 5) * (x + 11) + 5
@[internal] def f6 (x : Word) : Word := (x + 6) * (x + 12) + 6

def guarded (cd : Call) : May (List Word) := kernel_do
  if cd 32 = 7 then Except.error []
  let mut a := zeros 2
  a[0] := cd 0
  let mut y := a[0]!
  for i in [0:4] do
    y := y * 3 + i
  return [f6 (f5 (f4 (f3 (f2 (f1 y)))))]
