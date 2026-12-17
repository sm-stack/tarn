import Adder.Swar
open Adder.Surface Adder.Surface.View

open scoped Adder.Surface.WordOps

@[adder_pure] def bitAt (x i : Nat) := (x >>> i) &&& 1

@[adder_pure] def xtime (x : Nat) := ((x <<< 1) &&& 15) ^^^ ((x >>> 3) * 3)

set_option adder.coreOnly true

def compute : View (List Nat) := adder_do
  let cd ← View.context
  let n := cd 256
  require! n == 256
  let mut z0 := 0
  let mut z1 := 0
  let mut z2 := 0
  let mut z3 := 0
  for j in [0:n] do
    let a := bitAt (cd 0) j ||| (bitAt (cd 32) j <<< 1) |||
      (bitAt (cd 64) j <<< 2) ||| (bitAt (cd 96) j <<< 3)
    let a1 := xtime a
    let a2 := xtime a1
    let v := a * bitAt (cd 128) j ^^^ a1 * bitAt (cd 160) j ^^^
      a2 * bitAt (cd 192) j ^^^ xtime a2 * bitAt (cd 224) j
    z0 := z0 ||| (bitAt v 0 <<< j)
    z1 := z1 ||| (bitAt v 1 <<< j)
    z2 := z2 ||| (bitAt v 2 <<< j)
    z3 := z3 ||| (bitAt v 3 <<< j)
  return [z0, z1, z2, z3]
