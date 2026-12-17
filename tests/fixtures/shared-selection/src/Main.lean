/- Select four limbs on the same nested tests in an array loop. -/
import Adder.Prelude
open Adder.Surface
open scoped Adder.Surface.WordOps

@[external "point(uint256,uint256)(uint256)"]
def point (flags x : Nat) : Nat := Id.run kernel_do
  let mut a := Array.replicate 4 0
  for i in [0:32] do
    let c := (flags >>> i) &&& 1
    let d := (x >>> i) &&& 1
    let p := Adder.choose c x i
    let q := Adder.choose d p x
    let r := Adder.choose c q i
    let s := Adder.choose d r p
    a := a.set! 0 p
    a := a.set! 1 q
    a := a.set! 2 r
    a := a.set! 3 s
  return a[0]! + a[1]! + a[2]! + a[3]!
