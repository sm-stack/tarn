import Adder.Prelude

namespace Adder.PreludeTest
open Adder.Prelude

def flags (x y : U256) : List Word :=
  [x + y * x - 1, x < y, x == y, x &&& y, x ||| y, x ^^^ y, x <<< 1, y >>> 2]

plain_kernel flags

example : flags 2 5 = [11, 1, 0, 0, 7, 7, 4, 1] := by decide +kernel
example : (0 - 1) = Nat.sub (2 ^ 256) 1 := by decide +kernel

def scan (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x11223344 2
  let n := arg0 cd
  if n ≥ 8 then throw []
  let mut a := Array.replicate n 0
  for i in [0:n] do
    let x := arg1 cd
    a := a.set! i (x * 2 + (x &&& 1))
  return [a[0]!]

plain_kernel scan

def digest (cd : Call) : May (List Word) := do
  return [keccakBytes cd (calldataSlice cd 4 (arg0 cd &&& 31))]

plain_kernel digest

/-- info: 'Adder.PreludeTest.scan.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms scan.outcome

end Adder.PreludeTest

-- Importing the Prelude alone must preserve Nat subtraction.
example : (0 : Nat) - 1 = 0 := rfl
