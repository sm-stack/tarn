import Adder.Prelude

namespace IdiomTest
open Adder Adder.Prelude
set_option adder.scalarFrames true
set_option adder.kernelSeconds 2
set_option adder.closedFrames true

@[plain_fn] def fill (a : Array Nat) (x : Nat) : May (Array Nat) := do
  let mut a := a
  for i in [0:64] do
    a[i] := x + i
  return a

def literal (x : Nat) : May (List Nat) := do
  let a ← fill (zeros 64) x
  return [a[63]!]

plain_kernel literal
example : literal.fns.length = 1 := by decide +kernel
example : literal.kernel.bodies.length = 2 := by decide +kernel

def direct (x : Nat) : May (List Nat) := do
  let mut s := x
  for i in [0:64] do
    s := s + i
  return [s]

plain_kernel direct

@[plain_fn] def total (x : Nat) : Nat := Id.run do
  let mut s := x
  for i in [0:64] do
    s := s + i
  return s

def scalar (x : Nat) : May (List Nat) := do
  return [total x]

set_option adder.closedFrames false in
plain_kernel scalar
example : scalar.fns.length = 1 := by decide +kernel

-- The first write changes the operand of the condition. The other
-- branch must still be skipped, even if the condition would now fail.
def writeBoth (x : Nat) : May (List Nat) := do
  let mut a := zeros 2
  let mut y := x
  if y == 0 then
    a[0] := 11
    y := 7
  else
    a[1] := 22
    y := 8
  return [a[0]!, a[1]!, y]

plain_kernel writeBoth
example : writeBoth.kernel.bodies.length = 2 := by decide +kernel
#guard BEq.beq (writeBoth 0).toOption (some [11, 0, 7])
#guard BEq.beq (writeBoth 1).toOption (some [0, 22, 8])

section
open Adder.Surface

@[plain_fn] def scratch (x : Nat) : May Nat := do
  let mut a := zeros 4
  a[0] := x + 1
  return a[0]!

def work (x : Nat) : May (List Nat) := do
  let mut y := x
  if x == 0 then
    y ← scratch x
  else
    y ← scratch (x + 2)
  return [y]

plain_kernel work
example : work.kernel.bodies.length = 3 := by decide +kernel

-- A value-producing conditional must still bind its result.
def choose (x : Nat) : May Nat := do
  let y ← if x == 0 then scratch x else scratch (x + 2)
  return y

#guard BEq.beq (choose 2).toOption (some 5)
end

def leftRoute (cd : Call) : May (List Nat) := do
  let mut a := zeros 4
  for i in [0:4] do
    require! i != arg0 cd
    a[i] := i + arg0 cd
  return [a[3]!]

def rightRoute (cd : Call) : May (List Nat) := do
  let mut s := arg0 cd
  for i in [0:3] do
    if i == s then throw [42]
    s := s + 2
  return [s]

def mainRoute (cd : Call) : May (List Nat) :=
  dispatchMay! cd [
    ("left(uint256)(uint256)", leftRoute cd),
    ("right(uint256)(uint256)", rightRoute cd)]

plain_kernel mainRoute

def fourRoutes (cd : Call) : May (List Nat) :=
  dispatchMay! cd [
    ("left(uint256)(uint256)", leftRoute cd),
    ("third(uint256)(uint256)", rightRoute cd),
    ("fourth(uint256)(uint256)", leftRoute cd),
    ("right(uint256)(uint256)", rightRoute cd)]

plain_kernel fourRoutes

end IdiomTest
