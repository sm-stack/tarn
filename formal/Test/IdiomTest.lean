import Adder.Prelude

namespace IdiomTest
open Adder Adder.Prelude
set_option adder.scalarFrames true
set_option adder.kernelSeconds 2
set_option adder.closedFrames true

@[internal] def fill (a : Array Nat) (x : Nat) : May (Array Nat) := kernel_do
  let mut a := a
  for i in [0:64] do
    a[i] := x + i
  return a

def literal (x : Nat) : May (List Nat) := kernel_do
  let a ← fill (zeros 64) x
  return [a[63]!]

plain_kernel literal
example : literal.fns.length = 1 := by decide +kernel
example : literal.kernel.bodies.length = 2 := by decide +kernel

def direct (x : Nat) : May (List Nat) := kernel_do
  let mut s := x
  for i in [0:64] do
    s := s + i
  return [s]

plain_kernel direct

@[internal] def total (x : Nat) : Nat := Id.run kernel_do
  let mut s := x
  for i in [0:64] do
    s := s + i
  return s

def scalar (x : Nat) : May (List Nat) := kernel_do
  return [total x]

set_option adder.closedFrames false in
plain_kernel scalar
example : scalar.fns.length = 1 := by decide +kernel

-- The first write changes the operand of the condition. The other
-- branch must still be skipped, even if the condition would now fail.
def writeBoth (x : Nat) : May (List Nat) := kernel_do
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

@[internal] def scratch (x : Nat) : May Nat := kernel_do
  let mut a := zeros 4
  a[0] := x + 1
  return a[0]!

def work (x : Nat) : May (List Nat) := kernel_do
  let mut y := x
  if x == 0 then
    y ← scratch x
  else
    y ← scratch (x + 2)
  return [y]

plain_kernel work
example : work.kernel.bodies.length = 3 := by decide +kernel

-- A value-producing conditional must still bind its result.
def choose (x : Nat) : May Nat := kernel_do
  let y ← if x == 0 then scratch x else scratch (x + 2)
  return y

#guard BEq.beq (choose 2).toOption (some 5)
end

def leftRoute (cd : Call) : May (List Nat) := kernel_do
  let mut a := zeros 4
  for i in [0:4] do
    require! i != arg0 cd
    a[i] := i + arg0 cd
  return [a[3]!]

def rightRoute (cd : Call) : May (List Nat) := kernel_do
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

def tailBoth (x : Nat) : May (List Nat) := kernel_do
  let mut a := zeros 3
  let mut y := x
  for i in [0:3] do
    if x == i then
      a[i] := y
      y := y + 2
    else
      a[i] := i
      y := y + 1
  return [a[1]!, y]
plain_kernel tailBoth
#guard BEq.beq (tailBoth 1).toOption (some [2, 5])
#guard BEq.beq (tailBoth 4).toOption (some [1, 7])

def writeOne (x : Nat) : May (List Nat) := kernel_do
  let mut a := zeros 2
  if x == 0 then a[1] := 9
  return [a[1]!]

plain_kernel writeOne
example : writeOne.kernel.bodies.length = 1 := by decide +kernel

def tailOne (x : Nat) : May (List Nat) := kernel_do
  let mut a := zeros 3
  let mut y := x
  for i in [0:3] do
    if x == i then
      a[i] := y
      y := y + 2
  return [a[1]!, y]
plain_kernel tailOne
#guard BEq.beq (tailOne 1).toOption (some [1, 3])
#guard BEq.beq (tailOne 4).toOption (some [0, 4])

end IdiomTest

namespace GuardTest
open Adder Adder.Surface
set_option adder.scalarFrames true
set_option adder.closedFrames false
set_option adder.kernelSeconds 2

def branches (x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 2 0
  if x == 0 then a[0] := 3
  else a[1] := 4
  return [a[0]!, a[1]!]

example (x : Nat) : branches x =
    let a := Array.replicate 2 0
    if x == 0 then pure [(a.set! 0 3)[0]!, (a.set! 0 3)[1]!]
    else pure [(a.set! 1 4)[0]!, (a.set! 1 4)[1]!] := by
  unfold branches
  split <;> rfl
plain_kernel branches

def payload (x : Nat) : May (List Nat) := kernel_do
  requireErr! x != 0, stringPayload "zero"
  if x == 1 then revert! [7]
  return [x]

plain_kernel payload
example : payload 0 = .error (stringPayload "zero") := rfl
example : payload 1 = .error [7] := rfl

@[internal] def checkWord (x : Nat) : May Nat := kernel_do
  require! x != 0, panicPayload 0x11
  return wadd x 1

def checkScalar (x : Nat) : May (List Nat) := kernel_do
  let y ← checkWord x
  return [y]
plain_kernel checkScalar

def checkNested (x : Nat) : May (List Nat) := kernel_do
  let mut y := x
  for i in [0:2] do
    if x == i then
      y ← checkWord y
    else
      for j in [0:2] do
        require! x != j
        y := wadd y i
  return [y]
plain_kernel checkNested

@[internal] def updateAndRead (x : Nat) : View Nat := adder_do
  let mut a := Array.replicate 2 0
  if x == 0 then
    unchecked do a[0] := 3
  else
    unchecked do a[1] := 4
  for i in [0:2] do unchecked do a[i] := wadd a[i]! 1
  unchecked do return a[0]!
def viaView (x : Nat) : View (List Nat) := adder_do
  return [← updateAndRead x]
plain_kernel viaView

example : checkScalar.fns.length = 1 := by decide +kernel
example : checkScalar 0 = .error (panicPayload 0x11) := rfl
#guard (checkNested 0).toOption == none
#guard (checkNested 1).toOption == none
#guard (checkNested 2).toOption == some [4]

-- Both writes feed the very same continuation in the retained View.
example : (match viaView.rawFns with
  | [(_, .arr _ _ (.join _ (.arr ..) (.arr ..) [true] _ (.loop ..)))] => true
  | _ => false) = true := by decide +kernel

@[internal] def checkOnly (x : Nat) : May Unit := kernel_do
  require! x != 0

def viaCheck (x : Nat) : May (List Nat) := kernel_do
  if x == 0 then checkOnly x
  return [x]
plain_kernel viaCheck

def viaLoop (x n : Nat) : May (List Nat) := kernel_do
  if x == 1 then
    for j in [0:n] do
      require! x != j
  return [x]
plain_kernel viaLoop

def allocate (x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 1 0
  if x == 1 then
    a := Array.replicate 3 1
  else
    a := Array.replicate 2 2
  return [a[0]!, a.size]
plain_kernel allocate
example : viaCheck 0 = .error [] := rfl
example : viaCheck.fns.length = 1 := by decide +kernel
#guard (viaLoop 1 2).toOption == none
#guard (viaLoop 0 2).toOption == some [0]
#guard (allocate 1).toOption == some [1, 3]
#guard (allocate 0).toOption == some [2, 2]

end GuardTest
