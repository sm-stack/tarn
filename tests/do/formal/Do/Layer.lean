/-
The `if`s of one turn of a STARK verifier's loop over the inner layers of
a FRI proof (held out: its loop, its arrays and its channel are not read
yet, and are left out). What is kept is the shape the reader of `do` is
for: a value assigned on one side of an `if` and computed after two
requirements on the other, then a requirement and what follows, once.

The body has four `if`s. Read with what follows an `if` once for each side
it would be ten ways to its end; here it is one join, three requirements
and one end (`ends`, `joins` below).
-/
import Adder.Surface.Read

open Adder

namespace Do

/-- Four bytes to raise: an error's selector, written here for the test. -/
def InvalidFriConfig : List Nat := selectorBytes 0x5a3fa2b7

/-- The step of layer `i` of `nInner`, and the degree and the domain's
    size after it. The requirements on the four arguments stand for what
    the verifier's own decoding bounds. -/
def layerStep (i nInner foldStep bound degree size : Nat) : May (List Nat) := kernel_do
  if i ≥ 2 ^ 8 then throw []
  let mut step := 0
  if i + 1 < nInner then
    step := foldStep
  else
    if degree < bound then throw InvalidFriConfig
    step := degree - bound
    if step = 0 ∨ step > foldStep then throw InvalidFriConfig
  if degree < step then throw InvalidFriConfig
  return [step, degree - step, size - step]

plain_kernel layerStep

/-- How many ends a body has: where it returns. -/
def ends : Dp → Nat
  | .ret _ => 1
  | .let_ _ b | .req _ _ b | .need _ _ b | .loop _ _ _ _ _ _ b | .forl _ _ _ _ _ _ b | .call _ _ _ b
  | .nat _ _ _ _ b | .fore _ _ _ _ _ b => ends b
  | .join _ _ _ _ rest => ends rest

def joins : Dp → Nat
  | .ret _ => 0
  | .let_ _ b | .req _ _ b | .need _ _ b | .loop _ _ _ _ _ _ b | .call _ _ _ b | .nat _ _ _ _ b => joins b
  | .forl _ _ _ _ _ body b => joins body + joins b
  | .fore _ _ _ _ body b => joins body + joins b
  | .join _ a b _ rest => 1 + joins a + joins b + joins rest

def asks : Dp → Nat
  | .ret _ => 0
  | .req _ _ b | .need _ _ b => 1 + asks b
  | .let_ _ b | .loop _ _ _ _ _ _ b | .forl _ _ _ _ _ _ b | .call _ _ _ b | .nat _ _ _ _ b => asks b
  | .fore _ _ _ _ body b => asks body + asks b
  | .join _ a b _ rest => asks a + asks b + asks rest

/-- One end, one join, and the body's three requirements after the one
    that bounds `i`. -/
example : ends layerStep.body = 1 ∧ joins layerStep.body = 1 ∧ asks layerStep.body = 4 := by decide

end Do
