import Adder.Surface.Library
open Adder Adder.Prelude

def reduce97 (x : Word) := wmod x 97
def canonical (x : Word) := x

@[impl reduce97 canonical]
theorem canonical_eq (x : Word) (h : LT.lt x 97) : reduce97 x = canonical x :=
  Nat.mod_eq_of_lt h

def target (x : Word) : May Word := kernel_do
  require! x < 97
  return reduce97 x
