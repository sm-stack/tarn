import Adder.Surface.Library
open Adder

@[internal] def mix (x : Nat) :=
  wxor (wmul x 17) (wshr 8 x)

def target (x y : Nat) := wexp (wadd (mix x) (mix y)) 2

def fastSquare (x y : Nat) :=
  let n := wadd (mix x) (mix y)
  wmul n n

@[impl target fastSquare]
theorem square_eq (x y : Nat) : target x y = fastSquare x y := by
  simp only [target, fastSquare, wexp, wmul, Nat.pow_two]
