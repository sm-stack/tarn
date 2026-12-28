import Tarn.Surface.Library
open Tarn

@[internal] def mix (x : Nat) :=
  wxor (wmul x 17) (wshr 8 x)

-- Two EXP cost more than the frames of `mix`, which the original is built without.
def target (x y : Nat) := wexp (wexp (wadd (mix x) (mix y)) 2) 2

def fastFourth (x y : Nat) :=
  let n := wadd (mix x) (mix y)
  let square := wmul n n
  wmul square square

@[impl target fastFourth]
theorem fourth_eq (x y : Nat) : target x y = fastFourth x y := by
  simp only [target, fastFourth, wexp, wmul, Nat.pow_two]
