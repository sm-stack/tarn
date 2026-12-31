import Tarn
open Tarn hiding dispatch
open Tarn.Tx

def mix (x : Nat) := wxor (wmul x 17) (wshr 8 x)

def fourth (x : Nat) : Nat :=
  let square := wmul x x
  wmul square square

theorem fourth_eq (x : Nat) : wexp (wexp x 2) 2 = fourth x := by
  simp only [fourth, wexp, wmul, Nat.pow_two]

def target (x y : U256) : Surface.Pure U256 :=
  pure (Word256.ofNat (fourth (wadd (mix x.val) (mix y.val))))

contract dispatch [target]
