import Adder.Prelude
open Adder.Surface
open Adder.Core hiding call
set_option adder.coreOnly true

-- Build each word from its index and reduce the result in increasing order.
def tabulateWords (n : Nat) (f : Nat → Nat) : View (Array Nat) :=
  forLoop n (Array.replicate n 0) fun i xs => ret (.cont (xs.set! i (f i)))

def foldWords (f : Nat → Nat → Nat) (a : Nat) (xs : Array Nat) : View Nat :=
  forLoop xs.size a fun i acc => ret (.cont (f acc xs[i]!))

def combine (seed : Nat) : View (Nat × Nat × Nat) :=
  seq (tabulateWords 8 (Adder.wadd seed)) fun xs =>
  seq (tabulateWords xs.size (fun i => Adder.wmul xs[i]! 2)) fun ys =>
  let n := if Adder.wlt xs.size ys.size ≠ 0 then xs.size else ys.size
  seq (tabulateWords n (fun i => Adder.wadd xs[i]! ys[i]!)) fun zs =>
  seq (foldWords Adder.wadd 0 zs) fun total =>
  seq (foldWords (fun acc x => Adder.wand acc (Adder.wlt x 100)) 1 zs) fun small =>
  seq (foldWords (fun acc x => Adder.wor acc (Adder.weq x 12)) 0 zs) fun found =>
  ret (total, small, found)
