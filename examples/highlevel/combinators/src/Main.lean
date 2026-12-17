import Adder.Prelude
open Adder.Surface
set_option adder.coreOnly true

-- Build each word from its index and reduce the result in increasing order.
def tabulateWords (n : Nat) (f : Nat → Nat) : View (Array Nat) := adder_do
  let mut xs := Array.replicate n 0
  unchecked do
    for i in [0:n] do
      xs[i] := f i
    return xs

def foldWords (f : Nat → Nat → Nat) (a : Nat) (xs : Array Nat) : View Nat := adder_do
  let mut acc := a
  unchecked do
    for i in [0:xs.size] do
      acc := f acc xs[i]
    return acc

def combine (seed : Nat) : View (Nat × Nat × Nat) := adder_do
  unchecked do
    let xs ← tabulateWords 8 (Adder.wadd seed)
    let ys ← tabulateWords xs.size (fun i => Adder.wmul xs[i] 2)
    let n := if Adder.wlt xs.size ys.size ≠ 0 then xs.size else ys.size
    let zs ← tabulateWords n (fun i => Adder.wadd xs[i] ys[i])
    let total ← foldWords Adder.wadd 0 zs
    let small ← foldWords (fun acc x => Adder.wand acc (Adder.wlt x 100)) 1 zs
    let found ← foldWords (fun acc x => Adder.wor acc (Adder.weq x 12)) 0 zs
    return (total, small, found)
