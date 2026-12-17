import Adder.Prelude
open Adder.Surface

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

open scoped Adder.Surface.WordOps in
def combine (seed : Nat) : View (Nat × Nat × Nat) := adder_do
  unchecked do
    let xs ← tabulateWords 8 (fun i => seed + i)
    let ys ← tabulateWords xs.size (fun i => xs[i] * 2)
    let n := if Adder.wlt xs.size ys.size ≠ 0 then xs.size else ys.size
    let zs ← tabulateWords n (fun i => xs[i] + ys[i])
    let total ← foldWords (fun acc x => acc + x) 0 zs
    let small ← foldWords (fun acc x => acc &&& Adder.wlt x 100) 1 zs
    let found ← foldWords (fun acc x => acc ||| Adder.weq x 12) 0 zs
    return (total, small, found)
