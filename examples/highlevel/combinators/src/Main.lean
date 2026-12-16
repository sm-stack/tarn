import Adder.Prelude
open Adder.Surface

-- The Prelude array combinators produce word-valued flags.
open Adder.Prelude in
def combine (seed : Nat) : May (Nat × Nat × Nat) := do
  let xs := Array.tabulate 8 (fun i => seed + i)
  let ys := Array.map (fun x => x * 2) xs
  let zs := Array.zipWith (fun x y => x + y) xs ys
  let total := Array.foldl (fun acc x => acc + x) 0 zs
  let small := Array.all zs (fun x => x < 100)
  let found := Array.any zs (fun x => x == 12)
  return (total, small, found)
