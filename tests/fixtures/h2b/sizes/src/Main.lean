import Adder.Precompiles
open Adder.Surface

@[external] def next (x : U256) : May U256 := do
  let n := x.val
  if n < 1000 then
    let buf := Array.replicate (n + 1) (0 : Nat)
    return ⟨Adder.wadd (buf.set! n 42)[n]! 0, Nat.mod_lt _ (by decide)⟩
  return x

@[external] def limit (x : U256) : May U256 := do
  let n := x.val
  if n ≤ 64 then
    let buf := Array.replicate n (7 : Nat)
    return ⟨Adder.wadd buf[0]! 0, Nat.mod_lt _ (by decide)⟩
  return x
