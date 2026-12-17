import Adder.Prelude
open Adder Adder.Prelude
@[plain_fn] def adjust (ok : Bool) (v : Option Word) : May (Option Word) := kernel_do
  let x := v.getD 0
  require! (x < 256)
  return some (if ok then x + 1 else 0)

def flags (cd : Call) : May (List Word) := kernel_do
  let x ← adjust true (some (cd 0))
  let y ← adjust true x
  return [y.getD 0]
