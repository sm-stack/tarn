import Tarn.Prelude
open Tarn Tarn.Prelude

/-- The array it returns is the one it is given. -/
@[internal] def same (c : Array Word) (n : Word) : May (Array Word × Word) := kernel_do
  return (c, wadd c[0]! n)

/-- `t` starts in the memory of `c`, which is read after a write to `t`. -/
@[external "aliased(uint256,uint256)(uint256,uint256)"]
def aliased (n v : Word) : May (Word × Word) := kernel_do
  let i := wand n 3
  let mut c := zeros 4
  c[0] := 7
  c[i] := wadd c[i]! 1
  let (t, s) ← same c n
  let mut t := t
  t[i] := v
  let (u, _) ← same t s
  return (u[0]!, c[i]!)
