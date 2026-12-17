import Adder.Surface.Read

namespace Arr
open Adder

/-- Start with no payload. Each new row has one fewer element than
    the preceding row after the first turn. Read back the full row to
    expose stale words, including after overlap with the previous row. -/
def compact (cd : Call) (x : Nat) : May (List Nat) := kernel_do
  let n := wand x 15
  let mut a := Array.replicate 0 0
  for i in [0:n] do
    let b := Array.replicate (wsub n i) 0
    a := b.set! 0 (wadd a[0]! 1)
  return [a.size, keccakBytes cd (arrBytes a 0 a.size 32)]

plain_kernel compact

end Arr
