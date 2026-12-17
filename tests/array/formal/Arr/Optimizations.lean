import Adder.Surface.Read

namespace Arr
open Adder

-- Keep the array too large for scalar replacement. Its second store
-- reads through a loop parameter. Only the lookup is invariant.
def updates (x : Nat) : May (List Nat) := kernel_do
  let mut a := Array.replicate 9 0
  for i in [0:4] do
    let rates : Array Nat := #[13, 21, 34, 55]
    let rate := rates[wand x 3]!
    a := a.set! 8 (wadd a[0]! i)
    a := a.set! 0 (wadd a[8]! rate)
  return [a[0]!, wdiv x (wshl (wand x 7) 1)]

plain_kernel updates
end Arr
