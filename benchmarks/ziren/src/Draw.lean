/- Draw four extension challenges into two packed words. -/
import Transcript
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open FS

def draw (digest unread : Nat) : View (Nat × Nat × Nat × Nat × Nat) := adder_do
  unchecked do
    let mut h := digest
    let mut left := unread
    let mut a := 0
    let mut b := 0
    let mut ok := 1
    let shifts : Array Nat := #[0,0,128,128]
    for i in [0:4] do
      let (next,n,x,valid) ← squeeze h left
      h := next
      left := n
      ok := ok &&& valid
      let pair := a + (x <<< shifts[i])
      a := b
      b := pair
    return (h,left,a,b,ok)
