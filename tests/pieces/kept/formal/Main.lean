/- A loop that writes a list of any length and reads more words than the stack
   has room for. Until the list is hashed they can only lie below it. The names
   are of no contract. -/
import Tarn.Tx.Dispatch

open Tarn hiding dispatch
open Tarn.Tx

namespace Kept

/-- Each word of `xs` goes through eighteen words of the storage, which no turn
    can read again: a slot changes before the first. Returns the hash of what
    comes out, and the eighteen words folded into it. -/
@[external "mixed(uint256,uint256[])(bytes32,uint256)"]
def mixed (from_ : U256) (xs : CallArray U256) : Tx (List Nat) := do
  let w (i : Nat) := readSlot (wadd from_.val i)
  let (a, b, c, d, e, f) := (← w 0, ← w 1, ← w 2, ← w 3, ← w 4, ← w 5)
  let (g, h, i, j, k, l) := (← w 6, ← w 7, ← w 8, ← w 9, ← w 10, ← w 11)
  let (m, n, o, p, q, r) := (← w 12, ← w 13, ← w 14, ← w 15, ← w 16, ← w 17)
  sstore from_.val 0
  let through (x : Nat) : Nat :=
    let y := wadd (wmul (wadd (wmul (wadd (wmul x 3) a.val) 3) b.val) 3) c.val
    let y := wadd (wmul (wadd (wmul (wadd (wmul y 3) d.val) 3) e.val) 3) f.val
    let y := wadd (wmul (wadd (wmul (wadd (wmul y 3) g.val) 3) h.val) 3) i.val
    let y := wadd (wmul (wadd (wmul (wadd (wmul y 3) j.val) 3) k.val) 3) l.val
    let y := wadd (wmul (wadd (wmul (wadd (wmul y 3) m.val) 3) n.val) 3) o.val
    wadd (wmul (wadd (wmul (wadd (wmul y 3) p.val) 3) q.val) 3) r.val
  let mut out : List Nat := []
  for i in [0:xs.len] do
    out := out ++ [through (← xs.item i).val]
  let hash ← hashBytes (wordsBytes out)
  return [hash, through hash]

tx_dispatch dispatch [mixed]

end Kept
