import Extension
set_option adder.coreOnly true
open Adder.Surface Adder.Surface.View Ziren
open scoped Adder.Surface.WordOps
open Adder (weq wlt wiszero)
open E4

namespace FS

-- No observations are pending at a sample boundary here. A new 64-byte
-- observation first discards unused words, then starts a fresh squeeze.
def squeeze (digest left : Nat) : View (Nat × Nat × Nat × Nat) := adder_do
  let cd ← context
  let candidates := reverseField ((digest <<< (32*(8-left))) >>> 128) &&& 0x7fffffff7fffffff7fffffff7fffffff
  let fast := (wiszero (wlt left 4)) &&& wiszero (flags candidates)
  let mut d := digest
  let mut n := left - 4*fast
  let mut acc := candidates * fast
  let mut bits := 128*fast
  -- Fail closed on an exhausted rejection budget.
  for _ in [0:((64*(1-fast)) &&& 127)] do
    if bits == 128 then break
    if n == 0 then
      d := Adder.keccak cd [d]
      n := 8
    let x := reverseField ((d <<< (32*(8-n))) >>> 128) &&& 0x7fffffff
    n := n - 1
    let take := wlt x prime
    acc := acc + ((x*take) <<< bits)
    bits := bits + 32*take
  return (d,n,acc,weq bits 128)

end FS
