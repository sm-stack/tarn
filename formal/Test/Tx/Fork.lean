/- Which way a JUMPI goes, from the code alone. A test of ISZERO(x) may be
   made on it or on `x`, and what is said of its two ways changes with that. -/
import Tarn.Tx.Control

namespace Test.Tx.Fork
open Tarn.Tx.DAG Tarn.Kernel

-- 1 is the ISZERO of 0, 3 that of 2.
private def nodes : Nodes := [.wvar 0,.op .iszero [0],.wvar 1,.op .iszero [2]]
private def w : Witness := ⟨nodes,[0,1,2,3],nodes,[0,1,2,3],[],[]⟩

/-- JUMPI, two bytes and a JUMPDEST at 3, with `top` tested. -/
private def ways (top i : Nat) (code := [0x57,0x00,0x00,0x5b]) : Option (CState × CState) :=
  fork nodes w code ⟨0,[.lit 3,.is top,.lit 7],[]⟩ i

private def on := cut 1 [.lit 7]
private def off := cut 3 [.lit 7]

-- First where the word is not zero, then where it is.
example : ways 1 1 = some (off,on) := by decide +kernel
example : ways 0 0 = some (off,on) := by decide +kernel
-- The code tests `x` for ISZERO(x), and the ways change places.
example : ways 0 1 = some (on,off) := by decide +kernel
-- Not the other way round, and not for another word.
example : ways 1 0 = none ∧ ways 2 1 = none ∧ ways 0 3 = none ∧ ways 3 1 = none := by decide +kernel
-- Another instruction, and a jump to no JUMPDEST.
example : ways 0 1 [0x50,0x00,0x00,0x5b] = none ∧ ways 0 1 [0x57,0x00,0x00,0x00] = none := by decide +kernel

end Test.Tx.Fork
