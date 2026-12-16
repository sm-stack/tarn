import Adder.Prelude

namespace Adder.SignedArrayTest
open Adder.Surface

set_option maxRecDepth 4096

@[external] def first (xs : Array I128) : I128 := xs[0]?.getD 0
@[external] def firstWide [CallCtx] (xs : CallArray I256) : I256 :=
  if xs.len = 0 then 0 else xs.get 0

run_cmd do
  let entry ← Prelude.exportContract `Adder.SignedArrayTest.router
  unless ← Prelude.lowerInputs entry do throwError "expected a lowered signed array"

private def call (selector a b : Nat) : Bool × List Nat :=
  let bytes := selectorBytes selector ++ [32,2,a,b].flatMap wordBytes
  match router.entry ⟨fun i => bytes[i]?.getD 0, bytes.length, 0, { hash := fun _ => 0 }⟩ with
  | .ok ws => (true, ws)
  | .error e => (false, e)

example : call 0x4b18695b (W-7) 1 = (true, [W-7]) := by decide +kernel
-- The second element must be canonical even if the handler never reads it.
example : call 0x4b18695b 1 (2^127) = (false, []) := by decide +kernel
example : call 0xa5ebe002 (W-1) (2^127) = (true, [W-1]) := by decide +kernel

end Adder.SignedArrayTest
