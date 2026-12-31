import Tarn

namespace Tarn.SignedArrayTest
open Tarn.Surface

private def call (a b : Nat) : Call :=
  let bytes := [a,b].flatMap wordBytes
  ⟨fun i => bytes[i]?.getD 0, bytes.length, 0, { hash := fun _ => 0 }⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- Canonicality checks cover the entire sequence, including unread elements.
example : Prelude.checkedSignedElements (call (W-7) 1) 0 2 128 = .ok 2 := by rfl
example : Prelude.checkedSignedElements (call 1 (2^127)) 0 2 128 = .error [] := by rfl
example : Prelude.checkedSignedElements (call (W-1) (2^127)) 0 2 256 = .ok 2 := by rfl

def first (xs : CallArray I128) : Pure I128 :=
  if xs.len = 0 then pure 0 else xs.get 0

-- Until the ordered reader supports this decoder, reject the signature
-- instead of treating a narrow signed array as raw words.
/-- error: unsupported Tx argument int128[] -/
#guard_msgs in
contract router [first]

end Tarn.SignedArrayTest
