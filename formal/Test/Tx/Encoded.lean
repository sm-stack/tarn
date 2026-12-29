/- What `encoded` gives for values of the ABI: which arguments a value is, and
   that their bytes are those that `SolidityABI` writes. -/
import Tarn.Proof.AbiArgs

namespace Test.Tx.Encoded
open Tarn Tarn.Tx SolidityABI

/-- (address,(uint256,bytes)[],uint256[2]), with structs that have a tail. -/
private def types : List AbiType := [.address,.dynArray (.tuple [.uint 256,.bytes]),.fixedArray (.uint 256) 2]
private def values : List AbiValue :=
  [.num 7,.seq [.seq [.num 1,.bytes ⟨#[0xab,0xcd]⟩],.seq [.num 2,.bytes ⟨#[]⟩]],.seq [.num 8,.num 9]]

example : Arg.ofAll types values = [.word 7,
    .ofArray 2 [.ofStruct [.word 1,.ofBytes [0xab,0xcd]],.ofStruct [.word 2,.ofBytes []]],.word 8,.word 9] := rfl

-- The places of an array count from behind its length, and those of a struct
-- from its start.
example : encoded (Arg.ofAll types values) = wordsBytes [7,0x80,8,9, 2,0x40,0xc0, 1,0x40,2,0xabcd * 256^30, 2,0x40,0] := by
  decide +kernel

example : (encode? types values).map (·.map UInt8.toNat) = some (encoded (Arg.ofAll types values)) := by
  cases h : encode? types values with
  | none => exact absurd h (by decide +kernel)
  | some b => rw [encoded_eq h]; rfl

-- An array of words is that of its items.
example (ws : List Nat) : Arg.ofItems ws.length (wordsBytes ws) = .ofArray ws.length (ws.map .word) := Arg.ofItems_eq ws

-- A number that is none of its type has no encoding.
example : encode? [.uint 8] [.num 256] = none := by decide +kernel
end Test.Tx.Encoded
