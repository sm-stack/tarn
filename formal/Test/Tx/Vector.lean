/- Vectors of fixed length in `storage!`: what the names it defines mean
   without the macro, where the fields behind one lie, the text of the lock,
   what is refused, and that a write of an element is read there and nowhere
   else. -/
import Tarn.Tx.Rules
import Tarn.Tx.Frame
import Tarn.Tx.Dispatch

namespace VectorTest
open Tarn hiding dispatch
open Tarn.Tx Surface

struct! Seen { time : U32, tick : I56, seconds : U160, set_ : Bool, total : U256 }

storage! Ring {
  index : U16,
  seen : Vector Seen 65535,
  weights : Vector U256 8,
  guardians : Vector Address 5,
  narrow : Vector U160 1,
  last : U8,
  held : Mapping Address U256
}

/-! ### What the macro gives -/

-- The first slot, the length and the slots of an element, and the fields.
example : (Ring.seen.base,Ring.seen.len,Ring.seen.stride) = (1,65535,2) := rfl
example : (Ring.weights.base,Ring.weights.len,Ring.weights.stride) = (131071,8,1) := rfl
example : (Ring.guardians.base,Ring.guardians.len,Ring.guardians.stride) = (131079,5,1) := rfl
example : (Ring.narrow.base,Ring.last,Ring.last.field.cell.offset,Ring.held 1) = (131084,131085,0,mappingSlot [1] 131086) := rfl
example (q : Nat) : (Ring.guardians.field q).cell.slot = q ∧ (Ring.guardians.field q).cell.size = 20 ∧
    (Ring.guardians.field q).codec = Codec.address := ⟨rfl,rfl,rfl⟩
example (q : Nat) : (Ring.narrow.field q).cell.size = 20 ∧ (Ring.narrow.field q).codec = Codec.uint := ⟨rfl,rfl⟩

-- The storage of a pool of Uniswap V3: its observations start at slot 8.
namespace Pool
struct! Observation { blockTimestamp : U32, tickCumulative : I56, secondsPerLiquidityCumulativeX128 : U160, initialized : Bool }
storage! State {
  sqrtPriceX96 : U160, tick : I24, observationIndex : U16, observationCardinality : U16,
  observationCardinalityNext : U16, feeProtocol : U8, unlocked : Bool,
  feeGrowthGlobal0X128 : U256, feeGrowthGlobal1X128 : U256, protocolFees0 : U128, protocolFees1 : U128, liquidity : U128,
  ticks : Mapping I24 U256, tickBitmap : Mapping I16 U256, positions : Mapping Bytes32 U256,
  observations : Vector Observation 65535
}
example : (State.observations.base,State.observations.len,State.observations.stride) = (8,65535,1) := rfl
end Pool

-- An access without the macro and without `Field`.
example (i : U256) : Ring.weights.get i =
    if i.val < 8 then View.readSlot (wadd 131071 (wmul i.val 1)) else throw (panicPayload 0x32) := by
  rw [← StorageVector.outside_eq]
  show StorageVector.slot _ _ >>= _ = _
  unfold StorageVector.slot
  split <;> rfl

example (i x : U256) : Ring.weights.set i x = (StorageVector.slot Ring.weights i).toTx >>= fun q => sstore q x.val := rfl
example (i : U256) (x : Address) : Ring.guardians.set i x = (StorageVector.slot Ring.guardians i).toTx >>= fun q => sstore q x.val := rfl

-- A member of a struct: its own slot from the start of the element on, with
-- the shift and the masks it has in a mapping.
example (i : U256) : Ring.seen.at i = StorageVector.slot Ring.seen i >>= fun q => pure ⟨q⟩ := rfl
example (i : U256) : Ring.seen.total.get i = StorageVector.slot Ring.seen i >>= fun q => View.readSlot (wadd q 1) := rfl
example (i : U256) : Ring.seen.tick.get i = Ring.seen.at i >>= Seen.tick.getAt := by
  show StorageVector.slot _ _ >>= _ = (StorageVector.slot _ _ >>= _) >>= _
  unfold StorageVector.slot
  split <;> rfl
example (i : U256) (x : I56) : Ring.seen.tick.set i x = (Ring.seen.at i).toTx >>= fun m => Seen.tick.setAt m x := by
  show (StorageVector.slot _ _).toTx >>= _ = (StorageVector.slot _ _ >>= _).toTx >>= _
  unfold StorageVector.slot
  split <;> rfl
example (i : U256) (x : I56) : Ring.seen.tick.set i x = (StorageVector.slot Ring.seen i).toTx >>= fun q =>
    Tx.readSlot q >>= fun old => sstore q (withField 32 (W-1-(2^56-1)*2^32) old.val (wand x.val (2^56-1))) := rfl

/-! ### The lock -/

struct! Pair { a : U128, b : U128 }
storage! Small { on : Bool, pairs : Vector Pair 3, x : U64 }

#guard Small.layout == "{\"version\": 3,
 \"structs\":
 [{\"slots\": 1,
   \"name\": \"VectorTest.Pair\",
   \"members\":
   [{\"type\": \"uint128\", \"slot\": 0, \"name\": \"a\", \"bits\": 128, \"bit\": 0},
    {\"type\": \"uint128\", \"slot\": 0, \"name\": \"b\", \"bits\": 128, \"bit\": 128}]}],
 \"fields\":
 [{\"type\": \"bool\",
   \"slot\": 0,
   \"offset\": 0,
   \"name\": \"on\",
   \"mappingBase\": null,
   \"bytes\": 1},
  {\"type\": \"struct VectorTest.Pair[3]\",
   \"stride\": 1,
   \"slot\": 1,
   \"offset\": 0,
   \"name\": \"pairs\",
   \"mappingBase\": null,
   \"length\": 3,
   \"bytes\": 96},
  {\"type\": \"uint64\",
   \"slot\": 4,
   \"offset\": 0,
   \"name\": \"x\",
   \"mappingBase\": null,
   \"bytes\": 8}]}
"

-- A vector of words has no struct to list.
storage! Words { xs : Vector I256 2 }
#guard Words.layout.startsWith "{\"version\": 3,\n \"fields\":\n [{\"type\": \"int256[2]\""

/-! ### What is refused -/

/-- error: a Vector has an element -/
#guard_msgs in storage! None_ { xs : Vector U256 0 }

def SIZE := 3
/-- error: give the length of a Vector as a number -/
#guard_msgs in storage! Named { xs : Vector U256 SIZE }

/-- error: a Vector has at most 2^64 slots -/
#guard_msgs in storage! Huge { xs : Vector Seen 9223372036854775809 }

/-- error: Solidity puts several uint128 of an array in one slot, which Vector does not. A struct! with this field has a slot for each -/
#guard_msgs in storage! Halves { xs : Vector U128 4 }

/-- error: an element of a Vector is a word or a struct of struct!, not mapping(address=>uint256) -/
#guard_msgs in storage! Maps { xs : Vector (Mapping Address U256) 3 }

/-- error: an element of a Vector is a word or a struct of struct!, not uint256[2] -/
#guard_msgs in storage! Twice { xs : Vector (Vector U256 2) 3 }

/-- error: give a field of struct! the type Bool, Address, Bytes32, U8 through U256 or I8 through I256, not uint256[3] -/
#guard_msgs in struct! Inner { xs : Vector U256 3 }

/-- error: declare the struct VectorTest.Pair inside a Mapping or a Vector, as in Mapping Bytes32 VectorTest.Pair -/
#guard_msgs in storage! Bare { x : Pair }

/-! ### Claims about a source -/

variable {allowed : Allowed} (cd : TxCall) (s : Own)

/-- A write of one element is read back, every other element keeps its word,
    and an index past the end reverts with Panic(0x32). -/
example (i j x : U256) (ne : j.val ≠ i.val) :
    Run.wp allowed ((do Ring.weights.set i x; let r ← Ring.weights.get i; pure [r.val] : Tx (List Nat)) cd s)
      (fun
        | .returns out t => out = [x.val] ∧ i.val < 8 ∧ t.slot (131071 + j.val) = s.slot (131071 + j.val)
        | .reverts e => e = panicPayload 0x32 ∧ 8 ≤ i.val
        | .halts => cd.static = true
        | _ => False) := by
  simp +contextual only [tx_storage, tx_wp, tx_frame, Nat.mul_one, Nat.add_left_cancel_iff, ne]

/-- The same for a member of a struct. Its neighbours in the slot, the other
    slot of the element and every slot of another element stay. -/
example (i : U256) (j : Nat) (x : U256) (ne : j ≠ i.val) :
    let at_ (i k : Nat) := 1 + i*2 + k
    Run.wp allowed ((do Ring.seen.seconds.set i x; let r ← Ring.seen.seconds.get i; pure [r.val] : Tx (List Nat)) cd s)
      (fun
        | .returns out t => out = [x.val] ∧ Seen.time.of (t.slot (at_ i.val 0)) = Seen.time.of (s.slot (at_ i.val 0) % W) ∧
            t.slot (at_ i.val 1) = s.slot (at_ i.val 1) ∧ t.slot (at_ j 0) = s.slot (at_ j 0) ∧ t.slot (at_ j 1) = s.slot (at_ j 1)
        | .reverts e => (e = panicPayload 0x32 ∧ 65535 ≤ i.val) ∨ (e = [] ∧ 2^160 ≤ x.val)
        | .halts => cd.static = true
        | _ => False) := by
  have first : 1 + j*2 + 0 ≠ 1 + i.val*2 + 0 := Ring.seen.apart ne (by decide) (by decide)
  have second : 1 + j*2 + 1 ≠ 1 + i.val*2 + 0 := Ring.seen.apart ne (by decide) (by decide)
  have own : 1 + i.val*2 + 1 ≠ 1 + i.val*2 := by omega
  simp only [Nat.add_zero] at first second
  simp +contextual only [tx_storage, tx_wp, tx_frame, Nat.add_zero, first, second, own]
  omega

-- A number in the source needs no test: what is past the end reverts always.
example : Ring.weights.get 7 = View.readSlot 131078 := rfl
example : Ring.weights.get 8 = throw (panicPayload 0x32) := by rw [← StorageVector.outside_eq]; rfl

end VectorTest
