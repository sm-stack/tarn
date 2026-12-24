/- `Field` and the standard modules: what their lemmas rest on, and what the
   definitions refuse. A project that uses them together is `tests/std`. -/
import Tarn.Tx.StdProof
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace Test.Std
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.Std

storage! Slots { low : U128, high : U128, owner : Address, open_ : Bool, all : U256, by_ : Mapping Address U256 }

/-! ### A field is data -/

example : (Slots.high.field.cell.slot,Slots.high.field.cell.offset,Slots.high.field.cell.size) = (0,16,16) := rfl
example : (Slots.open_.field.cell.slot,Slots.open_.field.cell.offset,Slots.open_.field.cell.size) = (1,20,1) := rfl
example : Slots.all.field.cell.shared = false := rfl
example : Slots.high.get = Slots.high.field.get := rfl
example : Slots.high.set = Slots.high.field.set := rfl

/-- A mask that is not the one of the place and the size has no proof. -/
example : ¬ ((0:Nat) + 16 ≤ 32 ∧ (true = true ∨ (0:Nat) = 0) ∧ 0 = 8*0 ∧ 2^120-1 = 2^(8*16)-1 ∧
    W-1-(2^128-1) = W-1-(2^120-1)*2^0) := by decide +kernel

variable {allowed : Allowed} {cd : TxCall} {s : Own}

/-- `add` on a narrow field: past 256 bits it is a panic, past the width of
    the field no data, and the neighbour stays. -/
theorem add_ends (n : U256) : Run.wp allowed ((Slots.low.field.add n >>= fun _ => (pure [] : Tx (List Nat))) cd s) fun
    | .returns _ t => (Slots.low.field.value t).val = (Slots.low.field.value s).val + n.val ∧
        (Slots.high.field.value t).val = (Slots.high.field.value s).val
    | .reverts e => e = Surface.panicPayload 0x11 ∧ W ≤ (Slots.low.field.value s).val + n.val ∨
        e = [] ∧ 2^128 ≤ (Slots.low.field.value s).val + n.val
    | .halts => cd.static = true
    | _ => False := by
  simp +contextual only [tx_wp, tx_frame]
  exact fun _ more => .inr more

/-! ### Axioms -/

/-- info: 'Tarn.Tx.Field.value_address' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Field.value_address
/-- info: 'Tarn.Tx.Std.Ownable.wp_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ownable.wp_only
/-- info: 'Tarn.Tx.Std.Ownable.refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ownable.refused
/-- info: 'Tarn.Tx.Std.Ownable.transferred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ownable.transferred
/-- info: 'Tarn.Tx.Std.Ownable.transfer_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ownable.transfer_kept
/-- info: 'Tarn.Tx.Std.ReentrancyGuard.wp_guarded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ReentrancyGuard.wp_guarded
/-- info: 'Tarn.Tx.Std.ReentrancyGuard.refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReentrancyGuard.refused
/-- info: 'Tarn.Tx.Std.ReentrancyGuard.released' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReentrancyGuard.released
/-- info: 'Tarn.Tx.Std.ReentrancyGuard.still_taken' depends on axioms: [propext] -/
#guard_msgs in #print axioms ReentrancyGuard.still_taken
/-- info: 'Tarn.Tx.Std.SafeERC20.untrue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SafeERC20.untrue
/-- info: 'Tarn.Tx.Std.SafeERC20.wp_confirmed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SafeERC20.wp_confirmed
/-- info: 'Tarn.Tx.Std.SafeERC20.transfer_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SafeERC20.transfer_input
/-- info: 'Tarn.Tx.Std.SafeERC20.transferFrom_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SafeERC20.transferFrom_input
/-- info: 'Tarn.Tx.Std.SafeERC20.approve_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SafeERC20.approve_input

end Test.Std
