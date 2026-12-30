import Tarn.Tx.RemoteData
import Tarn.Tx.Relay
import Tarn.Tx.Transport

open Tarn Tarn.Tx
open Tarn.EVM (frame From)
open Tarn.EVM.Satellite (independent)

-- A PUSH can contain account opcodes. The next instruction is checked,
-- even when a jump is the only way to reach it.
example : independent [0x62,0x47,0x54,0x5c,0x00] 0 = true := by decide
example : independent [0x60,0x54,0x5b,0x54] 0 = false := by decide
example : independent [0x60,3,0x56,0x5b,0x5c] 0 = false := by decide
example : independent [0x47] 0 = false := by decide

-- A complete closed step with the callee proved by an ordinary Runs.
theorem callsStop (cd : TxCall) (pin : cd.chain.codeAt 4096 = [0]) (own : Own)
    (mem : Nat → Nat) :
    From cd [0xfa,0] (frame ⟨0,[W-1,4096,0,0,0,0],mem⟩ own []) (.pure [] own) := by
  apply step_satellite (pc' := 1) (child := .pure [] EVM.blank) (a := (true,[]))
    rfl (by decide) (by decide) pin (by decide) (by decide) _ rfl
  · exact ⟨1,rfl⟩
  · exact ⟨1,rfl⟩

example (cd : TxCall) (pin : cd.chain.codeAt 4096 = [0,0x42]) (own : Own) (mem : Nat → Nat) :
    EVM.step cd [0x3c] (frame ⟨0,[4096,32,1,1],mem⟩ own []) =
      .next (frame ⟨1,[],EVM.write mem 32 1 (EVM.bytesFrom [0,0x42] 1)⟩ own []) :=
  step_rom rfl (by decide) pin (by decide)

/-- info: 'callsStop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms callsStop
/-- info: 'Tarn.Tx.step_satellite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.step_satellite
/-- info: 'Tarn.Tx.step_rom' depends on axioms: [propext] -/
#guard_msgs in #print axioms Tarn.Tx.step_rom

-- A wrapped offset must still read zero padding, even with nonzero
-- words in the saved stack and memory.
example : PackedCall.shifted 32 (W-32) = W-1 := by decide
example : PackedCall.shifted 32 (W-1) = W-1 := by decide
example : PackedCall.shifted 32 0 = 32 := by decide
/-- info: 'Tarn.Tx.PackedCall.at_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.at_word

-- Both branches copy the whole response. A successful RETURN in place
-- of the zero-status REVERT invalidates the packed call.
private def statusCode (failed : Nat) : List Nat :=
  [0x61,0,11,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,failed,
   0x5b,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xf3]

example : PackedCall.checked (statusCode 0xfd) 0 11 = true := by decide
example : PackedCall.checked (statusCode 0xf3) 0 11 = false := by decide
example : PackedCall.checked (statusCode 0xfd) 0 12 = false := by decide
/-- info: 'Tarn.Tx.PackedCall.tail_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.tail_ok
/-- info: 'Tarn.Tx.PackedCall.stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.stack
/-- info: 'Tarn.Tx.PackedCall.calldata' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.calldata
/-- info: 'Tarn.Tx.PackedCall.memory' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.memory

-- The copied window can extend past a table and past the code.
example : PackedCall.tableAt [99,4,5] [0,4,5,0] 1 1 2 = true := by decide
example : PackedCall.tableAt [99,4,5,6] [0,4,5] 1 1 2 = false := by decide
example : PackedCall.tableAt [99,4,5] [0,4,6] 1 1 2 = false := by decide
/-- info: 'Tarn.Tx.PackedCall.relocated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.relocated
