import Tarn.Tx.Remote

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
