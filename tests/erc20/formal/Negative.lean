import Spec
import Lean

open Tarn.Tx

/-- error: expected Bool, Address or a byte-aligned U8 through U256 -/
#guard_msgs in
storage! TooWide { field : U264 }

/-- error: packed neighbours require masked writes -/
#guard_msgs in
storage! Packed { x : Bool, y : U8 }

/-- error: expected Mapping Address value -/
#guard_msgs in
storage! WrongKey { bad : Mapping Bool U256 }

storage! Widths { small : U8, large : U256, addr : Address, pool : Mapping Address U32 }
example : Widths.small = 0 ∧ Widths.large = 1 ∧ Widths.addr = 2 := by decide +kernel

-- Indexed U256 is legal. A fourth indexed field would need LOG5.
event! Numbered (indexed who : U256) (amount : U256)

/-- error: expected ≤3 indexed and ≤7 data words -/
#guard_msgs in
event! Bad (indexed a : U256) (indexed b : Bool) (indexed c : Address) (indexed d : U256)

/-- error: expected Address, Bool or U256 -/
#guard_msgs in
event! Unsupported (indexed who : U8) (amount : U256)

storage! Reordered {
  initialized : Bool, totalSupply : U256, balances : Mapping Address U256,
  allowances : Mapping Address (Mapping Address U256)
}

example : Reordered.layout ≠ Ledger.layout := by decide +kernel

namespace Verified
set_option maxRecDepth 16000

open DAG

-- Run the infinite body at the finite cut, skipping the allowance debit.
theorem rejectUnlimitedPlan :
    check dispatch.read.nodes witness cuts code infiniteArm.1 finiteArm.2 none = false :=
  by decide +kernel

-- The nested branch must use both certified continuations.
theorem rejectMissingFinite :
    checkWith (some [infiniteArm]) dispatch.read.nodes witness cuts code
      transferFromArm.1 transferFromArm.2 none = false := by decide +kernel

theorem rejectMissingTransferFrom :
    checkWith (some (arms.take 6)) dispatch.read.nodes witness cuts code
      dispatch.read.body (cut 0 []) none = false := by decide +kernel
-- Locate the literal RETURN suffix inside the actual name arm. The
-- second mutation replaces it by PUSH2/JUMP to decimals' one-word exit.
private def suffix := nameArm.2.pc + (code.drop nameArm.2.pc).idxOf 0xf3 - 3
private def acceptsName (bs : List Nat) :=
  check dispatch.read.nodes witness cuts bs nameArm.1 nameArm.2 none

theorem rejectShortName :
    (code.drop suffix).take 4 = [0x60,96,0x5f,0xf3] ∧
    acceptsName (code.set (suffix+1) 32) = false := by decide +kernel

private def dst := decimalsArm.2.pc + (code.drop decimalsArm.2.pc).idxOf 0xf3 - 8
theorem rejectNameToDecimals :
    (code.drop dst).take 9 = [0x5b,0x60,18,0x5f,0x52,0x60,32,0x5f,0xf3] ∧
    acceptsName (code.take suffix ++ [0x61,dst/256,dst%256,0x56] ++ code.drop (suffix+4)) = false :=
  by decide +kernel
end Verified
