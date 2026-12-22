import Spec
import Lean

open Tarn.Tx

/-- error: expected Bool, Address or a byte-aligned U8 through U256 -/
#guard_msgs in
storage! TooWide { field : U264 }

-- Neighbours share a slot, and only their own bits are written.
storage! Packed { x : Bool, y : U8 }
example : Packed.x = 0 ∧ Packed.y = 0 ∧ Packed.y.of 0x0703 = 7 := by decide +kernel

/-- error: expected Mapping Address value or Mapping U256 value -/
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

/-! Constructor. Each mutant changes one operand of a rule in Copy.lean. -/
namespace Created
open DAG

private def rejects (bad : List Nat) (l : Layout := cuts) : Bool :=
  !check create.read.nodes witness l bad create.read.body (cut 0 []) none

-- PUSH1 32, PUSH2 offset, PUSH0, CODECOPY, PUSH0, MLOAD for each argument.
private def first := code.idxOf 0x39 - 6
private def second := first + 7 + (code.drop (first+7)).idxOf 0x39 - 6
-- PUSH2 length, PUSH2 offset, PUSH0, CODECOPY, PUSH2 total, PUSH0, RETURN.
private def last := code.length - 13

theorem shape :
    (code.drop first).take 9 = [0x60,32,0x61,(code.length+1155)/256,(code.length+1155)%256,0x5f,0x39,0x5f,0x51] ∧
    (code.drop second).take 9 = [0x60,32,0x61,(code.length+1187)/256,(code.length+1187)%256,0x5f,0x39,0x5f,0x51] ∧
    code.drop last = [0x61,1155/256,1155%256,0x61,0,code.length,0x5f,0x39,0x61,1155/256,1155%256,0x5f,0xf3] := by
  decide +kernel

theorem rejectArgument :
    -- The byte before, the next word, the first word twice.
    (rejects (code.set (first+4) ((code.length+1154)%256)) &&
     rejects (code.set (first+4) ((code.length+1187)%256)) &&
     rejects (code.set (second+4) ((code.length+1155)%256))) = true ∧
    -- 31 bytes, another place in memory, CALLDATACOPY, no copy.
    (rejects (code.set (first+1) 31) && rejects (code.set (first+5) 0x59) &&
     rejects (code.set (first+6) 0x37) && rejects (code.set (first+6) 0x5b)) = true := by decide +kernel

theorem rejectInstall :
    -- One byte early, one byte short, one byte short to the caller.
    (rejects (code.set (last+5) (code.length-1)) && rejects (code.set (last+2) (1155%256-1)) &&
     rejects (code.set (last+10) (1155%256-1))) = true ∧
    -- EXTCODECOPY and CALLDATACOPY for CODECOPY, REVERT for RETURN.
    (rejects (code.set (last+7) 0x3c) && rejects (code.set (last+7) 0x37) &&
     rejects (code.set (last+12) 0xfd)) = true ∧
    -- A layout made for a runtime one byte shorter.
    rejects code {cuts with image := 1154} = true := by decide +kernel

/-- A changed runtime byte is returned as it stands, so what is created is
    not the proved runtime. -/
theorem tamperedRuntime (i : Nat) (h : i < Verified.code.length) (b : Nat) (lt : b < 256)
    (ne : b ≠ Verified.code[i]) (cd : TxCall) (s t : Own) :
    returnedBytes (deploy (Verified.code.set i b) [] cd s) ≠ some (Verified.code,t) := by
  rw [returned_deploy fun x mem => by
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact Verified.codeBytes x old
    · exact lt]
  intro e
  injection e with e
  injection e with e _
  rw [Tarn.wordsBytes,List.append_nil] at e
  apply ne
  have at_ := congrArg (·[i]?) e
  simpa [List.getElem?_set,h] using at_
end Created
