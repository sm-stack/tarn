import Spec
import Lean
import Tarn.Tx.Patch

open Tarn.Tx

/-- error: expected Bool, Address, Bytes32 or a byte-aligned U8 through U256 or I8 through I256 -/
#guard_msgs in
storage! TooWide { field : U264 }

-- Neighbours share a slot, and only their own bits are written.
storage! Packed { x : Bool, y : U8 }
example : Packed.x = 0 ∧ Packed.y = 0 ∧ Packed.y.of 0x0703 = 7 := by decide +kernel

/-- error: a key of Mapping is Address, U256, Bytes32 or I8 through I256, not Bool -/
#guard_msgs in
storage! WrongKey { bad : Mapping Bool U256 }

storage! Widths { small : U8, large : U256, addr : Address, pool : Mapping Address U32 }
example : Widths.small = 0 ∧ Widths.large = 1 ∧ Widths.addr = 2 := by decide +kernel

-- Indexed U256 is legal. A fourth indexed field would need LOG5.
event! Numbered (indexed who : U256) (amount : U256)

/-- error: expected ≤3 indexed and ≤7 data words -/
#guard_msgs in
event! Bad (indexed a : U256) (indexed b : Bool) (indexed c : Address) (indexed d : U256)

/-- error: expected Bool, Address, Bytes32 or a byte-aligned U8 through U256 or I8 through I256 -/
#guard_msgs in
event! Unsupported (indexed who : U12) (amount : U256)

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
    blockHolds tidied.nodes witness cuts code infos infiniteBlock finiteInfo = false :=
  by decide +kernel

/-- The exit with one of its ways in the place of both, or of the other. -/
private def rerouted (f : Nat → Nat → Nat × Nat) (b : Block) : Block := match b.exit with
  | .branch c x y => {b with exit := .branch c (f x y).1 (f x y).2}
  | _ => b

-- The nested branch must use both certified continuations.
theorem rejectMissingFinite :
    (blockHolds tidied.nodes witness cuts code infos transferFromBlock transferFromInfo &&
      !blockHolds tidied.nodes witness cuts code infos (rerouted (fun x _ => (x,x)) transferFromBlock) transferFromInfo &&
      !blockHolds tidied.nodes witness cuts code infos (rerouted (fun x y => (y,x)) transferFromBlock) transferFromInfo) =
      true := by decide +kernel

-- No block can be left out: the others are not the entry.
theorem rejectMissingBlock :
    (follows program tidied && (List.range program.length).all fun k => !follows (program.eraseIdx k) tidied) = true := by
  decide +kernel
-- Locate the literal RETURN suffix inside the actual name arm. The
-- second mutation replaces it by PUSH2/JUMP to decimals, which returns one
-- word.
private def suffix := nameInfo.entry.pc + (code.drop nameInfo.entry.pc).idxOf 0xf3 - 3
private def acceptsName (bs : List Nat) :=
  blockHolds tidied.nodes witness cuts bs infos nameBlock nameInfo

theorem rejectShortName :
    (code.drop suffix).take 4 = [0x60,96,0x5f,0xf3] ∧
    acceptsName (code.set (suffix+1) 32) = false := by decide +kernel

private def dst := decimalsInfo.entry.pc + (code.drop decimalsInfo.entry.pc).idxOf 0x5b
theorem rejectNameToDecimals :
    code[dst]? = some 0x5b ∧
    acceptsName (code.take suffix ++ [0x61,dst/256,dst%256,0x56] ++ code.drop (suffix+4)) = false :=
  by decide +kernel

/-! ### Where a check jumps when it fails

All methods share two stubs, `Panic(0x11)` and right after it the empty
revert. They stand among the first 256 bytes, so PUSH1 names them. -/

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old && refuses tidied.nodes witness cuts code infos b i old new

private def panic := (find [0x5b,0x63,0x4e,0x48,0x7b,0x71] code 0 0).getD 0
private def empty := panic + 23
private def jump (pc : Nat) := [0x60,pc,0x57]

theorem stubs : empty < 256 ∧ (code.drop panic).take 27 =
    [0x5b,0x63,0x4e,0x48,0x7b,0x71,0x60,0xe0,0x1b,0x5f,0x52,0x60,0x11,0x60,0xe0,0x1b,0x60,0x20,0x52,
    0x60,0x24,0x5f,0xfd,0x5b,0x5f,0x5f,0xfd] := by decide +kernel

/-- `transfer` as if it asked for the overflow and not for its absence. -/
private def flipped : Flow → Flow
  | .require i d p => match tidied.nodes[i]? with
    | some (.op .iszero [x]) => .require x d p
    | _ => .require i d (flipped p)
  | .read q j p => .read q j (flipped p)
  | .write t x y p => .write t x y (flipped p)
  | p => p

theorem rejectFlippedSource : (flipped transferBlock.body != transferBlock.body &&
    blockHolds tidied.nodes witness cuts code infos transferBlock transferInfo &&
    !blockHolds tidied.nodes witness cuts code infos {transferBlock with body := flipped transferBlock.body} transferInfo) = true := by
  decide +kernel
/-- EQ for OR: without value it reverts where the calldata is long enough,
    and goes on where it is not. -/
theorem rejectFlippedCode : refused totalSupplyBlock totalSupplyInfo ([0x34,0x17] ++ jump empty) ([0x34,0x14] ++ jump empty) = true := by
  decide +kernel

/-- The stub is changed, which the code of the arm does not hold. -/
private def refusedStub (b : Block) (i : Info) (old new : List Nat) : Bool :=
  blockHolds tidied.nodes witness cuts code infos b i &&
    (patch code panic old new).any fun bs => !blockHolds tidied.nodes witness cuts bs infos b i
/-- One stub with another code is wrong for every method that jumps there. -/
theorem rejectPanicCode : ([(transferBlock,transferInfo),(infiniteBlock,infiniteInfo),(finiteBlock,finiteInfo)].all fun (b,i) =>
    refusedStub b i [0x60,0x11,0x60,0xe0,0x1b] [0x60,0x12,0x60,0xe0,0x1b]) = true := by decide +kernel
theorem rejectPanicSelector : refusedStub transferBlock transferInfo [0x63,0x4e,0x48,0x7b,0x71] [0x63,0x4e,0x48,0x7b,0x72] = true := by
  decide +kernel

/-- Each check with the stub of the other. -/
theorem rejectEmptyForPanic : refused transferBlock transferInfo (0x10 :: jump panic) (0x10 :: jump empty) = true := by decide +kernel
theorem rejectPanicForEmpty : refused transferBlock transferInfo (0x17 :: jump empty) (0x17 :: jump panic) = true := by decide +kernel
/-- To a method, and into a stub. -/
theorem rejectMethodForPanic : refused transferBlock transferInfo (0x10 :: jump panic) (0x10 :: jump dst) = true := by decide +kernel
theorem rejectNoStub : refused transferBlock transferInfo (0x10 :: jump panic) (0x10 :: jump (panic+1)) = true := by decide +kernel
/-- The failure goes on to the next instruction. -/
theorem rejectDroppedCheck : refused transferBlock transferInfo (0x10 :: jump panic) [0x10,0x50,0x5b,0x5b] = true := by
  decide +kernel
end Verified

/-! Constructor. Each mutant changes one operand of a rule in Copy.lean. -/
namespace Created
open DAG

private def rejects (bad : List Nat) (l : Layout := cuts) : Bool :=
  !check tidied.nodes witness l bad tidied.body (cut 0 []) none

-- The runtime follows the constructor, and the arguments follow it.
private def size := Verified.code.length
-- PUSH1 32, PUSH2 offset, PUSH0, CODECOPY, PUSH0, MLOAD for each argument.
private def load (n : Nat) := (DAG.find [0x5f,0x39] code 0 n).getD 0 - 5
private def first := load 0
private def second := load (first+7)
-- PUSH2 length, PUSH2 offset, PUSH0, CODECOPY, PUSH2 total, PUSH0, RETURN
-- and the stub where the constructor reverts.
private def last := code.length - 17

theorem shape :
    (code.drop first).take 9 = [0x60,32,0x61,(code.length+size)/256,(code.length+size)%256,0x5f,0x39,0x5f,0x51] ∧
    (code.drop second).take 9 = [0x60,32,0x61,(code.length+size+32)/256,(code.length+size+32)%256,0x5f,0x39,0x5f,0x51] ∧
    code.drop last = [0x61,size/256,size%256,0x61,0,code.length,0x5f,0x39,0x61,size/256,size%256,0x5f,0xf3,0x5b,0x5f,0x5f,0xfd] := by
  decide +kernel

theorem rejectArgument :
    -- The byte before, the next word, the first word twice.
    (rejects (code.set (first+4) ((code.length+size-1)%256)) &&
     rejects (code.set (first+4) ((code.length+size+32)%256)) &&
     rejects (code.set (second+4) ((code.length+size)%256))) = true ∧
    -- 31 bytes, another place in memory, CALLDATACOPY, no copy.
    (rejects (code.set (first+1) 31) && rejects (code.set (first+5) 0x59) &&
     rejects (code.set (first+6) 0x37) && rejects (code.set (first+6) 0x5b)) = true := by decide +kernel

theorem rejectInstall :
    -- One byte early, one byte short, one byte short to the caller.
    (rejects (code.set (last+5) (code.length-1)) && rejects (code.set (last+2) (size%256-1)) &&
     rejects (code.set (last+10) (size%256-1))) = true ∧
    -- EXTCODECOPY and CALLDATACOPY for CODECOPY, REVERT for RETURN.
    (rejects (code.set (last+7) 0x3c) && rejects (code.set (last+7) 0x37) &&
     rejects (code.set (last+12) 0xfd)) = true ∧
    -- A layout made for a runtime one byte shorter.
    rejects code {cuts with image := size-1} = true := by decide +kernel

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
