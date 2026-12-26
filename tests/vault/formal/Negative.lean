/- Code that reads or writes the wrong bits of a shared word, or the wrong
   bytes after the runtime. Each case finds one instruction of the checked
   artifact, replaces it and is refused where the original passes. -/
import Spec
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

/-- error: expected Bool, Address, Bytes32 or a byte-aligned U8 through U256 or I8 through I256 -/
#guard_msgs in
storage! Ragged { flag : Bool, odd : U12 }

/-- error: expected Address, Bool or U256 -/
#guard_msgs in
immutables! Narrow { fee : U16 }

-- A mapping keeps its slot to itself, and a field that does not fit moves on.
storage! Mixed { a : U8, m : Mapping Address U16, b : U128, c : U136, d : U120 }
example : Mixed.a = 0 ∧ Mixed.b = 2 ∧ Mixed.c = 3 ∧ Mixed.d = 3 := by decide +kernel
example : Mixed.d.of (2^256-1) = 2^120-1 ∧ Mixed.d.of (2^136) = 1 := by decide +kernel

namespace Verified

private def accepts (b : Block) (i : Info) (bs : List Nat) :=
  blockHolds tidied.nodes witness cuts bs infos b i

/-- The patch applies, and the check of the arm it lies in refuses it. -/
private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  match patch code i.entry.pc old new with
  | some bs => !accepts b i bs
  | none => false

-- Replacing bytes by themselves leaves the arm accepted.
example : refused setFeeBlock setFeeInfo [0x60,0xa8,0x1b] [0x60,0xa8,0x1b] = false ∧
    (patch code setFeeInfo.entry.pc [0x60,0xa8,0x1b] [0x60,0xa8,0x1b]).isSome = true := by decide +kernel

private def keepFee := 0x7f :: Tarn.bytesOf 32 (2^256-1-(2^16-1)*2^168)

theorem rejectWriteShift : refused setFeeBlock setFeeInfo [0x60,0xa8,0x1b] [0x60,0xa0,0x1b] = true := by decide +kernel

-- One more byte is cleared, the low one of the nonce, or the flag's.
theorem rejectClobberNonce : refused setFeeBlock setFeeInfo keepFee
    (0x7f :: Tarn.bytesOf 32 (2^256-1-(2^24-1)*2^168)) = true := by decide +kernel
theorem rejectClobberPaused : refused setFeeBlock setFeeInfo keepFee
    (0x7f :: Tarn.bytesOf 32 (2^256-1-(2^24-1)*2^160)) = true := by decide +kernel
-- Nothing of the old word is kept.
theorem rejectClobberAll : refused setFeeBlock setFeeInfo keepFee (0x7f :: Tarn.bytesOf 32 0) = true := by decide +kernel
-- The old fee is not cleared first.
theorem rejectDirtyField : refused setFeeBlock setFeeInfo keepFee
    (0x7f :: Tarn.bytesOf 32 (2^256-1)) = true := by decide +kernel
theorem rejectSkippedMerge : refused setFeeBlock setFeeInfo [0x60,0xa8,0x1b,0x17] [0x60,0xa8,0x1b,0x03] = true := by
  decide +kernel
-- A fee of 17 bits would reach the nonce.
theorem rejectWideFee : refused setFeeBlock setFeeInfo [0x80,0x61,0xff,0xff,0x10] [0x80,0x62,0x01,0xff,0xff] = true := by
  decide +kernel

theorem rejectReadShift : refused fieldsBlock fieldsInfo [0x60,0xa8,0x1c] [0x60,0xb0,0x1c] = true := by decide +kernel
theorem rejectReadMask : refused fieldsBlock fieldsInfo [0x61,0xff,0xff,0x16] [0x61,0x7f,0xff,0x16] = true := by decide +kernel
theorem rejectReadUnmasked : refused fieldsBlock fieldsInfo [0x61,0xff,0xff,0x16] [0x61,0xff,0xff,0x17] = true := by
  decide +kernel

/-! ### What the simpler entry leaves out

The code is checked against `tidied`, which has none of the checks that hold
and reads a word once. Each case is the source with one thing changed, and
the proposal that was made for the source has to fail for it. -/

-- The nonce is taken from the slot below.
theorem rejectOtherSlot : refused depositBlock depositInfo [0x80,0x60,0xb8,0x1c] [0x81,0x60,0xb8,0x1c] = true := by
  decide +kernel

/-- None of the checks that are left can go, whatever the plan says of it. -/
theorem allChecksNeeded : allNeeded fused tidied tidy = true := by decide +kernel

/-- The source with other nodes. -/
private noncomputable def with_ (f : Tarn.Kernel.Node → Tarn.Kernel.Node) : DAG.Entry := ⟨fused.nodes.map f,fused.body⟩
private def proposed (a : DAG.Entry) : Bool := tidyOk a tidied tidy
example : proposed (with_ id) = true := by decide +kernel

-- A nonce of all the bits there are can wrap, so its check does not hold.
theorem rejectWideNonce :
    proposed (with_ fun | .num n => .num (cond (n == 2^64-1) (2^256-1) n) | n => n) = false := by decide +kernel
-- An owner from the calldata may be wider than an address.
theorem rejectWideOwner :
    proposed (with_ fun | .num n => .num (cond (n == 2^160-1) (2^168-1) n) | n => n) = false := by decide +kernel

/-- The flow with every alias of another node: the word written or read last
    is not the one that is used. -/
private def misnamed : Flow → Flow
  | .choose i p q => .choose i (misnamed p) (misnamed q)
  | .method p => .method (misnamed p)
  | .alias y j p => .alias (y-1) j (misnamed p)
  | .read q j p => .read q j (misnamed p)
  | .write t x y p => .write t x y (misnamed p)
  | .log d ts p => .log d ts (misnamed p)
  | .require i d p => .require i d (misnamed p)
  | .arg i j p => .arg i j (misnamed p)
  | p => p

theorem rejectMisnamed : misnamed fused.body ≠ fused.body ∧
    proposed ⟨fused.nodes,misnamed fused.body⟩ = false := by decide +kernel

/-- The flow without its first write to storage. -/
private def unwritten : Flow → Flow
  | .write _ _ _ p => p
  | .method p => .method (unwritten p)
  | .require i d p => .require i d (unwritten p)
  | .read q j p => .read q j (unwritten p)
  | .alias y j p => .alias y j (unwritten p)
  | p => p

private def writes : Flow → Nat
  | .write _ _ _ p => writes p + 1
  | .method p | .require _ _ p | .read _ _ p | .alias _ _ p | .log _ _ p | .arg _ _ p => writes p
  | _ => 0

/-- `deposit` writes slot 2 twice with a check between. The first write goes
    because slot 0 was written before both: the frame is not static. Without
    that write it stays, for a static frame has to halt at it and not revert
    at the check. -/
theorem keepsFirstWrite :
    let p := dispatch.read.body.methods.getLastD .pass
    writes p = 4 ∧ writes (DAG.Entry.fuse ⟨dispatch.read.nodes,p⟩).body = 3 ∧
    writes (unwritten p) = 3 ∧ writes (DAG.Entry.fuse ⟨dispatch.read.nodes,unwritten p⟩).body = 3 := by
  decide +kernel

/-! The two words follow the code. -/

/-- PUSH2 of a place in them. -/
def past (n : Nat) := 0x61 :: Tarn.bytesOf 2 (code.length + n)

private def loads (n : Nat) := past n ++ [0x5f,0x39]

theorem rejectOffsetBefore : refused setFeeBlock setFeeInfo (loads 0) (0x61 :: Tarn.bytesOf 2 (code.length-1) ++ [0x5f,0x39]) = true := by
  decide +kernel
theorem rejectOffsetAfter : refused setFeeBlock setFeeInfo (loads 0) (loads 1) = true := by decide +kernel
theorem rejectOtherWord : refused setFeeBlock setFeeInfo (loads 0) (loads 32) = true := by decide +kernel
theorem rejectPastEnd : refused capOfBlock capOfInfo (loads 32) (loads 64) = true := by decide +kernel
theorem rejectShortCopy : refused capOfBlock capOfInfo ([0x60,0x20] ++ past 32) ([0x60,0x1f] ++ past 32) = true := by
  decide +kernel
-- The caller must not choose the word.
theorem rejectCalldata : refused capOfBlock capOfInfo (loads 32) (past 32 ++ [0x5f,0x37]) = true := by decide +kernel

end Verified

namespace Created

private def returns (n : Nat) := Verified.past n ++ [0x5f,0xf3]
private def stores (n : Nat) := Verified.past n ++ [0x52]

private def refused (old new : List Nat) : Bool :=
  match patch code 0 old new with
  | some bs => !check tidied.nodes witness cuts bs tidied.body (cut 0 []) none
  | none => false

example : refused (returns 64) (returns 64) = false ∧
    (patch code 0 (returns 64) (returns 64)).isSome = true := by decide +kernel

-- The words are not returned, or only the first is.
theorem rejectNoWords : refused (returns 64) (returns 0) = true := by decide +kernel
theorem rejectOneWord : refused (returns 64) (returns 32) = true := by decide +kernel
-- Word 0 is stored a byte off, or where word 1 goes.
theorem rejectStoreOffset : refused (stores 0) (stores 1) = true := by decide +kernel
theorem rejectStoreSwap : refused (stores 0) (stores 32) = true := by decide +kernel

end Created

/-! `Tidying` leaves no alias in this entry. Where it proposes nothing the
code is checked against one: a slot is returned as two words, assembled by
hand. The alias has no instruction, so the slot of the stack that it names
has to hold the word. -/
namespace Named

private def entry (y : Nat) : DAG.Entry :=
  ⟨[.num 0,.wvar 1,.wvar 2],.read (.slot 0) 1 (.alias y 2 (.finish [1,2]))⟩
private def twice := [0x5f,0x54,0x80,0x5f,0x52,0x60,32,0x52,0x60,64,0x5f,0xf3]

private def node (i : Nat) (tag : Tarn.Kernel.Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨(entry 1).nodes,[0,1,2],(entry 1).nodes,[0,1,2],[node 0 (.lit 0),node 1 (.is 1),node 2 (.is 2)],[0,1,2]⟩
-- The alias stands after the DUP.
private def cuts := layout [(0,⟨1,[]⟩),(2,⟨1,[]⟩),(3,⟨6,[]⟩)]

theorem acceptNamed : accepts (entry 1) witness cuts twice = true := by decide +kernel
/-- The alias names the key. -/
theorem rejectNamed : accepts (entry 0) witness cuts twice = false := by decide +kernel
/-- The second word is the size of the calldata. -/
theorem rejectNoSlot : accepts (entry 1) witness cuts (twice.set 2 0x36) = false := by decide +kernel

end Named
