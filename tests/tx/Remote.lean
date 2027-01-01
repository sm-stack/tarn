import Tarn.Tx.PageSegments
import Tarn.Tx.Procedure
import Tarn.Tx.Generate

open Tarn Tarn.Tx
open Tarn.EVM (frame From)
open Tarn.EVM.Satellite (independent)

-- A PUSH can contain account opcodes. The next instruction is checked,
-- even when a jump is the only way to reach it.
example : independent [0x62,0x47,0x54,0x5c,0x00] 0 = true := by decide
example : independent [0x60,0x54,0x5b,0x54] 0 = false := by decide
example : independent [0x60,3,0x56,0x5b,0x5c] 0 = false := by decide
example : independent [0x47] 0 = false := by decide

-- The scan resumes halfway through a PUSH. Treating the first payload
-- byte as an opcode, or skipping the following instruction, is rejected.
section
open Procedure.ArrayCall
private def crossingBytes := [0x62,0x47,0x54,0x5c,0x00]
example : independent crossingBytes 0 = true :=
  scan_ok (n := 2) (next := 2) (by decide +kernel) (by decide +kernel)
example : scan crossingBytes 0 2 ≠ some 3 := by decide +kernel
example : scan [0x54,0x5c,0x47] 2 3 = none := by decide +kernel
example : scan [0x54,0x5c,0x00] 2 4 = none := by decide +kernel
end

section
open DAG
private def indexedWord (i j : Nat) : Witness :=
  ⟨[.wvar i],[0],[.wvar j],[0],[.node ⟨0,.is 0,[]⟩],[0]⟩
private def validWord (i j : Nat) :=
  let w := indexedWord i j
  wordFacts (w.tries w.mid) w 0 1
example : validWord 1 1 = true := by decide +kernel
example : validWord 1 0 = false := by decide +kernel
-- The original rule admits the slot exactly at the end of the frame.
example : validWord 2 2 = true := by decide +kernel
example : validWord 3 3 = false := by decide +kernel
/-- info: 'Tarn.Tx.DAG.wordFacts_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wordFacts_ok
end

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

-- Two words saved top first and loaded bottom first, with 64 memory bytes.
example : PackedCall.path [0x60,64,0x5f,0x5f,0x37,0x60,96,0x35,0x60,64,0x35] 0
    (PackedCall.prologue 64 2) = some 11 := by decide
example : PackedCall.path [0x60,64,0x5f,0x5f,0x37,0x60,64,0x35,0x60,96,0x35] 0
    (PackedCall.prologue 64 2) = none := by decide
-- A satellite sending a second call must subtract the incoming header.
example : PackedCall.path [0x60,64,0x52,0x60,96,0x36,0x03,0x60,96,0x60,96,0x37,
    0x5f,0x5f,0x60,96,0x36,0x03,0x60,96,0x01,0x5f,0x61,16,0,0x5f,0x19] 0
    (PackedCall.prepare 96 64 1 4096) = some 27 := by decide
example : PackedCall.path [0x60,64,0x52,0x36,0x60,96,0x60,96,0x37,
    0x5f,0x5f,0x60,96,0x36,0x03,0x60,96,0x01,0x5f,0x61,16,0,0x5f,0x19] 0
    (PackedCall.prepare 96 64 1 4096) = none := by decide
/-- info: 'Tarn.Tx.PackedCall.transfer_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.transfer_ok

-- The mask is mandatory. ADD alone would let a wrapped offset read a
-- saved stack word, and copying without the second SWAP changes the destination.
example : PackedCall.path [0x60,32,1,0x80,0x60,32,0x11,0x5f,3,0x17,0x35] 0
    (PackedCall.loadOps 32) = some 11 := by decide
example : PackedCall.path [0x60,32,1,0x35] 0 (PackedCall.loadOps 32) = none := by decide
example : PackedCall.path [0x90,0x60,32,1,0x80,0x60,32,0x11,0x5f,3,0x17,0x90,0x37] 0
    (PackedCall.copyOps 32) = some 13 := by decide
example : PackedCall.path [0x90,0x60,32,1,0x80,0x60,32,0x11,0x5f,3,0x17,0x37] 0
    (PackedCall.copyOps 32) = none := by decide
/-- info: 'Tarn.Tx.PackedCall.loadOps_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.loadOps_ok
/-- info: 'Tarn.Tx.PackedCall.copyOps_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.copyOps_ok

-- Check the whole replacement at the PC where the offset is on the stack.
private def romRead (dst op : Nat) : List Nat := [0x60,1,1,0x60,dst,0x61,16,0,op]
example : PackedCall.tableRead (romRead 0 0x3c) 0 1 4096 = some 9 := by decide
example : PackedCall.tableRead (romRead 1 0x3c) 0 1 4096 = none := by decide
example : PackedCall.tableRead (romRead 0 0x39) 0 1 4096 = none := by decide
example : PackedCall.tableRead (romRead 0 0x3c) 0 1 4097 = none := by decide
example : PackedCall.tableRead (romRead 0 0x3c) 0 2 4096 = none := by decide
/-- info: 'Tarn.Tx.PackedCall.tableRead_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.tableRead_ok

-- A PUSH3 of an old PC becomes a PUSH2. The fall-through and the taken
-- edge must both still be correct. A PUSH payload is never a target.
private def mapped (dest fall : Nat) : Nat → Option Nat
  | 66000 => some 0
  | 66005 => some fall
  | 67000 => some dest
  | _ => none
private def branch (d op : Nat) := [0x61,0,d,op,0x60,0x5b,0x5b]
example : PackedCall.mappedJump (branch 6 0x57) (mapped 6 4) 66000 67000 66005 true = true := by decide
example : PackedCall.mappedJump (branch 6 0x57) (mapped 6 5) 66000 67000 66005 true = false := by decide
example : PackedCall.mappedJump (branch 5 0x57) (mapped 5 4) 66000 67000 66005 true = false := by decide
example : PackedCall.mappedJump (branch 5 0x56) (mapped 6 4) 66000 67000 66005 false = false := by decide
example : PackedCall.mappedJump (branch 6 0x56) (mapped 6 4) 66000 67000 66005 false = true := by decide
/-- info: 'Tarn.Tx.PackedCall.mappedJump_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.mappedJump_ok

-- Both images must end at or before the first byte of a zero fill.
example : PackedCall.zeroFill [1,2] [0x60,4,0x90,0x39] 0 4 = some 4 := by decide
example : PackedCall.zeroFill [1,2,3,4,5] [0x60,4,0x90,0x39] 0 4 = none := by decide
example : PackedCall.zeroFill [1,2] [0x60,4,0x90,0x39,1] 0 4 = none := by decide
example : PackedCall.zeroFill [1,2] [0x60,4,0x91,0x39] 0 4 = none := by decide
/-- info: 'Tarn.Tx.PackedCall.zeroFill_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.zeroFill_ok

-- A compact literal can stop after SHL or add a low byte. Neither the
-- suggested operands nor the replacement bytecode are trusted.
private def rebuilt := [0x60,3,0x60,72,0x1b,0x60,9,0x01]
example : PackedCall.literalAt rebuilt 0 (3 * 2^72) (.shifted 3 72 none) = some 5 := by decide
example : PackedCall.literalAt rebuilt 0 (3 * 2^72+9) (.shifted 3 72 (some 9)) = some 8 := by decide
example : PackedCall.literalAt rebuilt 0 (3 * 2^72+8) (.shifted 3 72 (some 9)) = none := by decide
example : PackedCall.literalAt rebuilt 0 (3 * 2^72+8) (.shifted 3 72 (some 8)) = none := by decide
example : PackedCall.literalAt [0x60,3,0x19] 0 (W-4) (.inverted 3) = some 3 := by decide
example : PackedCall.literalAt [0x60,3,0x15] 0 (W-4) (.inverted 3) = none := by decide
/-- info: 'Tarn.Tx.PackedCall.literalAt_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.literalAt_ok

-- Branch to a local label or fall through to a relocated transfer stub.
private def stub (to op : Nat) := [0x61,0,8,0x57,0x61,0,to,op,0x5b,0x5b]
example : PackedCall.mappedJump (stub 9 0x56) (mapped 8 9) 66000 67000 66005 true = true := by decide
example : PackedCall.mappedJump (stub 8 0x56) (mapped 8 9) 66000 67000 66005 true = false := by decide
example : PackedCall.mappedJump (stub 9 0x57) (mapped 8 9) 66000 67000 66005 true = false := by decide
example : PackedCall.edge [0x60,4,0x56,0x60,0x5b] 0 4 = false := by decide

-- A complete transfer carries one live word after a 64-byte memory prefix.
-- The caller is itself a satellite with a 96-byte incoming header.
private def sender (call failed : Nat) := [
  0x5b,0x60,64,0x52,0x60,96,0x36,0x03,0x60,96,0x60,96,0x37,
  0x5f,0x5f,0x60,96,0x36,0x03,0x60,96,0x01,0x5f,0x61,16,0,0x5f,0x19,call,
  0x61,0,40,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,failed,
  0x5b,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xf3]
private def receiver (slot : Nat) := [0x60,64,0x5f,0x5f,0x37,0x60,slot,0x35,0x5b,0]

example : PackedCall.crossing (sender 0xfa 0xfd) (receiver 64) 0 96 64 1 4096 8 = true := by decide
example : PackedCall.crossing (sender 0xf4 0xfd) (receiver 64) 0 96 64 1 4096 8 = false := by decide
example : PackedCall.crossing (sender 0xfa 0xf3) (receiver 64) 0 96 64 1 4096 8 = false := by decide
example : PackedCall.crossing (sender 0xfa 0xfd) (receiver 96) 0 96 64 1 4096 8 = false := by decide
example : PackedCall.crossing (sender 0xfa 0xfd) (receiver 64) 0 96 64 2 4096 8 = false := by decide
example : PackedCall.crossing (sender 0xfa 0xfd) (receiver 64) 0 96 64 1 4097 8 = false := by decide
/-- info: 'Tarn.Tx.PackedCall.crossing_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.crossing_ok

-- A PUSH2 can shrink and a fallthrough can end in an explicit jump.
-- An altered slot, an unproved jump or a frame-dependent read cannot.
private def spanSrc := [0x61,0,32,0x51,0x80,1]
private def spanDst (slot target : Nat) := [0x60,slot,0x51,0x80,1,0x60,target,0x56,0x5b]
private def matchesSpan (slot target : Nat) :=
  PackedCall.straight spanSrc (spanDst slot target) 0 0 6 8 [.push 32,.mload,.dup 1,.add]
example : matchesSpan 32 8 = true := by decide
example : matchesSpan 64 8 = false := by decide
example : matchesSpan 32 7 = false := by decide
example : PackedCall.straight [0x36] [0x36] 0 0 1 1 [.cdsize] = false := by decide
example : PackedCall.straight [0x39] [0x39] 0 0 1 1 [.codecopy] = false := by decide
example : PackedCall.straight [0x34] [0x34] 0 0 1 1 [.callvalue] = false := by decide
/-- info: 'Tarn.Tx.PackedCall.straight_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.straight_ok

-- The flat witness checks the ROM offset and the copy length. A missing
-- assertion or a jump to a valid label cannot establish either constraint.
private def limits := [0x80,0x60,63,0x10,0x5f,0x57,0x81,0x60,32,0x18,0x5f,0x57,0]
open Tarn.Tx.PackedCall in
example : path limits 0 (Test.ceiling.ops 1 63) = some 6 := by decide
open Tarn.Tx.PackedCall in
example : path limits 6 (Test.equal.ops 2 32) = some 12 := by decide
open Tarn.Tx.PackedCall in
example : path limits 0 (Test.ceiling.ops 1 64) = none := by decide
open Tarn.Tx.PackedCall in
example : path limits 6 (Test.equal.ops 1 32) = none := by decide

open Tarn.Tx.PackedCall in
example (cd : TxCall) (mem : Nat → Nat) (own : Own) (n i len : Nat) (result : Run)
    (run : EVM.segment cd limits n (frame ⟨0,[i,len],mem⟩ own []) = some (.done result)) :
    i ≤ 63 ∧ len = 32 := by
  obtain ⟨⟨x,h,small⟩,r⟩ := Test.extract (test := .ceiling) (slot := 1) (bound := 63)
    (stop := 6) (by decide) (by decide) run
  obtain ⟨⟨y,g,exactLen⟩,_⟩ := Test.extract (test := .equal) (slot := 2) (bound := 32)
    (stop := 12) (by decide) (by decide) r
  cases h
  cases g
  exact ⟨small,exactLen⟩

/-- info: 'Tarn.Tx.PackedCall.Test.insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.Test.insert
/-- info: 'Tarn.Tx.PackedCall.Test.extract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.Test.extract

-- The same four table bytes follow the guarded read and the remote STOP.
-- The last index reads one byte followed by 31 bytes of padding.
private def guardedCode (upper length : Nat) :=
  [0x80,0x60,upper,0x10,0x5f,0x57,0x81,0x60,length,0x18,0x5f,0x57,
   0x60,20,0x01,0x5f,0x39,0x5f,0x51,0,1,2,3,4]
private def readPage := [0x60,1,0x01,0x5f,0x61,16,0,0x3c,0x5f,0x51,0]
private def copiesTable (upper length last addr : Nat) :=
  PackedCall.packedRead (guardedCode upper length) readPage [0,1,2,3,last] 0 0 17 8 20 1 3 addr
example : copiesTable 3 32 4 4096 = true := by decide
example : copiesTable 4 32 4 4096 = false := by decide
example : copiesTable 3 31 4 4096 = false := by decide
example : copiesTable 3 32 5 4096 = false := by decide
example : copiesTable 3 32 4 4097 = false := by decide
/-- info: 'Tarn.Tx.PackedCall.packedRead_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.packedRead_ok

-- A bound on a different stack slot, a smaller bound, or an assertion
-- that tests equality cannot justify advancing past a ceiling.
example : PackedCall.boundedPc limits 0 1 63 = 6 := by decide
example : PackedCall.boundedPc limits 0 1 32 = 6 := by decide
example : PackedCall.boundedPc limits 0 1 64 = 0 := by decide
example : PackedCall.boundedPc limits 0 2 63 = 0 := by decide
example : PackedCall.boundedPc limits 6 2 32 = 6 := by decide
/-- info: 'Tarn.Tx.PackedCall.boundedPc_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.boundedPc_ok
/-- info: 'Tarn.Tx.PackedCall.Within.cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.Within.cross

-- A plain span leaves memory unchanged. Writers need a separate bound.
example : PackedCall.straight [0x52] [0x52] 0 0 1 1 [.mstore] = false := by decide
example : PackedCall.straight [0x53] [0x53] 0 0 1 1 [.mstore8] = false := by decide
example : PackedCall.straight [0x5e] [0x5e] 0 0 1 1 [.mcopy] = false := by decide
example : [Instr.dup 1,.swap 2,.push 7,.mulmod,.pop].foldl PackedCall.height 2 = 1 := by decide

-- A word placed at the last full slot fits exactly. The length ceiling
-- for a raw input copy belongs to slot three.
private def writeCode (op : Nat) := [0x80,0x60,32,0x10,0x5f,0x57,op]
example : PackedCall.storeAt (writeCode 0x52) [0x52] 0 0 7 1 64 32 = true := by decide
example : PackedCall.storeAt (writeCode 0x52) [0x52] 0 0 7 1 63 32 = false := by decide
example : PackedCall.storeAt (writeCode 0x52) [0x53] 0 0 7 1 64 32 = false := by decide
private def copyCodeAt (slot : Nat) := writeCode slot ++ [0x60,32,0x10,0x5f,0x57,0x37]
example : PackedCall.copyAt (copyCodeAt 0x82) [0x37] 0 0 13 1 0 64 32 32 = true := by decide
example : PackedCall.copyAt (copyCodeAt 0x81) [0x37] 0 0 13 1 0 64 32 32 = false := by decide
example : PackedCall.copyAt (copyCodeAt 0x82) [0x37] 0 0 13 1 0 63 32 32 = false := by decide
/-- info: 'Tarn.Tx.PackedCall.storeAt_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.storeAt_ok
/-- info: 'Tarn.Tx.PackedCall.copyAt_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.PackedCall.copyAt_ok

namespace PackedFixture
open Tarn.Tx.PackedCall

-- Two sibling proofs cover a straight run and its terminal. An
-- inconsistent height or a changed terminator must fail the replay.
private def plan (depth : Nat) : Plan :=
  let first : Line := ⟨⟨0,0,some 0⟩,2,0,.plain [.push 0,.push 0]⟩
  let last : Line := ⟨⟨2,2,some depth⟩,3,3,.finish false⟩
  ⟨2,.node (some first) (.node (some last) .nil .nil) .nil,
    .node (some 0) .nil (.node (some 1) .nil .nil)⟩

private def page (depth op : Nat) : Page :=
  ⟨[0x5f,0x5f,0xf3],[0x5f,0x5f,op],0,32,plan depth,[],none⟩

private def good := page 2 0xf3
example : (plan 1).range (page 1 0xf3).check 0 2 = false := by decide +kernel
example : (plan 2).range (page 2 0xfd).check 0 2 = false := by decide +kernel

private theorem left : good.plan.range good.check 0 1 = true := by decide +kernel
private theorem right : good.plan.range good.check 1 1 = true := by decide +kernel

theorem joined (cd : TxCall) : ∀ n, At (good.image cd) ⟨0,0,some 0⟩ n := by
  apply Page.runs
  · exact ⟨rfl,by simp [good,page],by simp [good,page]⟩
  · exact Plan.range_add left right
  · decide +kernel

/-- info: 'PackedFixture.joined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms joined
end PackedFixture

namespace PackedDiscovery
open Tarn.Tx.PackedCall

private def code := [0x60,7,0x5f,0x52,0x60,32,0x5f,0xf3]

private def accepted (blockMap : String) (dst : List Nat) : Bool :=
  match discoverPlan code dst 0 blockMap with
  | .error _ => false
  | .ok p =>
    let s : Page := ⟨code,dst,0,32,p,[],none⟩
    p.member ⟨0,0,some 0⟩ && p.range s.check 0 p.count

-- Discovery uses a string parser. Check its proposal separately from
-- the kernel proof, which consumes only the decoded plan.
#guard accepted "0 8 0 0" code
#guard !accepted "0 8 0 1" code
#guard !accepted "0 4 0 0" code
#guard !accepted "0 8 0 0" [0x60,8,0x5f,0x52,0x60,32,0x5f,0xf3]

def longCode : List Nat := List.replicate 260 0x5f ++ [0xf3]
def tables : List (Nat × List Nat) := []
def target : Option Target := none
tx_page first longCode longCode 0 32 "0 261 0 0" tables target

theorem allRanges (cd : TxCall) : ∀ n, At (first.image cd) ⟨0,0,some 0⟩ n :=
  Page.runs ⟨rfl,by simp [first,tables],by simp [first,target]⟩ firstPlanChecked (by decide +kernel)

/-- info: 'PackedDiscovery.allRanges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allRanges
end PackedDiscovery

namespace Returning
open Tarn.Tx.Procedure

-- Successful calls resume after the failure relay. A zero status must
-- still copy and revert, even when the body only returns words.
private def branch (failed : Nat) : List Nat :=
  [0x61,0,11,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,failed,0x5b]

example : status (branch 0xfd) 0 11 = true := by decide +kernel
example : status (branch 0xf3) 0 11 = false := by decide +kernel
example : status (branch 0xfd) 0 10 = false := by decide +kernel

private def pair := [0x60,96,0x51,0x90,0x60,64,0x51,0x90,0x56]
example : restore pair 0 64 2 = some 8 := by decide +kernel
example : restore pair 0 96 2 = none := by decide +kernel
example : restore [0x60,64,0x51,0x91] 0 64 1 = none := by decide +kernel

/-- info: 'Tarn.Tx.Procedure.invoke' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.invoke
/-- info: 'Tarn.Tx.Procedure.shifted_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.shifted_input

-- The wrappers exchange one argument. The second body also returns the
-- original calldata size, with the argument prefix subtracted.
private def echo := [0x5f,0x35,0x61,0,7,0x5b,0x56,0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]

private def withSize := [0x5f,0x35,0x61,0,12,0x5b,0x60,32,0x36,0x03,0x90,0x56,
  0x5b,0x5f,0x52,0x60,32,0x52,0x60,64,0x5f,0xf3]

private def stub (copy : Bool) (failed := 0xfd) : List Nat :=
  let start := [0x5b,0x90,0x60,64,0x52] ++ (if copy then [0x36,0x5f,0x60,96,0x37] else []) ++
    [0x60,if copy then 64 else 32,0x60,64,0x60,32] ++ (if copy then [0x36,0x01] else []) ++
    [0x60,64,0x60,128,0x5f,0x19,0xfa]
  start ++ [0x61,0,start.length+11,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,failed,0x5b] ++
    (if copy then [0x60,96,0x51,0x90] else []) ++ [0x60,64,0x51,0x90,0x56]

example : crossing (stub false) echo 0 64 1 1 128 5 7 false = true := by decide +kernel
example : crossing (stub true) withSize 0 64 1 2 128 5 12 true = true := by decide +kernel
example : crossing (stub true 0xf3) withSize 0 64 1 2 128 5 12 true = false := by decide +kernel
example : crossing (stub true) withSize 0 64 1 2 128 5 12 false = false := by decide +kernel
example : crossing (stub false) echo 0 64 1 1 129 5 7 false = false := by decide +kernel
example : crossing (stub false) echo 0 64 1 1 128 5 6 false = false := by decide +kernel

/-- info: 'Tarn.Tx.Procedure.crossing_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.crossing_ok

/-- A caller can use the original calldata size from a returning child.
    The size includes the argument prefix only while inside the child. -/
theorem sizeViaSatellite (cd : TxCall) (pin : cd.chain.codeAt 128 = withSize)
    (x : Nat) (hx : x < W) (room : 32 + cd.size < W) (mem : Nat → Nat) (own : Own) :
    From cd (stub true ++ [0x5b,0x5f,0x52,0x60,32,0x52,0x60,64,0x5f,0xf3])
      (frame ⟨0,[(stub true).length,x],mem⟩ own []) (.pure [cd.size,x] own) := by
  let e : Kernel.Env := { Kernel.noEnv with word := fun _ => x }
  let g : DAG.Nodes := [.wvar 0,.num 32,.size,.op .sub [2,1]]
  have hs : cd.size < W := by omega
  refine checkedCall (xs := [x]) (ys := [cd.size,x]) (st := []) (copy := true)
    (base := 64) (start := 5) (done_ := 12) (params := [0]) (outputs := [3,0]) (span := ⟨5,[2,3]⟩)
    (x := ⟨DAG.index g,g.length⟩) (g := g) (e := e)
    (by simp only [List.length_cons,List.length_nil]; decide +kernel) pin room
    (by simp [hx]) (by simp [hx,hs]) (by decide +kernel)
    (by unfold DAG.Graph.Valid; dsimp only [g]; decide +kernel)
    (by dsimp only [g]; decide +kernel) ⟨⟨rfl,hx⟩,trivial⟩ ?_ ?_
  · simp only [List.map_cons,List.map_nil]
    rw [Kernel.den_op _ _ _ _ _ (r := 3) (o := .sub) (args := [2,1]) rfl (by simp [allBelow])]
    simp only [List.map_cons,List.map_nil]
    rw [Kernel.den_num _ _ _ _ _ (r := 1) (c := 32) rfl,
        Kernel.den_size _ _ _ _ _ (r := 2) rfl,Kernel.den_wvar _ _ _ _ _ (r := 0) (j := 0) rfl]
    have len : (child true cd 128 mem 64 [x]).size = 32 + cd.size := rfl
    simp only [Op.eval,len,Nat.mod_eq_of_lt room]
    rw [show 32 + cd.size + W - 32 = W + cd.size by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hs]
  exact epilogue_ok _ (by simp [hx,hs]) (by simp only [List.append_nil,List.length_cons,List.length_nil]; decide +kernel) _

/-- info: 'Returning.sizeViaSatellite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sizeViaSatellite

-- A satellite that adds the two incoming words. Only the local witness
-- can justify the instruction and the result slot.
private def arithmetic (op : Nat) := [0x60,32,0x35,0x5f,0x35,0x61,0,13,0x5b,0x91,op,0x90,
  0x56,0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]

private def localGraph (op : Tarn.Op) : DAG.Graph :=
  ⟨DAG.index [.wvar 0,.wvar 1,.op op [0,1]],3⟩

example : bodyCheck (localGraph .add) (arithmetic 1) 8 13 [0,1] [2] ⟨4,[2]⟩ = true := by decide +kernel
example : bodyCheck (localGraph .mul) (arithmetic 2) 8 13 [0,1] [2] ⟨4,[2]⟩ = true := by decide +kernel
example : bodyCheck (localGraph .add) (arithmetic 2) 8 13 [0,1] [2] ⟨4,[2]⟩ = false := by decide +kernel
example : bodyCheck (localGraph .add) (arithmetic 1) 8 13 [0,1] [1] ⟨4,[2]⟩ = false := by decide +kernel

/-- info: 'Tarn.Tx.Procedure.checkedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.checkedCall

-- A parent sends two arguments, then returns the sum supplied by the
-- deployed child. No execution premise about the child is assumed.
private def stubAt (pc : Nat) :=
  let start := [0x5b,0x90,0x60,64,0x52,0x90,0x60,96,0x52,0x60,32,0x60,64,
    0x60,64,0x60,64,0x60,128,0x5f,0x19,0xfa]
  start ++ [0x61,0,pc+start.length+11,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd,0x5b,
    0x60,64,0x51,0x90,0x56]

private def caller := stubAt 0 ++ [0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]

theorem addViaSatellite (cd : TxCall) (pin : cd.chain.codeAt 128 = arithmetic 1)
    (x y : Nat) (hx : x < W) (hy : y < W) (mem : Nat → Nat) (own : Own) :
    From cd caller (frame ⟨0,[39,x,y],mem⟩ own []) (.pure [(x+y)%W] own) := by
  let e : Kernel.Env := { Kernel.noEnv with word := fun j => if j = 0 then x else y }
  have sum := Nat.mod_lt (x+y) (by decide : 0 < W)
  refine checkedCall (xs := [x,y]) (ys := [(x+y)%W]) (st := []) (copy := false)
    (base := 64) (start := 8) (done_ := 13) (params := [0,1]) (outputs := [2]) (span := ⟨4,[2]⟩)
    (x := localGraph .add) (g := [.wvar 0,.wvar 1,.op .add [0,1]]) (e := e)
    (by simp only [List.length_cons,List.length_nil]; decide +kernel) pin (by change 64 < W; decide) (by simp [hx,hy]) (by simp [sum])
    (by decide +kernel) (by unfold DAG.Graph.Valid; decide +kernel) (by decide +kernel) ⟨⟨rfl,hx⟩,⟨rfl,hy⟩,trivial⟩ rfl ?_
  exact epilogue_ok _ (by simp [sum]) (by simp only [List.append_nil,List.length_cons,List.length_nil]; decide +kernel) _

/-- info: 'Returning.addViaSatellite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addViaSatellite

open Tarn.Surface Tarn.Surface.Pure

def product (x y : Nat) := Tarn.wmul x y
def mulPair : Pure (List Nat) := tarn_do
  let x ← Pure.loadWord 0
  let y ← Pure.loadWord 32
  return [product x y]
def mulEntry : Tx (List Nat) := Tarn.Tx.View.toTx (liftM mulPair)
plain_kernel mulEntry

-- The caller uses the generated link for the tidied helper. The local
-- graph and outputs must agree with both the deployed code and the link.
theorem mulViaSatellite (cd : TxCall) (pin : cd.chain.codeAt 128 = arithmetic 2)
    (x y : Nat) (hx : x < W) (hy : y < W) (mem : Nat → Nat) (own : Own) :
    From cd caller (frame ⟨0,[39,x,y],mem⟩ own []) (.pure [product x y] own) := by
  let g := mulEntry.procedures.Returning.product.tidied.nodes
  have small : DAG.WordsInRange [x,y] := by simp [DAG.WordsInRange,hx,hy]
  have bound : product x y < W := Tarn.Tx.Link.mul_lt x y
  refine linkedCall (xs := [x,y]) (ys := [product x y]) (st := []) (copy := false)
    (base := 64) (start := 8) (done_ := 13) (outputs := [2]) (span := ⟨4,[2]⟩)
    (x := ⟨DAG.index g,g.length⟩) (g := g)
    (by change crossing caller (arithmetic 2) 0 64 2 1 128 8 13 false = true; decide +kernel)
    pin (by change 64 < W; decide) small (by simp [bound]) (by decide +kernel)
    (by unfold DAG.Graph.Valid; dsimp only [g]; decide +kernel)
    (by change parameters g 2 = true; dsimp only [g]; decide +kernel)
    (by simp only [List.length_cons,List.length_nil,g]; decide +kernel)
    (fun e => mulEntry.procedures.Returning.product.link x y small e _) ?_
  exact epilogue_ok _ (by simp [bound]) (by change epilogue caller 39 1 = true; decide +kernel) _

/-- info: 'Returning.mulViaSatellite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mulViaSatellite

-- The entry passes two literals to the same ordinary call rule as a
-- local procedure. The continuation returns the resulting stack word.
-- The entry stores a live word below the procedure's scratch area.
-- Only the return label binds a new variable, outside the source graph.
private def saved : List Kernel.Seg := [.word 0 (.lit 11)]

private def program : DAG.Program :=
  ⟨[.num 13,.num 6,.num 7,.op .mul [1,2],.num 11],
   [⟨.pass,.call 0 1 [5] [0]⟩,⟨.finish [3,4],.stop⟩,⟨.pass,.back⟩]⟩

private def localCode : List Nat :=
  [0x60,11,0x5f,0x52,0x60,7,0x60,6,0x60,13,0x60,25,0x56,
   0x5b,0x5f,0x51,0x60,32,0x52,0x5f,0x52,0x60,64,0x5f,0xf3] ++
    stubAt 25

private def trace : DAG.Witness := ⟨program.nodes ++ [.wvar 5],List.range 6,[],[],[],[]⟩

private def cuts := DAG.layout [(0,⟨7,[]⟩),(13,⟨9,[]⟩)] (data := some 0)
private def labels := DAG.index (α := DAG.Info)
  [{ entry := ⟨25,[.is 5,.is 1,.is 2],saved⟩, goal := some ([.is 3],saved), link := 5, params := [5] },
   { entry := ⟨13,[.is 3],saved⟩, deaf := true },
   { entry := ⟨0,[],[]⟩, out := some ⟨12,[.lit 25,.lit 13,.lit 6,.lit 7],saved⟩ }]

private noncomputable def satelliteMul : Satellite :=
  let g := mulEntry.procedures.Returning.product.tidied.nodes
  ⟨arithmetic 2,128,false,2,8,13,g,[2],[(8,⟨4,[2]⟩)],[]⟩

private def mulSite : Site := ⟨25,64,5,[1,2],[3],[]⟩
private def discover (arity results : Nat) :=
  (labels.get 0).bind (Site.discover arity results 64)
example : discover 2 1 = some mulSite := rfl
example : discover 1 1 = none := rfl
example : discover 2 2 = none := rfl
example : discover 3 1 = none := rfl
example : (labels.get 0).bind (Site.discover 2 1 31) = none := rfl
example : (labels.get 0).bind (Site.discover 2 1 32) = some {mulSite with base := 32} := rfl

private theorem childOk : satelliteMul.check = true := by decide +kernel
private theorem siteOk : mulSite.check satelliteMul trace cuts localCode labels 0 = true := by decide +kernel

example : {satelliteMul with outputs := [1]}.check = false := by decide +kernel
example : {mulSite with slot := 1}.check satelliteMul trace cuts localCode labels 0 = false := by decide +kernel
example : {mulSite with params := [2,1]}.check satelliteMul trace cuts localCode labels 0 = false := by decide +kernel
example : mulSite.check {satelliteMul with addr := 129} trace cuts localCode labels 0 = false := by decide +kernel

-- The logical caller has no remote stub or return frame.
private def logical : List DAG.Block :=
  [⟨.finish [3,4],.stop⟩]

private def prefixBlocks := program.blocks.take 2
private theorem prefixOk :
    DAG.stretchOk program.nodes trace cuts localCode labels prefixBlocks 3 = true := by decide +kernel

example : DAG.retains [.wvar 0] [0] (.is 0) (.is 0) = false := by decide +kernel
example : DAG.retains [.wvar 0] [1] (.is 0) (.is 0) = true := by decide +kernel
example : DAG.retains [.num 7] [] (.lit 6) (.is 0) = false := by decide +kernel

private def positions (i : Nat) := i+1
private theorem maps : projected satelliteMul mulSite trace.low positions = true := by decide +kernel
example : projected satelliteMul mulSite trace.low (·+3) = false := by decide +kernel
example : projected satelliteMul {mulSite with results := [5]} trace.low positions = false := by decide +kernel
example : projected satelliteMul mulSite [.num 13,.num 6,.num 7,.op .add [1,2]]
    positions = false := by decide +kernel

private def located : Binding := ⟨mulSite,[1,2,3]⟩
example : satelliteMul.bind trace labels 0 64 = some located := rfl
private theorem boundSite : located.check satelliteMul trace cuts localCode labels 0 = true := by decide +kernel
example : Binding.check ⟨mulSite,[1,2,4]⟩ satelliteMul trace cuts localCode labels 0 = false := by decide +kernel

theorem pinnedResult (cd : TxCall) (pin : cd.chain.codeAt 128 = arithmetic 2) (s : Own) :
    Runs cd s localCode (.pure [42,11] s) := by
  have v : DAG.Valid program.nodes trace := by
    refine ⟨DAG.bare_ok _,DAG.bare_ok _,fun cd e i _ hi => ?_⟩
    change i < 5 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
  have blocks : DAG.Checked program.nodes trace cuts localCode labels cd program.blocks := by
    refine Tarn.Tx.Procedure.prepend (bs := [⟨.pass,.back⟩]) prefixBlocks prefixOk ?_
    exact Binding.attach childOk boundSite (by decide +kernel) pin (by change 64 < W; decide) (by intro h; contradiction) .nil
  exact placed (source := logical) v (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl blocks s

/-- info: 'Returning.pinnedResult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pinnedResult

-- Reconstruct the labels, bindings and extra return node from the
-- emitted bytes alone. Reject a different return PC or child operation.
private def discovers (back : Nat) (op : String) (mixed := false) (guarded := false) : Except String Bool := do
  let end_ := DAG.Flow.finish [2,3]
  let a : DAG.Entry := ⟨[.num 6,.num 7,.op .mul [0,1],.num 11],
    if guarded then .require 0 [] end_ else end_⟩
  let w : DAG.Witness := ⟨a.nodes,List.range 4,a.nodes,List.range 4,
    [.node ⟨0,.lit 6,[]⟩,.node ⟨1,.lit 7,[]⟩,.node ⟨2,.is 2,[0,1]⟩,.node ⟨3,.lit 11,[]⟩],List.range 4⟩
  -- A local call supplies the saved word before the returning call.
  let (code,pc,sites) := if mixed then
      ([0x60,5,0x60,30,0x56,0x5b,0x5f,0x52,0x60,7,0x60,6,0x60,17,0x60,35,0x56,
        0x5b,0x5f,0x51,0x60,32,0x52,0x5f,0x52,0x60,64,0x5f,0xf3,0x5b,
        0x5b,0x60,11,0x90,0x56] ++ stubAt 35,35,[(4,0),(30,0),(34,0)])
    else if guarded then
      ([0x60,6,0x60,8,0x57,0x5f,0x5f,0xfd,0x5b,
        0x60,11,0x5f,0x52,0x60,7,0x60,6,0x60,22,0x60,34,0x56,
        0x5b,0x5f,0x51,0x60,32,0x52,0x5f,0x52,0x60,64,0x5f,0xf3] ++ stubAt 34,34,[])
    else (localCode,25,[])
  let child : DAG.Returning.Frame :=
    ⟨pc,64,128,2,1,8,13,"6020355f3561000d5b91" ++ op ++ "90565b5f5260205ff3",false⟩
  let (cert,_,blocks,_) ← DAG.Returning.discoverFrames a w code [child] [back] sites
  return cert.low.length == 6 && blocks.length == 3

#guard (discovers 13 "02").toOption == some true
#guard (discovers 17 "02" true).toOption == some true
#guard (discovers 13 "02" true).toOption.isNone
#guard (discovers 22 "02" false true).toOption == some true
#guard (discovers 17 "02" false true).toOption.isNone
#guard (discovers 12 "02").toOption.isNone
#guard (discovers 13 "01").toOption.isNone
-- The two arguments occupy the first 64 bytes. A load at caller
-- offset one has to read at 65, with the copy enabled at the stub.
private def readsInput (offset : String) (copy : Bool) : Except String Bool := do
  let a : DAG.Entry := ⟨[.num 6,.num 7,.op .mul [0,1],.num 11,.word 1,.op .add [4,2]],.finish [5,3]⟩
  let w : DAG.Witness := ⟨a.nodes,List.range 6,a.nodes,List.range 6,
    [.node ⟨0,.lit 6,[]⟩,.node ⟨1,.lit 7,[]⟩,.node ⟨2,.is 2,[0,1]⟩,.node ⟨3,.lit 11,[]⟩,
      .node ⟨4,.word 1,[]⟩,.node ⟨5,.is 5,[4,2]⟩],List.range 6⟩
  let start := [0x5b,0x90,0x60,64,0x52,0x90,0x60,96,0x52,0x36,0x5f,0x60,128,0x37,
    0x60,32,0x60,64,0x60,64,0x36,0x01,0x60,64,0x60,128,0x5f,0x19,0xfa]
  let code := localCode.take 25 ++ start ++ [0x61,0,25+start.length+11,0x57,0x3d,0x5f,0x5f,
    0x3e,0x3d,0x5f,0xfd,0x5b,0x60,64,0x51,0x90,0x56]
  let child : DAG.Returning.Frame :=
    ⟨25,64,128,2,1,8,17,"6020355f356100115b910260" ++ offset ++ "350190565b5f5260205ff3",copy⟩
  let (_,_,_,text) ← DAG.Returning.discoverFrames a w code [child] [13] []
  return text.contains ",[0],64⟩"

#guard (readsInput "41" true).toOption == some true
#guard (readsInput "01" true).toOption.isNone
#guard (readsInput "40" true).toOption.isNone
#guard (readsInput "41" false).toOption.isNone
end Returning

namespace OrderedChild
open Tarn.Tx.Procedure Tarn.Tx.DAG

-- The input is the trip count. The return PC stays below the count
-- and index on each turn, then the child returns the final index.
private def nodes : Nodes := [.wvar 0,.num 0,.num 1,.wvar 3,.op .lt [3,0],.op .add [3,2]]
private def w : Witness := ⟨nodes,List.range 6,[],[],[],[]⟩
private def counted : Flow := .loop ⟨3,1,4,5,0,[],[],false⟩ (.next [] []) .pass
private def childCode (latch : Nat) : List Nat :=
  [0x5f,0x35,0x61,0,28, 0x5b,0x90,0x5f,
   0x5b,0x81,0x81,0x10,0x61,0,20,0x57, 0x90,0x50,0x90,0x56,
   0x5b,0x60,1,0x01,0x61,0,latch,0x56,
   0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]
private def proposed (latch result : Nat) :=
  Returning.discoverBody ⟨nodes,counted⟩ w (childCode latch) 5 28 1 [result]

#guard (proposed 8 3).toOption.isSome
#guard (proposed 5 3).toOption.isNone
#guard (proposed 8 0).toOption.isNone

private def proposal (latch : String) (results : Nat) : Returning.Frame :=
  ⟨0,64,128,1,results,5,28,
    "5f3561001c5b905f5b81811061001457905090565b6001016100" ++ latch ++ "565b5f5260205ff3",false⟩

private def certificate (latch : String) (results : Nat) :=
  Returning.certificate (proposal latch results) ⟨nodes,counted⟩ [3]

#guard ((certificate "08" 1).toOption.map fun c =>
  (c.spans.length,c.joins.length,c.checkBody counted,c.check)) == some (4,1,true,false)
#guard (certificate "05" 1).toOption.isNone
#guard (certificate "08" 2).toOption.isNone

private def pieces := layout [(5,⟨3,[]⟩),(8,⟨5,[4]⟩),(16,⟨3,[]⟩),(20,⟨4,[5]⟩)]
  [(8,cut 8 [.is 3,.is 0,.lit 28])]
private theorem countedOk : orderedBodyCheck nodes w pieces (childCode 8) 5 28 1 counted [3] = true := by decide +kernel
example : orderedBodyCheck nodes w pieces (childCode 5) 5 28 1 counted [3] = false := by decide +kernel
example : orderedBodyCheck nodes w pieces (childCode 8) 5 28 1 counted [0] = false := by decide +kernel

private def entry : Program := ⟨nodes,[⟨counted.splice (.finish [3]),.stop⟩]⟩

theorem countedRuns (cd : TxCall) (n : Nat) (h : n < W) (input : loadWord cd.data 0 = n) :
    Runs cd EVM.blank (childCode 8) (entry.enter [n] Kernel.noEnv cd EVM.blank) := by
  have go := orderedBodyCheck_ok (xs := [n]) (cd := cd) (localValid nodes) countedOk (by simpa using h)
  have enter : prologue (childCode 8) 1 28 = some 5 := by decide +kernel
  unfold prologue at enter
  obtain ⟨pc,loads,push⟩ := Option.bind_eq_some_iff.mp enter
  obtain ⟨_,step,eq⟩ := PackedCall.cons push
  cases eq
  refine PackedCall.loads_ok [n] (fun _ => 0) (fun i hi => ?_) loads ?_
  · have : i = 0 := by change i < 1 at hi; omega
    subst i
    exact input
  exact onward (step_next (i := .push 28) step rfl) go

/-- info: 'OrderedChild.countedRuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countedRuns
/-- info: 'Tarn.Tx.Procedure.orderedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.orderedCall

-- The final index becomes a new binding in the caller. The suspended
-- stack and memory remain valid.
private def post (cd : TxCall) (e : Kernel.Env) :=
  bindWord e 3 (value nodes cd e 0)

theorem countedHandoff {low : Nodes} (cd : TxCall) (i : Info) (binds : i.binds = [3])
    (mem : i.entry.mem = []) :
    Handoff nodes low cd counted i [] (post cd) := by
  constructor
  · intro e _ ex k own
    simp only [resume,post,counted,Flow.eval,Head.eval,Head.env,Head.back,Head.left,
      Head.flag,Bool.cond_false,assign,carry,List.map_nil]
    generalize value nodes cd e 0 = n
    suffices h : ∀ r, DAG.iterate (fun _ _ next s => next [] s)
        (fun _ s => k (bindWord e 3 n) s) n r [] own = k (bindWord e 3 n) own from h n
    intro r
    induction r with
    | zero => rfl
    | succ _ ih => exact ih
  · intro e he j
    by_cases hj : j = 3
    · subst j
      rw [post,bound_at]
      exact value_lt (by decide +kernel) he cd 0
    · unfold post
      rw [(same_bind e 3 (value nodes cd e 0)).word (by simpa using hj : j ∉ [3])]
      exact he _
  · intro e _
    rw [binds]
    exact same_bind _ _ _
  · intro e _ st h
    cases st <;> first | trivial | contradiction
  · intro e _ m h
    rw [mem] at h ⊢
    exact acrossCall_ok (same_bind e 3 (value nodes cd e 0)) h

/-- info: 'OrderedChild.countedHandoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countedHandoff

private def stub :=
  let start := [0x5b,0x90,0x60,64,0x52,0x60,32,0x60,64,0x60,32,0x60,64,0x60,128,0x5f,0x19,0xfa]
  start ++ [0x61,0,start.length+11,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd,0x5b,
    0x60,64,0x51,0x90,0x56]

private def label : Info :=
  { entry := ⟨0,[.is 6,.is 0],[]⟩, goal := some ([.is 3],[]), link := 6, params := [6], binds := [3] }

private def site : Site := ⟨0,64,6,[0],[3],[]⟩
private def caller : Witness := {w with low := nodes ++ [.wvar 6]}
private def cuts := layout [] [] (data := some 0)

private theorem countedLink (n : Nat) (env : Kernel.Env) (cd : TxCall) (own : Own) :
    entry.enter [n] env cd own = Run.returns [n] own := by
  change (counted.splice (.finish [3])).eval (value nodes cd) cd {}
    (fun _ _ => .halts) (bindWord env 0 n) own = _
  rw [splice_eval _ _ (.finish [3]) _ counted _ (by decide +kernel)]
  simp only [counted,Flow.eval,Head.eval,Head.env,Head.back,Head.left,
    Head.flag,Bool.cond_false,assign,carry,List.map_nil]
  have first : value nodes cd (bindWord env 0 n) 0 = n :=
    (Kernel.den_wvar _ _ _ _ _ (j := 0) rfl).trans (bound_at _ _ _)
  rw [first]
  suffices h : ∀ r, DAG.iterate (fun _ _ next s => next [] s)
      (fun _ s => Run.returns [value nodes cd (bindWord (bindWord env 0 n) 3 n) 3] s)
      n r [] own = Run.returns [n] own from h n
  intro r
  induction r with
  | zero =>
    have last : value nodes cd (bindWord (bindWord env 0 n) 3 n) 3 = n :=
      (Kernel.den_wvar _ _ _ _ _ (j := 3) rfl).trans (bound_at _ _ _)
    rw [DAG.iterate,last]
  | succ _ ih => exact ih

private def satellite : Satellite :=
  ⟨childCode 8,128,false,1,5,28,nodes,[3],
    [(5,⟨3,[]⟩),(8,⟨5,[4]⟩),(16,⟨3,[]⟩),(20,⟨4,[5]⟩)],[(8,cut 8 [.is 3,.is 0,.lit 28])]⟩

theorem countedAttached (cd : TxCall) (pin : cd.chain.codeAt 128 = childCode 8) :
    Checked nodes caller cuts stub (index [label]) cd [⟨counted,.back⟩] := by
  refine Satellite.attach (p := satellite) (s := site) (post := post cd) (body := counted)
    (failure := fun _ => none)
    (by decide +kernel) ?_ countedOk (by decide +kernel)
    (by decide +kernel) pin (by change 32 < W; decide) ?_ .nil
  · intro i hi
    change some label = some i at hi
    cases hi
    exact countedHandoff cd label rfl rfl
  · intro _ e _ env mem own
    have last : value caller.low cd (post cd e) 3 = value nodes cd e 0 :=
      (Kernel.den_wvar _ _ _ _ _ (j := 3) rfl).trans (bound_at _ _ _)
    have first : value caller.low cd e 0 = value nodes cd e 0 :=
      (Kernel.den_wvar _ _ _ _ _ (j := 0) rfl).trans (Kernel.den_wvar _ _ _ _ _ (j := 0) rfl).symm
    simp only [site,List.map_cons,List.map_nil,first,last]
    exact countedLink _ _ _ _

/-- info: 'OrderedChild.countedAttached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countedAttached
-- The success path returns the argument. A zero argument must relay
-- the failure even if the caller left words below the return address.
private def guardedCode (reject : Nat) : List Nat :=
  [0x5f,0x35,0x61,0,18,0x5b,0x90,0x80,0x61,0,15,0x57,
   0x5f,0x5f,reject,0x5b,0x90,0x56,0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]
private def guarded : Flow := .require 0 [] .pass
private def guardedChild (reject : Nat) : Satellite :=
  ⟨guardedCode reject,128,false,1,5,18,[.wvar 0],[0],
    [(5,⟨4,[]⟩),(12,⟨2,[]⟩),(15,⟨2,[]⟩)],[]⟩

example : (guardedChild 0xfd).checkBody guarded = true := by decide +kernel
example : (guardedChild 0xf3).checkBody guarded = false := by decide +kernel

theorem guardedAttached (cd : TxCall) (pin : cd.chain.codeAt 128 = guardedCode 0xfd) :
    Checked nodes caller cuts stub
      (index [{label with
        entry := ⟨0,[.is 6,.is 0,.lit 42],[]⟩
        goal := some ([.is 0,.lit 42],[])
        binds := []}]) cd [⟨guarded,.back⟩] := by
  refine Satellite.attach (p := guardedChild 0xfd) (s := {site with results := [0], tail := [.lit 42]})
    (post := id) (body := guarded)
    (failure := fun e => if value nodes cd e 0 = 0 then some [] else none)
    (by decide +kernel) (fun _ _ => Handoff.pass.require _ _) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) pin (by change 32 < W; decide) ?_ .nil
  intro _ e _ env mem own
  let x := value caller.low cd e 0
  have eq : value nodes cd e 0 = x := (Kernel.den_wvar _ _ _ _ _ (j := 0) rfl).trans
    (Kernel.den_wvar _ _ _ _ _ (j := 0) rfl).symm
  let c := child false cd 128 mem 64 [x]
  have first : value [.wvar 0] c (bindWord env 0 x) 0 = x :=
    (Kernel.den_wvar _ _ _ _ _ (j := 0) rfl).trans (bound_at _ _ _)
  change (Flow.require 0 [] (.finish [0])).eval (value [.wvar 0] c) c {}
    (fun _ _ => .halts) (bindWord env 0 x) own = _
  simp only [Flow.eval,List.map_cons,List.map_nil,first,eq,id_eq]
  split <;> rfl

/-- info: 'OrderedChild.guardedAttached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms guardedAttached
end OrderedChild

/-- info: 'Tarn.Tx.Procedure.Site.attachOrdered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.Site.attachOrdered

-- Write in the helper and read back through the caller's live array.
namespace BufferCall
open Tarn Tarn.Tx Tarn.Tx.DAG

private def nodes : Nodes := [.num 0,.num 1,.num 32,.wvar 3,.wvar 4]
private def words := Procedure.localWitness nodes
private def code : List Nat := [0x52,0x5f,0x51,0x5b,0x5f,0x52,0x60,32,0x5f,0xf3]
private def path := layout [(0,⟨0,[]⟩),(1,⟨1,[]⟩)]
private def entry := cut 0 [.lit 0,.is 3]
private def left : Grow := .poke 0 0 1 0 3 (.done 2)
private def right : Grow := .peek 0 0 1 0 4 (.done 2)
private def whole : Grow := .poke 0 0 1 0 3 right
private def exitAt (pc : Nat) := fun (fs : List Nat) (stop : Stop) (size : Nat) (s : Kernel.CState) =>
  decide (fs = [] ∧ stop = (2 : Nat) ∧ size = 2 ∧ s = cut pc [])

private def accepts (pc : Nat) := Grow.check nodes words code 0 (path.way words code 0)
  left (exitAt pc) ⟨none,33,[]⟩ [] (2 : Nat) 33 entry none
example : accepts 1 = true := by decide +kernel
example : accepts 2 = false := by decide +kernel

private def loop (rest : Grow) : Grow :=
  .loop ⟨5,0,6,7,1,[],[],false⟩ 2 (.bytes 0) (.poke 0 0 1 0 3 (.next [] [])) rest
example : (loop right).splitAt 2 1 = some (loop (.done 2),right) := by decide +kernel
example : (loop right).splitAt 2 3 = none := by decide +kernel
example : (Grow.fork 0 left right).splitAt 2 1 = none := by decide +kernel

example (v cd ex k) : left.eval v cd ex (right.eval v cd ex k) = whole.eval v cd ex k :=
  Grow.splitAt_eval (size := 2) (n := 1) rfl v cd ex k rfl


private def readExit (id : Nat) := fun (_ : List Nat) (stop : Stop) (size : Nat) (s : Kernel.CState) =>
  decide (stop.top = 2 ∧ size = 2 ∧ s = cut 3 [.is id])

private def reads (id : Nat) := Grow.check nodes words code 0 (path.way words code 0)
  right (readExit id)
    ⟨none,33,[]⟩ [] (2 : Nat) 33 (cut 1 []) none
example : reads 4 = true := by decide +kernel
example : reads 3 = false := by decide +kernel

private theorem room {cd : TxCall} {e : Kernel.Env} {mem}
    (h : Held nodes cd (.first 0) (2 : Nat) e mem) : 0 + (contents e).length < 33 := by
  have end_ : value nodes cd e 2 = 0 + (contents e).length := h.1.1
  rw [← end_]
  rw [show value nodes cd e 2 = 32 from Kernel.den_num _ _ _ _ _ rfl]
  decide

theorem liveArray (cd : TxCall) :
    Going nodes words (.first 0) (2 : Nat) code cd {} entry (fun _ => True)
      (whole.eval (value nodes cd) cd {} (fun e own => Run.returns [value nodes cd e 4] own)) := by
  have v := Procedure.localValid nodes
  have hw : nodes.all wordy = true := by decide +kernel
  intro e own m _ he hm held
  refine Grow.checkProcedure (body := left) (rest := right) (size := 2) (n := 1)
    (fin := exitAt 1) (fs := []) (B := 33) (z := (e = ·)) (o := path.way words code 0)
    v hw hw (way_ok v) _ _ _ rfl rfl (by decide +kernel) ?_ ?_ (by intros; contradiction)
    e own m rfl he hm held
  · rintro _ rfl
    exact ⟨Low.nil,room held⟩
  intro d eq fs stop size t z hx _
  obtain ⟨_,rfl,_,rfl⟩ := of_decide_eq_true hx
  rw [eq rfl]
  intro e' own' m' _ he' hm' held'
  have top := room held'
  refine Grow.check_ok (B := 33) (z := (e' = ·)) (o := path.way words code 0)
    (fin := readExit 4) v hw hw (way_ok v) right [] 2 _ _ (by decide +kernel)
    (by rintro _ rfl; exact ⟨Low.nil,top⟩) ?_ (by intros; contradiction)
    e' own' m' rfl he' hm' ?_
  · intro ret _ _ _ _ _ _ hx _ a s u _ ha hu _
    obtain ⟨_,_,rfl⟩ := of_decide_eq_true hx
    obtain ⟨pc,st,mem⟩ := u
    have pos : pc = 3 := hu.1
    have tags : Stack words.low cd a [.is 4] st := hu.2.1
    obtain ⟨x,xs,rfl,hx,rest⟩ := Kernel.rel_cons tags
    have hx : x = value nodes cd a 4 ∧ x < W := hx
    cases xs <;> try contradiction
    subst pc
    rw [hx.1]
    exact Procedure.epilogue_ok [value nodes cd a 4] (by simpa [hx.1] using hx.2)
      (by change Procedure.epilogue code 3 1 = true; decide +kernel) mem
  · exact held'

/-- info: 'BufferCall.liveArray' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms liveArray
end BufferCall

namespace ArrayBoundary
open Tarn.Tx.DAG Tarn.Tx.Procedure.ArrayCall

private def child : List Nat :=
  [0x60,32,0x5f,0x5f,0x37,0x61,0,10,0x5b,0x56,0x5b,0x60,32,0x5f,0xf3]

private def stub (copy : Bool) (failed := 0xfd) : List Nat :=
  let start := [0x5b] ++ (if copy then [0x36,0x5f,0x60,96,0x37] else []) ++
    [0x60,32,0x60,64,0x60,32] ++ (if copy then [0x36,0x01] else []) ++
    [0x60,64,0x60,128,0x5f,0x19,0xfa]
  start ++ [0x61,0,start.length+11,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,failed,0x5b,0x56]

example : crossing (stub true) child 0 64 1 128 true = true := by decide +kernel
example : crossing (stub true) child 0 64 1 128 false = false := by decide +kernel
example : crossing (stub false 0xf3) child 0 64 1 128 false = false := by decide +kernel
example : crossing (stub false) child 0 32 1 128 false = false := by decide +kernel
example : crossing (stub false) child 0 64 2 128 false = false := by decide +kernel
example : prologue child 0 2 10 = none := by decide +kernel
example : epilogue child 10 0 2 = false := by decide +kernel

private def code := stub false ++ [0x5b,0x60,32,0x60,64,0xf3]

private def nodes : Nodes := [.num 0,.num 1,.num 128,.num 7,.num 96]
private def body : Grow := .poke 0 0 1 4 3 (.done 2)
private def target (v : Nat) : List Nat :=
  [0x60,32,0x5f,0x60,96,0x37,0x61,0,16,0x5b,0x60,v,0x60,96,0x52,0x56,0x5b,0x60,32,0x60,96,0xf3]
private def found (v count : Nat) :=
  Returning.discoverArray nodes (Procedure.localWitness nodes) (target v) 96 count 2 9 16 body
private def pieces := layout [(9,⟨3,[]⟩),(15,⟨0,[]⟩)] [] 0 [] (some 0)

#guard ((found 7 1).toOption.map fun d => d.spans.map fun x => (x.1,x.2.steps)) == some [(9,3),(15,0)]
#guard (found 8 1).toOption.isNone
#guard (found 7 2).toOption.isNone

-- A shared store returns to the wrapper through its own local jump.
private def sharedStore (back : Nat) : List Nat :=
  [0x60,32,0x5f,0x60,96,0x37,0x61,0,24,0x5b,
   0x60,back,0x60,17,0x56,0x5b,0x56,
   0x5b,0x60,7,0x60,96,0x52,0x56,0x5b,0x60,32,0x60,96,0xf3]
private def sharedBody (back : Nat) (sites : List (Nat × Nat)) :=
  Returning.discoverArray nodes (Procedure.localWitness nodes) (sharedStore back) 96 1 2 9 24 body [] sites

#guard (sharedBody 15 [(14,0),(17,0),(23,0)]).toOption.isSome
#guard (sharedBody 16 [(14,0),(17,0),(23,0)]).toOption.isNone
#guard (sharedBody 15 [(14,0),(17,0)]).toOption.isNone

example : check nodes (Procedure.localWitness nodes) pieces (target 7) 0 1 2 9 16 body = false := by decide +kernel
example : check nodes (Procedure.localWitness nodes) pieces (target 8) 96 1 2 9 16 body = false := by decide +kernel
example : check nodes (Procedure.localWitness nodes) pieces (target 7) 96 1 2 9 15 body = false := by decide +kernel

/-- The child overwrites a word in its local array. Check both accounts
    and read the returned word from its original location. -/
theorem update (cd : TxCall) (pin : cd.chain.codeAt 128 = target 7) (mem : Nat → Nat)
    (e : Kernel.Env) (he : Bounded e) (own : Own)
    (held : Held [.num 96] cd (.first 64) (0 : Nat) e mem)
    (len : (contents e).length = 32) :
    From cd code (frame ⟨0,[(stub false).length,42],mem⟩ own []) (.pure [7] own) := by
  have top : value [.num 96] cd (lay e (wordsBytes [7])) 0 = 64 + 32 * [7].length :=
    Kernel.den_num _ _ _ _ _ rfl
  refine checkedCall (copy := false) (xs := []) (params := []) (ys := [7]) (failure := none)
    (l := pieces) (home := 96) (cursor := 2) (start := 9) (done_ := 16) (body := body)
    (by decide +kernel) pin (by change 32 < W; decide) (by decide +kernel)
    (Procedure.localValid nodes) (by decide +kernel) (by simp) (fun _ _ => trivial) he held len ?_ top rfl ?_
  · intro call _
    have zero : value nodes call e 0 = 0 := Kernel.den_num _ _ _ _ _ rfl
    have seven : value nodes call e 3 = 7 := Kernel.den_num _ _ _ _ _ rfl
    change output (splice (contents e) (32 * value nodes call e 0) (bytesOf 32 (value nodes call e 3))) _ = _
    rw [zero,seven]
    have eq : splice (contents e) (32*0) (bytesOf 32 7) = wordsBytes [7] := by
      simp only [splice,Nat.mul_zero,List.take_zero,List.nil_append,Kernel.bytesOf_length,Nat.zero_add,
        List.drop_eq_nil_of_le (Nat.le_of_eq len),List.append_nil,len,
        List.take_of_length_le (Nat.le_of_eq (Kernel.bytesOf_length _ _))]
      rfl
    rw [eq,output_words (by simp; decide)]
    rfl
  intro m ok _
  have bytes : bytesAt m 64 32 = wordsBytes [7] := ok.2.1
  have read : loadWord m 64 = 7 := by
    unfold loadWord
    rw [bytes]
    decide +kernel
  refine onward (m' := frame ⟨28,[42],m⟩ own (wordsBytes [7])) (step_next (i := .jumpdest) rfl rfl) ?_
  refine onward (m' := frame ⟨30,[32,42],m⟩ own (wordsBytes [7])) (step_next (i := .push 32) rfl rfl) ?_
  refine onward (m' := frame ⟨32,[64,32,42],m⟩ own (wordsBytes [7])) (step_next (i := .push 64) rfl rfl) ?_
  refine ⟨1,step_done (i := .ret) (out := .returns [7]) rfl ?_⟩
  change Step.done (.returns [loadWord m 64]) = _
  rw [read]

/-- info: 'ArrayBoundary.update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms update
/-- info: 'Tarn.Tx.Procedure.ArrayCall.calldata' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.ArrayCall.calldata
end ArrayBoundary

namespace ArrayInterval
open Tarn.Tx.DAG
private def nodes : Nodes := [.num 1,.num 96,.num 0,.wvar 3,.num 5,.op .shl [4,3],.op .add [5,1],
    .num 32,.op .add [6,7],.op .lt [3,0],.op .iszero [9],.wvar 11,.wvar 12,.op .add [3,0]]
private def zero : Head := ⟨3,2,9,13,0,[],[],false⟩
private def source : DAG.Entry := ⟨nodes,.built 96 1 (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.peek 0 2 3 1 11 (.poke 0 2 3 1 11 (.peek 0 2 3 1 12 (.done 6))))) {} .close (.finish [12])⟩
#guard (source.body.arrayProcedures source.nodes).flatMap ArrayRegion.lines == ["PROC ARRAY 3 3"]
private def separated : ArrayRegion := ⟨3,96,1,6,.poke 0 2 3 1 2
  (.require 0 [] (.peek 0 2 3 1 11 (.poke 0 2 3 1 11 (.done 6))))⟩
#guard separated.lines == ["PROC ARRAY 3 1","PROC ARRAY 3 2 2 11"]
private def scratch : Grow :=
  .built 6 0 none (.loop zero 6 (.words 8) (.put 2 8 (.next [] []))
    (.peek 1 2 3 1 11 (.poke 0 2 3 1 11 (.done 6)))) {} (.hash 12)
    (.fork 11 (.poke 0 2 3 1 12 (.done 6)) (.done 6))
#guard (Procedure.ArrayCall.operands scratch).isSome
#guard (Procedure.ArrayCall.operands (.put 2 8 (.done 8))).isNone
#guard (Procedure.ArrayCall.operands (.poke 1 2 3 1 12 (.done 6))).isNone
#guard (Procedure.ArrayCall.operands (.built 6 0 none scratch {} .ret (.done 6))).isNone

-- A dynamic read must saturate on overflow. A wrapping addition alone
-- could read a caller argument instead of the zero padding.
private def dynamicRead : Nodes :=
  [.wvar 0,.num 32,.num 0,.op .add [1,0],.op .lt [3,1],.op .sub [2,4],.op .or [5,3],.read 6]
private def relocated (g : Nodes) (copy := true) :=
  Procedure.ArrayCall.projected ⟨4,1⟩ [.wvar 0,.read 0] g copy 32 [0,1] [1]
    (Procedure.ArrayCall.numbering [(0,0),(1,7)])
example : relocated dynamicRead = true := by decide +kernel
example : relocated (dynamicRead.set 7 (.read 3)) = false := by decide +kernel
example : relocated (dynamicRead.set 4 (.op .lt [1,3])) = false := by decide +kernel
example : relocated (dynamicRead.set 1 (.num 64)) = false := by decide +kernel
example : relocated dynamicRead false = false := by decide +kernel

example : tableEntries 2 1 [0x545c,0x4747] [0x54,0x5c,0x61,0x47,0x47,0] = true := by decide +kernel
example : tableEntries 2 0 [0x545c,0x4747] [0x54,0x5c,0x61,0x47,0x47,0] = false := by decide +kernel
example : tableEntries 2 1 [0x545c,0x4747] [0x54,0x5c,0x61,0x47,0x46,0] = false := by decide +kernel
example : dataScale [0x60,3,2] 0 = (1,1,3) := by decide +kernel
example : dataScale [0x60,3,1] 0 ≠ (1,1,3) := by decide +kernel

-- A false comparison carries an upper bound into an indexed read only
-- when the next node is the complement of exactly that comparison.
private def testedIndex : Nodes := [.num 2,.wvar 1,.op .lt [0,1],.op .iszero [2]]
example : (bounds (bare testedIndex) (learnt testedIndex false 2 []) 2 1).hi = 2 := by decide +kernel
example : elem 3 (learnt (testedIndex.set 3 (.op .iszero [1])) false 2 []) = false := by decide +kernel
example : elem 3 (learnt testedIndex true 2 []) = false := by decide +kernel
#guard (Procedure.ArrayCall.operands
  (.built 6 0 none (.part 16 2 3 8 (.done 8)) {} (.hash 11) (.done 6))) == some [2]
#guard (Procedure.ArrayCall.operands (.part 16 2 3 8 (.done 8))).isNone

private def selectNodes : Nodes := [.wvar 0,.num 1,.num 2,.ite 0 1 2]
#guard Procedure.ArrayCall.projected ⟨4,1⟩ selectNodes selectNodes false 32 [0,1,2,3] [3]
#guard !Procedure.ArrayCall.projected ⟨4,1⟩ selectNodes selectNodes false 32 [0,1,3] [3]
#guard !Procedure.ArrayCall.projected ⟨4,1⟩ selectNodes (selectNodes.set 3 (.ite 0 2 1)) false 32 [0,1,2,3] [3]

private def hashNodes : Nodes := [.wvar 0,.keccak [0],.hash [1] [(0,16)]]
#guard Procedure.ArrayCall.projected ⟨4,1⟩ hashNodes hashNodes false 32 [0,1,2] [2]
#guard !Procedure.ArrayCall.projected ⟨4,1⟩ hashNodes (hashNodes.set 2 (.hash [1] [(0,32)])) false 32 [0,1,2] [2]
private def child := "60205f6060376020356100125b90606052565b60206060f3"
private def stub : List Nat := [0x5b,0x90,0x60,128,0x52,0x60,32,0x60,96,0x60,64,0x60,96,0x60,128,0x5f,0x19,0xfa,
    0x61,0,29,0x57,0x3d,0x5f,0x5f,0x3e,0x3d,0x5f,0xfd,0x5b,0x56]
private def row := s!"array 3 1 1 96 1 11 frame 0 96 80 1 0 12 18 false {child}"
private def certify (text : String) (code := stub) : Except String Nat := do
  let a ← Returning.parseArray text
  let (_,_,_,_,d,_) ← Returning.arrayCertificate source a code
  return d.spans.length

#guard (certify row).toOption == some 2
#guard (certify (row.replace "3 1 1" "3 0 1")).toOption.isNone
#guard (certify (row.replace "3 1 1" "3 1 2")).toOption.isNone
#guard (certify (row.replace "11 frame" "12 frame")).toOption.isNone
#guard (certify (row.replace "602035" "600035")).toOption.isNone
#guard (certify (row.replace "606052" "604052")).toOption.isNone
#guard (certify row (stub.set 3 96)).toOption.isNone
#guard (certify row (stub.set 28 0xf3)).toOption.isNone

/-- info: 'Tarn.Tx.Procedure.ArrayCall.checkedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Tarn.Tx.Procedure.ArrayCall.checkedCall
private def caller : List Nat :=
  Tarn.bytesOf 35 0x600160608160051b9062ffffff9039506060516019610023565b6060515f5260205ff3 ++ stub.set 20 64
private def frame := row.replace "frame 0 " "frame 35 "
private def deployed (code : List Nat) (text : String) (back := 25) : Except String Nat := do
  let r ← Returning.parseArray text
  let (_,d,_) ← Returning.discoverUpdates source (Procedure.localWitness nodes) code [r] [back] []
  return d.spans.length
#guard (deployed caller frame).toOption == some 5
#guard (deployed caller frame 26).toOption.isNone
#guard (deployed (caller.set 23 36) frame).toOption.isNone
#guard (deployed (caller.set 28 0x52) frame).toOption.isNone
#guard (deployed caller (frame.replace "11 frame" "12 frame")).toOption.isNone
#guard (deployed caller (frame.replace "3 1 1" "3 0 1")).toOption.isNone

private def pieces := layout [(0,⟨2,[]⟩),(15,⟨2,[]⟩),(19,⟨2,[]⟩),(25,⟨2,[]⟩),(29,⟨4,[]⟩)] [] 0 [] (some 0)
private def site : Procedure.ArrayCall.Site :=
  ⟨Tarn.bytesOf 24 0x60205f6060376020356100125b90606052565b60206060f3,128,35,25,1,[11],false,false,96,12,18,
    (nodes.set 3 (.num 1)).set 6 (.num 128),Procedure.localWitness ((nodes.set 3 (.num 1)).set 6 (.num 128)),[2,11],layout [(12,⟨3,[]⟩),(17,⟨0,[]⟩)] [] 0 [] (some 0),{}⟩
private def proposal (s : Procedure.ArrayCall.Site) : Procedure.ArrayCall.Plan := ⟨1,0,cut 0 [],[⟨s,1,1⟩]⟩
private def plan := proposal site
private def accepts (p : Procedure.ArrayCall.Plan) :=
  p.check source (Procedure.localWitness nodes) pieces caller

-- A first call, an intervening update, or different scalar arity
-- cannot establish the exact suffix required at the next entry.
private def saved : Procedure.ArrayCall.Interval := ⟨{site with copy := true},0,1⟩
private def reuse : Procedure.ArrayCall.Interval := ⟨{saved.site with reuse := true},0,1⟩
example : Procedure.ArrayCall.copies false 0 [saved,reuse] = true := by decide +kernel
example : Procedure.ArrayCall.copies false 0 [reuse] = false := by decide +kernel
example : Procedure.ArrayCall.copies false 0 [saved,{reuse with skip := 1}] = false := by decide +kernel
example : Procedure.ArrayCall.copies false 0
    [saved,{reuse with site := {reuse.site with params := []}}] = false := by decide +kernel

example : accepts (proposal {site with used := [2]}) = false := by decide +kernel
-- Lookup tables are supplied by the generator. Each use must still
-- match the caller operand and the deployed instruction span.
example : accepts (proposal {site with names := Procedure.ArrayCall.numbering [(11,2)]}) = false := by decide +kernel
example : accepts (proposal {site with layout := layout [] [] 0 [] (some 0)}) = false := by decide +kernel
example : Procedure.ArrayCall.projected ⟨4,1⟩ [.wvar 0] [.wvar 0] false 32 [0] [0]
    {reverse := .node (some 1) .nil .nil} = false := by decide +kernel
example : accepts (proposal {site with back := 35}) = false := by decide +kernel
example : accepts (proposal {site with params := [12]}) = false := by decide +kernel

-- The entry has only one store. A second call cannot reuse the same
-- update, even with a valid child and a valid first jump.
example : accepts {plan with calls := plan.calls ++ plan.calls} = false := by decide +kernel

-- The allocated length can be substituted only in its own slot.
private def countSlot : Procedure.ArrayCall.Length := ⟨3,1⟩
#guard Procedure.ArrayCall.projected countSlot [.wvar 3] [.num 1] false 32 [0] [0]
#guard !Procedure.ArrayCall.projected countSlot [.wvar 3] [.num 2] false 32 [0] [0]
#guard !Procedure.ArrayCall.projected countSlot [.wvar 2] [.num 1] false 32 [0] [0]
#guard !countSlot.safe (.loop zero 6 (.bytes 0) (.next [] []) (.done 6))
#guard !countSlot.safe (.built 6 0 none (.peek 1 2 3 1 3 (.done 6)) {} .close (.done 6))
#guard countSlot.safe (.built 6 0 none (.peek 1 2 3 1 11 (.done 6)) {} .close (.done 6))

private def conditional := Returning.arrayWords selectNodes
example : upper selectNodes conditional = true := by decide +kernel
example : upper selectNodes {conditional with ids := [0,1,2,0]} = false := by decide +kernel

example (cd : TxCall) (wrong : cd.chain.codeAt 129 ≠ site.target) :
    ¬Procedure.ArrayCall.deployed cd [⟨site,1,1⟩,⟨{site with addr := 129},0,1⟩] :=
  fun h => wrong h.2.2.2.1

theorem returned (cd : TxCall) (real : cd.Padded) (room : cd.size + plan.largest < W)
    (pin : cd.chain.codeAt 128 = site.target) (pre : Own) :
    Runs cd pre caller (source.run cd pre) :=
  Procedure.ArrayCall.Plan.runs (a := source) (b := source) (plan := plan) (l := pieces) rfl
    (fun _ _ => rfl) (Procedure.localValid nodes) (by decide +kernel) ⟨Procedure.localValid _,pin,trivial⟩ real room pre

/-- info: 'ArrayInterval.returned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms returned
end ArrayInterval
