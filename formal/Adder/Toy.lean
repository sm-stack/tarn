/- Smoke test: out = (in0 + in1) * in0, hand-assembled and checked in one segment. -/
import Adder.Sound
import Adder.Gen

namespace Adder.Toy

def kernel : K (List V) := do
  let a ← input 0
  let b ← input 1
  let s ← a + b
  let p ← s * a
  return [p]

/-- PUSH32 p; PUSH0 CALLDATALOAD; DUP2; DUP2; PUSH1 32 CALLDATALOAD; ADDMOD; MULMOD; PUSH0 MSTORE; PUSH1 32 PUSH0 RETURN -/
def code : List Nat :=
  [0x7f, 0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
   0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91, 0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
   0x5f, 0x35, 0x81, 0x81, 0x60, 0x20, 0x35, 0x08, 0x09, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]

/-- Here the tries are computed, not given: the code is small enough. -/
def ctx : Ctx := Gen.context kernel code

/-- ADDMOD makes node 2 and MULMOD node 3. -/
def wit : List Nat := [2, 3]

theorem ctx_ok : CtxOk (compile kernel).nodes ctx := ⟨by decide +kernel, by decide +kernel⟩

theorem checked : lastOk ctx 14 ⟨0, [], []⟩ wit = true := by decide +kernel

theorem correct (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd ctx.code (ctx.outs.map (den cd noLoops noEnv (compile kernel).nodes)) :=
  last_sound ctx_ok hcd checked (start_ok cd noLoops noEnv _)

/-- The context is about this code and this kernel's outputs. -/
example : ctx.code = code ∧ ctx.outs = (compile kernel).outs := by decide +kernel

/-- A wrong witness is refused. -/
example : lastOk ctx 14 ⟨0, [], []⟩ [3, 2] = false := by decide +kernel

/-- So is a plain ADD of two raw calldata words, which can overflow. -/
example : lastOk (Gen.context kernel (code.set 40 0x01)) 14 ⟨0, [], []⟩ wit = false := by decide +kernel

end Adder.Toy

/-- info: 'Adder.seg_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.seg_sound

/-- info: 'Adder.last_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.last_sound

/-- info: 'Adder.fork_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.fork_sound

/-- info: 'Adder.Toy.correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Toy.correct
