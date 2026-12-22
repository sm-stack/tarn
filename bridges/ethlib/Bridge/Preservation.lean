/- State preservation for stock instructions, independent of Ordinary.
   A static call needs a separate proof for the child and the continuation. -/
import Bridge.Dispatch

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Tarn

-- Keep the observable world across ordinary instructions, allowing access
-- accounting and changes to gas, memory and the stack.
def effects (e : Frame) :=
  (e.state.parent, e.state.storageWrites, e.state.storageClears,
   e.state.transientStorage, e.state.accountWrites, e.substate.logs)

def snapshot (e : Frame) := (effects e, e.returnData, e.message)

private theorem next_ok {a : Except EvmError Frame} {f : Frame} :
    (StepResult.next <$> a) = .ok (.next f) ↔ a = .ok f := by
  cases a <;> constructor <;> intro eq <;> cases eq <;> rfl

set_option maxHeartbeats 4000000 in
theorem dispatch_snapshot {e f : Frame} {op : Opcode} {i : Instr} {n : Nat}
    (tr : translate e op = some (i,n)) (ordinary : i ≠ .staticcall)
    (hr : dispatch op e = .ok (.next f)) : snapshot f = snapshot e := by
  have firstSome {α : Type} (x : α) (y : Option α) : (some x <|> y) = some x := rfl
  have skipNone {α : Type} (y : Option α) : (none <|> y) = y := rfl
  cases op <;> cases tr
  case staticcall => contradiction
  all_goals
    simp only [dispatch,instruction,stackOnlyStep,controlFlowStep,memoryDataStep,
      returnOpStep,environmentStep,accountStep,firstSome,skipNone,next_ok,
      show Fork.fusaka ≥ .byzantium by decide,↓reduceIte] at hr
    simp only [binaryOp,unaryOp,ternaryOp,expStep,keccak256Step,popStep,pushN,
      EthLib.Execution.Evm.dupN,EthLib.Execution.Evm.swapN,jumpStep,jumpiStep,jumpdestStep,
      readFrame,calldataloadStep,mloadStep,mstoreStep,mstore8Step,mcopyStep,copyToMemory,
      extcodecopyStep,returnStep,revertStep,haltWithOutput,chargeGasAndMemory,chargeGas,
      popWord,pushWord,bind_assoc,pure_bind] at hr
    -- After reassociating binds we only need the results of stack
    -- operations, gas charges and account lookups, never their values.
    repeat' first
      | (obtain ⟨_, -, hr⟩ := bind_ok_iff.mp hr; try dsimp only at hr)
      | split at hr
      | (cases hr <;> rfl)

theorem next_effects {cd : Call} {e f : Frame} {i : Instr} {n : Nat}
    (h : StateRel (view e) e) (env : Inputs cd e) (acc : i = .extcodecopy → Accounts cd e)
    (dec : decode (Tarn.drop e.pc (bytes e.code)) = some (i,n))
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    (i = .staticcall ∧ n = 1 ∧ callStep .staticcall e = .ok (.next f)) ∨
    (i ≠ .staticcall ∧ Ordinary e (execI cd (bytes e.code) i (e.pc+n) (view e)) f ∧
      snapshot f = snapshot e) := by
  obtain ⟨op,tr,eq⟩ := decode_eq e dec
  rw [eq] at hs
  by_cases hi : i = .staticcall
  · subst i
    cases op <;> cases tr
    exact .inl ⟨rfl,rfl,hs⟩
  obtain ⟨_,he,effect⟩ := dispatch_sim h env acc tr hs hi
  cases he
  exact .inr ⟨hi,effect,dispatch_snapshot tr hi hs⟩

end Osaka
