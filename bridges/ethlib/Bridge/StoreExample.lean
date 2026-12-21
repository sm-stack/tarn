/- Concrete, funded PUSH1 1 PUSH0 SSTORE STOP frame. This checks
   satisfiability of the frame hypotheses after message setup. -/
import Bridge.Scan

namespace Osaka.Tx.StoreExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

def addr := toAddressMasked 256
def msg : Msg := {
  blockEnv := {
    chainId := 1, coinbase := addr, number := 1, gasLimit := 30000000,
    timestamp := 1, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 1,
    prevRandao := fun _ => U256.toBeBytes 0, excessBlobGas := fun _ => 0,
    parentBeaconBlockRoot := fun _ => U256.toBeBytes 0, slotNumber := fun _ => 0}
  txEnv := {origin := addr, gasPrice := 1, blobVersionedHashes := fun _ => []}
  caller := addr, target := some addr, currentTarget := addr, gas := 30000,
  value := 0, data := .empty, codeAddress := some addr, code := ⟨#[0x60,1,0x5f,0x55,0]⟩,
  depth := 0, shouldTransferValue := false, isStatic := false, disablePrecompiles := false }

def tx : TransactionState :=
  .ofBlock ⟨⟨(∅ : Std.ExtTreeMap Address Account).insert addr EMPTY_ACCOUNT,∅,∅⟩,∅,∅,∅,∅⟩

def cd : TxCall := ⟨inputOf msg,256,false,256,context msg⟩
def pre : Own := ⟨⟨fun _ => 0,fun _ => 0,0⟩,[]⟩
def root := start msg tx .empty 30000

def after (e : Frame) : Frame :=
  match EthLib.Execution.Evm.step .fusaka e with
  | .ok (.next f) => f
  | _ => e

def a := after root
def b := after a
def c := after b
def z := after c

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private theorem advance_run {e f : Frame} {b : Nat} (h : e.gas ≤ b) (live : e.running = true)
    (hs : EthLib.Execution.Evm.step .fusaka e = .ok (.next f)) :
    execute b e h = execute b f
      (Nat.le_trans (gasHeld_le_of_measure_lt (step_decreases _ live hs)) h) := by
  unfold execute runFrame
  rw [runFrameWith.eq_1, dite_eq_left live]
  split
  · rename_i he; rw [hs] at he; cases he
  · rename_i he; rw [hs] at he; cases he; rfl
  · rename_i he; rw [hs] at he; cases he

private theorem end_run {e : Frame} {b : Nat} (h : e.gas ≤ b) (halted : e.running = false) :
    execute b e h = .ok e := by
  unfold execute runFrame
  rw [runFrameWith.eq_1, dite_eq_right (by simp [halted])]
  rfl

private inductive Live : Frame → Prop where
  | first : Live root
  | second : Live a
  | store : Live b
  | stop : Live c

private theorem progress {e : Frame} (h : Live e) :
    EthLib.Execution.Evm.step .fusaka e = .ok (.next (after e)) ∧
    (after e).error = none ∧ ((after e).running = true → Live (after e)) ∧
    (∀ n, decode (Tarn.drop e.pc (bytes e.code)) ≠ some (.extcodecopy,n)) ∧
    ¬ AtCall e ∧
    (∀ op, extension (Tarn.drop e.pc (bytes e.code)) = some op →
      (∃ tag, localOp op = some tag) ∧ (op = .retSize → e.returnData.size < W)) := by
  cases h
  all_goals
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · intro live
      first | exact .second | exact .store | exact .stop | cases live
    · intro n h; cases h
    · intro h; cases h
    · intro op eq; cases eq <;>
        exact ⟨⟨_,rfl⟩,by intro h; cases h⟩

private theorem visited {e f : Frame} (v : Visit root z e f) (run : e.running = true) :
    Live e := by
  induction v with
  | start => exact .first
  | next _ live hs _ ih =>
    obtain ⟨step,_,next,_⟩ := progress (ih live)
    rw [step] at hs
    cases hs
    exact next run
  | resume _ live hs _ _ _ ih | enter _ live hs _ _ _ _ _ ih =>
    rw [(progress (ih live)).1] at hs
    cases hs

theorem funded_store :
    Execution cd pre [0x60,1,0x5f,0x55,0] msg tx .empty 30000 z true ∧
    Funded root z ∧ z.error = none ∧ (z.state.getStorage addr (U256.toBeBytes 0)).toNat = 1 := by
  refine ⟨⟨rfl,⟨input_ok ..,rfl,rfl,rfl,rfl⟩,⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩,?_,?_,?_⟩,
    ⟨?_,?_⟩,rfl,rfl⟩
  · change Osaka.execute 30000 root _ = .ok z
    erw [advance_run _ rfl (progress .first).1, advance_run _ rfl (progress .second).1,
      advance_run _ rfl (progress .store).1, advance_run _ rfl (progress .stop).1]
    exact end_run _ rfl
  · intro e f vis live _
    obtain ⟨_,_,_,no,never,_⟩ := progress (visited vis live)
    exact ⟨fun _ _ n h => absurd h (no n),fun h => absurd h never⟩
  · intro e vis live
    exact (progress (visited vis live)).2.2.2.2.2
  · intro e f vis live
    obtain ⟨step,_,_,_,never,_⟩ := progress (visited vis live)
    refine ⟨fun _ => by rw [step]; simp,?_,fun h => absurd h never⟩
    intro _ _ _ _ _ h; rw [step] at h; cases h
  · intro e f vis live _ hs
    obtain ⟨step,good,_⟩ := progress (visited vis live)
    rw [step] at hs
    cases hs
    exact good

end Osaka.Tx.StoreExample
