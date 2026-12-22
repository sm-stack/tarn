/- Two concrete funded frames, PUSH1 1 PUSH0 SSTORE STOP and
   GAS PUSH0 SSTORE PUSH0 PUSH0 RETURN. They check satisfiability of the
   frame hypotheses after message setup, the second with a question.
   LogExample runs a frame whose CALL reaches a callee that logs. It relates
   the last state only: `Agree` has no rule for an open CALL yet. -/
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
      Stepped op) := by
  cases h
  all_goals
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · intro live
      first | exact .second | exact .store | exact .stop | cases live
    · intro n h; cases h
    · intro h; cases h
    · intro op eq; cases eq <;> exact .inr ⟨_,rfl⟩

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

namespace Osaka.Tx.GasExample
open EthLib.Base EthLib.Execution.Evm Tarn.Tx StoreExample
open Tarn hiding Address U256 Bytes32

def code : List Nat := [0x5a,0x5f,0x55,0x5f,0x5f,0xf3]
def msg : Msg := {StoreExample.msg with code := ⟨#[0x5a,0x5f,0x55,0x5f,0x5f,0xf3]⟩}
def root := start msg tx .empty 30000
def a := after root
def b := after a
def c := after b
def d := after c
def e := after d
def z := after e

/-- The source: ask, then store the answer. -/
def tree : Run := .ask .gas pre fun g => .pure [] (pre.sstore 0 (g % W))

theorem model : Runs cd pre code tree :=
  ⟨1,_,rfl,fun _ => ⟨6,rfl⟩⟩

private inductive Live : Frame → Prop where
  | ask : Live root
  | push : Live a
  | store : Live b
  | off : Live c
  | len : Live d
  | ret : Live e

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private theorem progress {e : Frame} (h : Live e) :
    EthLib.Execution.Evm.step .fusaka e = .ok (.next (after e)) ∧
    (after e).error = none ∧ ((after e).running = true → Live (after e)) ∧
    (∀ n, decode (Tarn.drop e.pc (bytes e.code)) ≠ some (.extcodecopy,n)) ∧
    ¬ AtCall e ∧
    (∀ op, extension (Tarn.drop e.pc (bytes e.code)) = some op →
      Stepped op) := by
  cases h
  all_goals
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · intro live
      first | exact .push | exact .store | exact .off | exact .len | exact .ret | cases live
    · intro n h; cases h
    · intro h; cases h
    · intro op eq; cases eq <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩

private theorem visited {e f : Frame} (v : Visit root z e f) (run : e.running = true) :
    Live e := by
  induction v with
  | start => exact .ask
  | next _ live hs _ ih =>
    obtain ⟨step,_,next,_⟩ := progress (ih live)
    rw [step] at hs
    cases hs
    exact next run
  | resume _ live hs _ _ _ ih | enter _ live hs _ _ _ _ _ ih =>
    rw [(progress (ih live)).1] at hs
    cases hs

/-- 30,000 gas less the 2 that GAS itself costs is what the slot holds. -/
theorem funded_gas :
    Execution cd pre code msg tx .empty 30000 z true ∧
    Funded root z ∧ z.error = none ∧ (z.state.getStorage addr (U256.toBeBytes 0)).toNat = 29998 := by
  refine ⟨⟨rfl,⟨input_ok msg tx .empty 30000,rfl,rfl,rfl,rfl⟩,⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩,?_,?_,?_⟩,
    ⟨?_,?_⟩,rfl,rfl⟩
  · change Osaka.execute 30000 root _ = .ok z
    erw [advance_run _ rfl (progress .ask).1, advance_run _ rfl (progress .push).1,
      advance_run _ rfl (progress .store).1, advance_run _ rfl (progress .off).1,
      advance_run _ rfl (progress .len).1, advance_run _ rfl (progress .ret).1]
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

/-- The bridge follows the question to EthLib's frame. -/
theorem agrees : Agree root z tree :=
  runs_refines_ethlib_fusaka funded_gas.1 model (fun _ => trivial) funded_gas.2.1

/-- `Agree` is not satisfied by any tree with this question. Here the
    source stores 1 in place of the answer. -/
theorem refuted : ¬ Agree root z (.ask .gas pre fun _ => .pure [] (pre.sstore 0 1)) := by
  rintro ⟨_,f,_,_,_,_,msg,_,w,_⟩
  have eq := w.slot 0
  rw [msg] at eq
  exact absurd (eq.trans funded_gas.2.2.2) (by decide)

end Osaka.Tx.GasExample

namespace Osaka.Tx.LogExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample
open Tarn hiding Address U256 Bytes32

/-- Run a concrete frame and the ordinary calls it makes. Creations,
    precompiles, calls with value and exceptional halts give nothing. -/
def drive : Nat → Frame → Option Frame
  | 0, _ => none
  | n+1, e =>
    if e.running then
      match EthLib.Execution.Evm.step .fusaka e with
      | .ok (.next f) => drive n f
      | .ok (.child c msg resume) =>
        if msg.target.isSome ∧ msg.value = 0 ∧ precompileAddress .fusaka msg = none then
          match drive n (initial c msg) with
          | some f =>
            match resume (rollbackOnError c.state f) with
            | .ok g => drive n g
            | .error _ => none
          | none => none
        else none
      | .error _ => none
    else some e

private theorem child_run {c f : Frame} {msg : Msg} (target : msg.target.isSome = true)
    (value : msg.value = 0) (ordinary : precompileAddress .fusaka msg = none)
    (run : ∀ b h, execute b (initial c msg) h = .ok f) (b : Nat) (h : msg.gas < b) :
    Subtype.val <$> children b c msg h = .ok (rollbackOnError c.state f) := by
  have run := run msg.gas (Nat.le_refl _)
  unfold children
  cases ht : msg.target with
  | none => simp [ht] at target
  | some a =>
    simp only [processMessage]
    rw [processMessageWith.eq_1]
    simp only [value,ne_eq,not_true_eq_false,and_false,↓reduceIte,Pure.pure,Except.pure,
      bindOk,ordinary,startState,show ¬ Fork.fusaka < .paris by decide]
    generalize hr : runFrameWith (M := Except EvmError) (fork := .fusaka) (Meter := Nat) _ _ _ _ _ _ _ = result
    have eq : Subtype.val <$> result = .ok f := by rw [← hr]; exact run
    cases result with
    | error => cases eq
    | ok g => cases eq; rfl

theorem drive_runs {n : Nat} {e z : Frame} (ok : drive n e = some z) :
    ∀ b h, execute b e h = .ok z := by
  induction n generalizing e z with
  | zero => cases ok
  | succ n ih =>
    intro b h
    unfold execute runFrame
    rw [drive] at ok
    split at ok
    case isFalse stop =>
      cases ok
      rw [runFrameWith.eq_1,dite_eq_right stop]
      rfl
    rename_i live
    rw [runFrameWith.eq_1,dite_eq_left live]
    split at ok
    · rename_i f hs
      split
      · rename_i he; rw [hs] at he; cases he
      · rename_i he; rw [hs] at he; cases he; exact ih ok _ _
      · rename_i he; rw [hs] at he; cases he
    · rename_i c msg resume hs
      split at ok
      case isFalse => cases ok
      rename_i plain
      split at ok
      case h_2 => cases ok
      rename_i f hf
      split at ok
      case h_2 => cases ok
      rename_i g hg
      split
      · rename_i he; rw [hs] at he; cases he
      · rename_i he; rw [hs] at he; cases he
      · rename_i he
        rw [hs] at he; cases he
        have lt := Nat.lt_of_lt_of_le (step_decreases _ live hs).1 h
        have body := child_run plain.1 plain.2.1 plain.2.2 (ih hf) b lt
        cases hc : children b c msg lt with
        | error => rw [hc] at body; cases body
        | ok child =>
          obtain ⟨child,held⟩ := child
          rw [hc] at body
          have eq : child = rollbackOnError c.state f := Except.ok.inj body
          subst eq
          simp only [hc,bindOk]
          split
          · rename_i he; rw [hg] at he; cases he
          · rename_i he; rw [hg] at he; cases he; exact ih ok _ _
    · cases ok

def callee := toAddressMasked 512
def calleeHash := U256.toBeBytes 1
def calleeCode : ByteArray := ⟨#[0x60,7,0x5f,0x5f,0xa1,0x5f,0x5f,0xf3]⟩

/-- LOG0, a CALL of 512, LOG1 of the status, RETURN. The callee emits
    LOG1 with topic 7. -/
def code : List Nat :=
  [0x5f,0x5f,0xa0,0x5f,0x5f,0x5f,0x5f,0x5f,0x61,2,0,0x61,0xff,0xff,0xf1,
   0x5f,0x5f,0xa1,0x5f,0x5f,0xf3]
def msg : Msg := {StoreExample.msg with
  code := ⟨#[0x5f,0x5f,0xa0,0x5f,0x5f,0x5f,0x5f,0x5f,0x61,2,0,0x61,0xff,0xff,0xf1,
    0x5f,0x5f,0xa1,0x5f,0x5f,0xf3]⟩}
def tx : TransactionState := {StoreExample.tx with
  accountWrites := (∅ : Std.ExtTreeMap Address (Option Account)).insert callee
    (some ⟨1,0,calleeHash⟩)
  codeWrites := (∅ : Std.ExtTreeMap Hash32 ByteArray).insert calleeHash calleeCode}
def root := start msg tx .empty 30000
def z : Frame := (drive 32 root).getD root

private theorem halted : (drive 32 root).isSome = true := by decide +kernel

private theorem got {α : Type} {o : Option α} {d : α} (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o <;> first | rfl | cases h

theorem runs : RunsFrame root z := ⟨30000,Nat.le_refl _,drive_runs (got halted) _ _⟩

/-- EthLib keeps three logs in order. The one in the middle is the callee's. -/
theorem emitters : z.error = none ∧
    z.substate.logs.toList.map (fun l => (l.address,l.topics)) =
      [(addr,[]),(callee,[U256.toBeBytes 7]),(addr,[U256.toBeBytes 1])] := by
  decide +kernel

def first : Tarn.Tx.Log := ⟨[],[]⟩
def second (status : Nat) : Tarn.Tx.Log := ⟨[status],[]⟩
def cd : TxCall := ⟨inputOf msg,256,false,256,context msg⟩

/-- The source. What it emits after the call follows its own logs from
    a reentrant call. -/
def tree : Run := .ask (.call 512 0 65535 []) (pre.emit first) fun
  | .ok _ st added => .pure [] (((pre.emit first).afterCall st added).emit (second 1))
  | .failed _ => .pure [] ((pre.emit first).emit (second 0))

theorem model : Runs cd pre code tree := by
  refine ⟨16,_,rfl,fun a => ?_⟩
  cases a <;> exact ⟨16,rfl⟩

/-- Where `tree` ends if the call succeeds and adds no log of this account. -/
def post : Own := (pre.emit first).emit (second 1)

theorem answered : ∃ k, tree = .ask (.call 512 0 65535 []) (pre.emit first) k ∧
    k (.ok [] pre.store []) = .pure [] post := ⟨_,rfl,rfl⟩

private theorem logs : post.logs.map (emitted addr) = (own addr z.substate).map observed := by
  decide +kernel
kernel_rfl slots : ∀ k : U256,
  post.slot k.toNat % W = (z.state.getStorage addr (U256.toBeBytes k)).toNat
kernel_rfl temps : ∀ k : U256,
  post.temp k.toNat % W = (z.state.getTransientStorage addr (U256.toBeBytes k)).toNat
kernel_rfl balance : post.store.balance = (z.state.getAccount addr).balance.toNat

/-- The callee's log does not break the relation. -/
theorem world : World addr post z.state z.substate := ⟨slots,temps,balance,logs⟩

/-- Every own log is compared, before and after the call. -/
theorem missing_refused :
    ¬ World addr (pre.emit first) z.state z.substate ∧
    ¬ World addr (pre.emit (second 1)) z.state z.substate := by
  constructor <;> exact fun h => absurd (h.logs.trans logs.symm) (by decide)

/-- The callee's log cannot pass for one of this account. -/
theorem foreign_refused :
    ¬ World addr (((pre.emit first).emit ⟨[7],[]⟩).emit (second 1)) z.state z.substate :=
  fun h => absurd (h.logs.trans logs.symm) (by decide)

end Osaka.Tx.LogExample
