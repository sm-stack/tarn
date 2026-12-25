/- The premises about closed calls are not empty: at Osaka and at Glamsterdam
   one frame that makes a closed call of ecrecover, with `Native` and `Served`
   of the run that EthLib gives it, to its end. The signature is of zeros and
   so a bad one: the call answers status one and no bytes.

   The kernel evaluates each step of the frame, one at a time, and the
   precompile. It does not evaluate the loop of EthLib. What follows from the
   steps is proved once, for any fork. -/
import Bridge.Recover

namespace Osaka.Tx.RecoverExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open Tarn hiding Address U256 Bytes32

/-- Four zeros, address 1, the gas `W - 1`, STATICCALL. A status of zero goes
    on to REVERT without data and any other to STOP. -/
def code : List Nat := [0x5f,0x5f,0x5f,0x5f,0x60,1,0x5f,0x19,0xfa,0x60,15,0x57,0x5f,0x5f,0xfd,0x5b,0x00]

/-- The one JUMPDEST, at 15. -/
def labels : Labels :=
  .node none (.node none (.node none (.node none (.node (some [([],false)]) .nil .nil) .nil) .nil) .nil) .nil

example : flowCode labels false code (makes := false) = true := by decide +kernel

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

private def blockEnv : BlockEnvironment fork where
  chainId := 1
  coinbase := toAddressMasked 0
  number := 0
  gasLimit := 0
  timestamp := 0
  difficulty := 0
  blockHashes := []
  baseFeePerGas _ := 0
  prevRandao _ := U256.toBeBytes 0
  excessBlobGas _ := 0
  parentBeaconBlockRoot _ := U256.toBeBytes 0
  slotNumber _ := 0

def msg : Message fork where
  blockEnv := blockEnv
  txEnv := {origin := toAddressMasked 0, gasPrice := 0, blobVersionedHashes := fun _ => []}
  caller := toAddressMasked 0
  target := some (toAddressMasked 2)
  currentTarget := toAddressMasked 2
  gas := 100000
  value := 0
  data := .empty
  codeAddress := some (toAddressMasked 2)
  code := ⟨(code.map Nat.toUInt8).toArray⟩
  depth := 0
  shouldTransferValue := true
  isStatic := false
  disablePrecompiles := false

def state : TransactionState := .ofBlock ⟨⟨∅,∅,∅⟩,∅,∅,∅,∅⟩

def first : Evm fork Meter := start msg state .empty 100000

theorem precompile_child {b : Nat} {c t : Evm fork Meter} {m : Message fork} (h : m.gas < b) (target : m.target.isSome = true)
    (value : m.value = 0) (at_ : precompileAddress fork m = some 1) (on : m.disablePrecompiles = false)
    (run : runPrecompile fork 1 (initial c m) = some t) :
    Subtype.val <$> children b c m h = .ok (rollbackOnError c.state t) := by
  unfold children
  cases ht : m.target with
  | none => simp [ht] at target
  | some a =>
    simp only [processMessage]
    rw [processMessageWith.eq_1]
    simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Pure.pure, Except.pure,
      bindOk, at_, startState, Late.merged, on, Bool.false_eq_true]
    split
    · rename_i after he
      simp only [value, not_true_eq_false, and_false, ↓reduceIte] at he
      cases (show runPrecompile fork 1 (initial c m) = some after from he).symm.trans run
      rfl
    · rename_i he
      simp only [value, not_true_eq_false, and_false, ↓reduceIte] at he
      cases (show runPrecompile fork 1 (initial c m) = none from he).symm.trans run

/-- `m` is a call of ecrecover. -/
private abbrev Asks (m : Message fork) : Prop :=
  m.gas < 100000 ∧ m.target.isSome = true ∧ m.value = 0 ∧ precompileAddress fork m = some 1 ∧
    m.disablePrecompiles = false

/-- The next frame, by a step or by a call of ecrecover. -/
private def turn (e : Evm fork Meter) : Option (Evm fork Meter) :=
  match EthLib.Execution.Evm.step fork e with
  | .ok (.next f) => some f
  | .ok (.child c m k) =>
    if Asks m then
      (runPrecompile fork 1 (initial c m)).bind fun t => (k (rollbackOnError c.state t)).toOption
    else none
  | .error _ => none

/-- The frame after `n` turns from `root`. One that has ended stays. -/
private def go (root : Evm fork Meter) : Nat → Option (Evm fork Meter)
  | 0 => some root
  | n+1 => (go root n).bind fun e => if e.running then turn e else some e

/-- At a closed call: there is no account 1, and the callee starts and
    succeeds. -/
private def served (e : Evm fork Meter) : Bool :=
  !decide (decode (Tarn.drop e.pc (bytes e.code)) = some (.staticcall,1)) ||
  ((e.state.getAccountOptional signer).isNone &&
    match callStep .staticcall e with
    | .ok (.child c m _) => decide (Asks m) && (runPrecompile fork 1 (initial c m)).any (·.error.isNone)
    | _ => false)

/-- What the kernel decides of each fork: twelve turns end the frame, the
    seventh gets to its closed call, and all that it asks is served. -/
private structure Steps (root : Evm fork Meter) : Prop where
  all : ∀ n : Fin 13, (go root n.val).any (fun e => served e && (e.running == Nat.blt n.val 12)) = true
  calls : (go root 7).any (fun e => e.running &&
    decide (decode (Tarn.drop e.pc (bytes e.code)) = some (.staticcall,1)) &&
    decide (e.stack.val.head?.map BitVec.toNat = some (W - 1))) = true

private theorem no_code {t : TransactionState} (none : (t.getAccountOptional signer).isNone = true) :
    codeOf t signer = .ok .empty := by
  unfold codeOf
  rw [show t.getAccount signer = EMPTY_ACCOUNT by
    unfold TransactionState.getAccount; rw [Option.isNone_iff_eq_none.mp none]; rfl]
  exact ite_eq_left rfl

private theorem turned {e f g : Evm fork Meter} (h : turn e = some f)
    (next : EthLib.Execution.Evm.step fork e = .ok (.next g) ∨ ∃ c m k x,
      EthLib.Execution.Evm.step fork e = .ok (.child c m k) ∧ ChildRun c m x ∧ k x = .ok g) : g = f := by
  unfold turn at h
  rcases next with hs | ⟨c,m,k,x,hs,body,back⟩ <;> rw [hs] at h <;> dsimp only at h
  · exact Option.some.inj h
  · split at h
    case isFalse => cases h
    rename_i ok
    obtain ⟨t,run,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,body⟩ := body
    cases body.symm.trans (precompile_child _ ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 run)
    rw [back] at h
    exact Option.some.inj h

section
variable {root : Evm fork Meter} (steps : Steps root)
include steps

private theorem at_go {n : Nat} (lt : n < 13) : ∃ e, go root n = some e ∧ served e = true ∧ (e.running = true ↔ n < 12) := by
  have h := steps.all ⟨n,lt⟩
  dsimp only at h
  cases at_ : go root n with
  | none => rw [at_] at h; cases h
  | some e =>
    rw [at_] at h
    obtain ⟨ok,live⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨e,rfl,ok,?_⟩
    rw [eq_of_beq live]
    exact iff_of_eq Nat.blt_eq

private theorem at_last {n : Nat} (le : 12 ≤ n) : go root n = go root 12 := by
  induction n with
  | zero => cases le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le le with lt | eq
    · obtain ⟨e,h,_,live⟩ := at_go steps (show 12 < 13 by decide)
      have same := (ih (Nat.le_of_lt_succ lt)).trans h
      rw [go,same,h]
      cases on : e.running with
      | false => simp only [Option.bind_some,on]; rfl
      | true => exact absurd (live.mp on) (by decide)
    · rw [← eq]

private theorem go_on {n : Nat} {e f : Evm fork Meter} (h : go root n = some e) (live : e.running = true)
    (next : EthLib.Execution.Evm.step fork e = .ok (.next f) ∨ ∃ c m k x,
      EthLib.Execution.Evm.step fork e = .ok (.child c m k) ∧ ChildRun c m x ∧ k x = .ok f) :
    n < 12 ∧ go root (n+1) = some f := by
  have lt : n < 12 := by
    refine Decidable.byContradiction fun out => ?_
    obtain ⟨g,hg,_,stop⟩ := at_go steps (show 12 < 13 by decide)
    cases (at_last steps (Nat.le_of_not_lt out)).symm.trans h |>.symm.trans hg
    exact absurd (stop.mp live) (by decide)
  refine ⟨lt,?_⟩
  obtain ⟨g,hg,_⟩ := at_go steps (show n+1 < 13 by omega)
  have eq := hg
  rw [go,h] at eq
  simp only [Option.bind_some,live,ite_true] at eq
  rw [hg,turned eq next]

/-- The run from `root` passes the frames of `go` and no other. -/
private theorem visited {e y z : Evm fork Meter} (vis : Visit root z e y) : ∃ n, go root n = some e := by
  induction vis with
  | start => exact ⟨0,rfl⟩
  | next _ live hs _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,(go_on steps h live (.inl hs)).2⟩
  | resume _ live hs body back _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,(go_on steps h live (.inr ⟨_,_,_,_,hs,body,back⟩)).2⟩
  | @enter e _ c m k _ _ _ live _ hs _ ordinary _ _ _ ih =>
    obtain ⟨n,h⟩ := ih
    have lt : n < 12 := by
      refine Decidable.byContradiction fun out => ?_
      obtain ⟨g,hg,_,stop⟩ := at_go steps (show 12 < 13 by decide)
      cases ((at_last steps (Nat.le_of_not_lt out)).symm.trans h).symm.trans hg
      exact absurd (stop.mp live) (by decide)
    obtain ⟨g,hg,_⟩ := at_go steps (show n+1 < 13 by omega)
    rw [go,h] at hg
    simp only [Option.bind_some,live,ite_true] at hg
    unfold turn at hg
    rw [hs] at hg
    dsimp only at hg
    split at hg
    · rename_i ok
      exact absurd ok.2.2.2.1 (by rw [ordinary]; exact nofun)
    · cases hg

/-- EthLib runs the frame to its end. -/
private theorem finishes (k : Nat) : ∀ {n : Nat} {e : Evm fork Meter}, n + k = 12 → go root n = some e →
    ∀ h, ∃ z, execute 100000 e h = .ok z := by
  induction k with
  | zero =>
    intro n e eq at_ h
    obtain ⟨g,hg,_,live⟩ := at_go steps (show n < 13 by omega)
    cases at_.symm.trans hg
    have off : ¬ e.running = true := fun on => absurd (live.mp on) (by omega)
    unfold execute runFrame
    rw [runFrameWith.eq_1,dite_eq_right off]
    exact ⟨_,rfl⟩
  | succ k ih =>
    intro n e eq at_ h
    obtain ⟨g,hg,_,live⟩ := at_go steps (show n < 13 by omega)
    cases at_.symm.trans hg
    have on : e.running = true := live.mpr (by omega)
    obtain ⟨f,hf,_⟩ := at_go steps (show n+1 < 13 by omega)
    have turns := hf
    rw [go,at_] at turns
    simp only [Option.bind_some,on,ite_true] at turns
    unfold turn at turns
    unfold execute runFrame
    rw [runFrameWith.eq_1,dite_eq_left on]
    split
    · rename_i hs; rw [hs] at turns; cases turns
    · rename_i f' hs
      rw [hs] at turns
      cases Option.some.inj turns
      exact ih (show n+1+k = 12 by omega) hf _
    · rename_i c m k hs
      rw [hs] at turns
      dsimp only at turns
      split at turns
      case isFalse => cases turns
      rename_i ok
      obtain ⟨t,run,turns⟩ := Option.bind_eq_some_iff.mp turns
      have child := precompile_child ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 run
      cases hc : children 100000 c m ok.1 with
      | error => rw [hc] at child; cases child
      | ok x =>
        rw [hc] at child
        have same : x.val = rollbackOnError c.state t := Except.ok.inj child
        rw [← same] at turns
        simp only [hc,bindOk,Pure.pure,Except.pure]
        split
        · rename_i bad; rw [bad] at turns; cases turns
        · rename_i f' back
          rw [back] at turns
          cases Option.some.inj turns
          exact ih (show n+1+_ = 12 by omega) hf _

/-- Each of these frames is one that the run visits. -/
private theorem visits {z : Evm fork Meter} (run : RunsFrame root z) (n : Nat) (le : n ≤ 12) :
    ∃ e, go root n = some e ∧ Visit root z e z ∧ RunsFrame e z := by
  induction n with
  | zero => exact ⟨root,rfl,.start,run⟩
  | succ n ih =>
    obtain ⟨e,h,vis,run⟩ := ih (Nat.le_of_succ_le le)
    obtain ⟨g,hg,_,live⟩ := at_go steps (show n < 13 by omega)
    cases h.symm.trans hg
    have on := live.mpr le
    cases unroll run on with
    | next hs tail => exact ⟨_,(go_on steps h on (.inl hs)).2,.next vis on hs tail,tail⟩
    | child hs body back tail =>
      exact ⟨_,(go_on steps h on (.inr ⟨_,_,_,_,hs,body,back⟩)).2,.resume vis on hs body back tail,tail⟩
    | error hs =>
      obtain ⟨f,hf,_⟩ := at_go steps (show n+1 < 13 by omega)
      rw [go,h] at hf
      simp only [Option.bind_some,on,ite_true] at hf
      unfold turn at hf
      rw [hs] at hf; cases hf
    | resumeError hs body back =>
      obtain ⟨f,hf,_⟩ := at_go steps (show n+1 < 13 by omega)
      rw [go,h] at hf
      simp only [Option.bind_some,on,ite_true] at hf
      unfold turn at hf
      rw [hs] at hf
      dsimp only at hf
      split at hf
      case isFalse => cases hf
      rename_i ok
      obtain ⟨t,ran,hf⟩ := Option.bind_eq_some_iff.mp hf
      obtain ⟨_,_,body⟩ := body
      cases body.symm.trans (precompile_child _ ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 ran)
      rw [back] at hf; cases hf

/-- The run ends, it makes a closed call, and both premises hold of it. -/
private theorem hold (held : GasMeter.gasHeld root.gas ≤ 100000)
    (map : root.message.txEnv.precompiles signer = some signer) : ∃ z, RunsFrame root z ∧
    (∃ e, Visit root z e z ∧ e.running = true ∧ Sealed e) ∧ Native root z ∧ Served root z := by
  obtain ⟨z,run⟩ := finishes steps 12 rfl rfl held
  have run : RunsFrame root z := ⟨_,_,run⟩
  have check {e : Evm fork Meter} (vis : Visit root z e z) (shut : Sealed e) :
      (e.state.getAccountOptional signer).isNone = true ∧
      (match callStep .staticcall e with
        | .ok (.child c m _) => decide (Asks m) && (runPrecompile fork 1 (initial c m)).any (·.error.isNone)
        | _ => false) = true := by
    obtain ⟨n,h⟩ := visited steps vis
    have ok : served e = true := by
      by_cases lt : n < 13
      · obtain ⟨g,hg,ok,_⟩ := at_go steps lt
        cases h.symm.trans hg; exact ok
      · obtain ⟨g,hg,ok,_⟩ := at_go steps (show 12 < 13 by decide)
        cases ((at_last steps (show 12 ≤ n by omega)).symm.trans h).symm.trans hg; exact ok
    unfold served at ok
    rw [show decide (decode (Tarn.drop e.pc (bytes e.code)) = some (.staticcall,1)) = true from
      decide_eq_true shut.1] at ok
    exact Bool.and_eq_true_iff.mp ok
  refine ⟨z,run,?_,⟨map,?_⟩,?_⟩
  · obtain ⟨e,h,vis,_⟩ := visits steps run 7 (by decide)
    have ok := steps.calls
    rw [h] at ok
    obtain ⟨ok,gas⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨on,at_⟩ := Bool.and_eq_true_iff.mp ok
    have at_ := of_decide_eq_true at_
    exact ⟨e,vis,on,at_,of_decide_eq_true gas⟩
  · intro e vis live shut b has
    cases (no_code (check vis shut).1).symm.trans has
    decide +kernel
  · intro e vis live shut
    have ok := (check vis shut).2
    refine ⟨fun f hc => (by rw [hc] at ok; cases ok),fun c m k child hc body => ?_⟩
    rw [hc] at ok
    obtain ⟨asks,ok⟩ := Bool.and_eq_true_iff.mp ok
    have asks := of_decide_eq_true asks
    cases ran : runPrecompile fork 1 (initial c m) with
    | none => rw [ran] at ok; cases ok
    | some t =>
      rw [ran] at ok
      obtain ⟨_,_,body⟩ := body
      cases body.symm.trans (precompile_child _ asks.2.1 asks.2.2.1 asks.2.2.2.1 asks.2.2.2.2 ran)
      have good : t.error = none := Option.isNone_iff_eq_none.mp ok
      unfold rollbackOnError
      split
      · exact good
      · exact good
end

set_option maxRecDepth 100000 in
private theorem osaka : Steps (first (fork := .fusaka) (Meter := Nat)) :=
  ⟨by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 100000 in
private theorem glamsterdam : Steps (first (fork := .glamsterdam) (Meter := StateGasMeter)) :=
  ⟨by decide +kernel,by decide +kernel⟩

/-- What the theorems of code that calls ecrecover ask of a run, here of the
    one that EthLib gives the frame. The label pass takes its code. -/
def Holds (root : Evm fork Meter) : Prop :=
  bytes root.code = code ∧ flowCode labels false code (makes := false) = true ∧ ∃ z, RunsFrame root z ∧
    (∃ e, Visit root z e z ∧ e.running = true ∧ Sealed e) ∧ Native root z ∧ Served root z

theorem premises_hold : Holds (first (fork := .fusaka)) :=
  ⟨by decide +kernel,by decide +kernel,hold osaka (start_held ..) rfl⟩

theorem premises_hold_glamsterdam : Holds (first (fork := .glamsterdam)) :=
  ⟨by decide +kernel,by decide +kernel,hold glamsterdam (start_held ..) rfl⟩

end Osaka.Tx.RecoverExample
