/- The closed calls of ecrecover. A code whose label pass succeeds makes no
   closed call but to address 1, so for it `Matches` and `Discipline` follow
   from what is said here of the chain and of the frame.

   - `Signs`: the chain function answers ecrecover as EthLib computes it. It
     holds of `ethChain` by definition. A bad signature is a call that
     succeeds and returns no bytes, in EthLib and in the model.
   - `Native`: at each closed call account 1 has no delegation, and the
     transaction maps address 1 to itself. A simulation may do otherwise.
   - `Served`: each closed call starts its callee, and the callee succeeds.
     It fails where the call is too deep or the callee gets less than the
     3000 gas of ecrecover. The model knows neither, so only a theorem about
     all ends of a frame asks for this (`served_or`). -/
import Bridge.Labels

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State
open EthLib.Execution.Evm.Precompiles (Ecrecover.compute Ecrecover.ecrecover)
open Tarn hiding Address U256 Bytes32
open Walk

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

/-- The address of ecrecover. -/
def signer : Address := toAddressMasked 1

theorem signer_number : signer.toU256.toNat = 1 := by decide +kernel

def Signs (ch : Chain) : Prop := ch.precompile .ecRecover = ethChain.precompile .ecRecover

theorem signs_eth : Signs ethChain := rfl

-- A signature of zeros is a bad one, and its answer has no bytes.
example : ethChain.precompile .ecRecover [] = some [] := by decide +kernel

structure Native (root result : Evm fork Meter) : Prop where
  map : root.message.txEnv.precompiles signer = some signer
  bare : ∀ ⦃e⦄, Visit root result e result → e.running = true → Sealed e →
    ∀ code, codeOf e.state signer = .ok code → delegatedAddress code = none

def Served (root result : Evm fork Meter) : Prop :=
  ∀ ⦃e⦄, Visit root result e result → e.running = true → Sealed e →
    (∀ f, callStep .staticcall e = .ok (.next f) → f.running = false) ∧
    ∀ ⦃c msg k child⦄, callStep .staticcall e = .ok (.child c msg k) → ChildRun c msg child → child.error = none

variable {e c child f root z : Evm fork Meter} {msg : Message fork} {k : Resume fork Meter}

private theorem call_step (shut : Sealed e) : EthLib.Execution.Evm.step fork e = callStep .staticcall e := by
  obtain ⟨op,tr,eq⟩ := decode_eq e shut.1
  cases op <;> cases tr
  simp only [dispatch,instruction,messageInstruction,returnOpStep,callInstruction,callInstructionFor,
    Late.byzantium,ite_true] at eq
  exact eq

private theorem call_stops (live : e.running = true) (hc : callStep .staticcall e = .ok (.next f))
    (off : f.running = false) : f.error ≠ none := by
  rcases call_cases hc with ⟨_,eq,_,_,bad⟩ | ⟨_,_,eq,why,_⟩ | ⟨_,_,_,_,eq,_⟩ <;> cases eq
  · exact bad
  · have hc := why.after
    simp only [core,Prod.mk.injEq] at hc
    rw [hc.2.2.2.1,live] at off; cases off

/-- A closed call of address 1 is a message to the precompile. -/
theorem native_call (map : e.message.txEnv.precompiles signer = some signer)
    (bare : ∀ code, codeOf e.state signer = .ok code → delegatedAddress code = none)
    (one : e.stack.val[1]?.map BitVec.toNat = some 1) (hc : callStep .staticcall e = .ok (.child c msg k)) :
    precompileAddress fork msg = some 1 ∧ msg.disablePrecompiles = false := by
  rcases call_cases hc with ⟨_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨c,msg,k,o,eq,l⟩ <;> cases eq
  have addr : o.addr = 1 := by
    rw [l.stack] at one
    exact BitVec.eq_of_toNat_eq (Option.some.inj one)
  obtain ⟨code,has,way⟩ := l.loads
  rw [addr] at has way
  rcases way with ⟨at_,_,on⟩ | ⟨d,to_,_⟩
  · refine ⟨?_,on⟩
    unfold precompileAddress
    rw [at_,l.around.2]
    change (match e.message.txEnv.precompiles signer with | some a => _ | none => _) = _
    rw [map]
    dsimp only
    rw [signer_number]
    exact ite_eq_left (decide_eq_true (Nat.zero_le _))
  · rw [bare code ((same_code l.held.state _).symm.trans has)] at to_
    cases to_

/-- ecrecover ran: the chain function gives its output, also where it has no
    bytes. -/
theorem signer_target {ch : Chain} {a : Args} (signs : Signs ch)
    (map : e.message.txEnv.precompiles signer = some signer)
    (bare : ∀ code, codeOf e.state signer = .ok code → delegatedAddress code = none)
    (one : e.stack.val[1]?.map BitVec.toNat = some 1) (hc : callStep .staticcall e = .ok (.child c msg k))
    (p : Prepared e c msg k a) (body : ChildRun c msg child) (good : child.error = none) : Target ch a c msg := by
  obtain ⟨at_,on⟩ := native_call map bare one hc
  have addr : a.addr.toNat = 1 := by rw [p.stack] at one; exact Option.some.inj one
  unfold Target
  rw [addr]
  refine ⟨at_,on,?_⟩
  have ran : Precompiles.run fork 1 msg.data (GasMeter.gasLeft (initial c msg).gas) =
      some ((Ecrecover.ecrecover msg.data (GasMeter.gasLeft (initial c msg).gas)).mapError .ecrecover) := by
    unfold Precompiles.run
    rw [show Precompiles.isPrecompile fork 1 = true from decide_eq_true (Nat.zero_le _)]
    rfl
  cases run : runPrecompile fork 1 (initial c msg) with
  | none =>
    unfold runPrecompile at run
    rw [show (initial c msg).message.data = msg.data from rfl,ran] at run
    split at run
    · exact nomatch ‹some _ = none›
    · cases run
    · split at run <;> cases run
  | some t =>
    refine ⟨t,rfl,?_⟩
    have err := (precompile_result body (by rw [p.target]; rfl) p.zero at_ on run).1
    rw [good] at err
    rcases runPrecompile_eq_some_iff.mp run with ⟨_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨out,gas,h,_,rfl⟩
    · cases err
    · cases err
    · rw [show (initial c msg).message.data = msg.data from rfl,ran] at h
      have out : out = Ecrecover.compute msg.data := by
        cases eq : Ecrecover.ecrecover msg.data (GasMeter.gasLeft (initial c msg).gas) with
        | error => rw [eq] at h; exact nomatch Option.some.inj h
        | ok v =>
          rw [eq] at h
          have h : v = out := Except.ok.inj (Option.some.inj h)
          unfold Ecrecover.ecrecover at eq
          split at eq
          · exact nomatch eq
          · exact h.symm.trans (Except.ok.inj eq).symm
      rw [signs]
      dsimp only
      rw [out]
      have rt : (⟨((bytes msg.data).map Nat.toUInt8).toArray⟩ : ByteArray) = msg.data := by
        simp [bytes,List.map_map,Function.comp_def,Nat.toUInt8]
      simp only [ethChain,rt]
      rfl

/-- EthLib runs a message in one way. -/
private theorem child_same {x y : Evm fork Meter} (h : ChildRun c msg x) (g : ChildRun c msg y) : x = y := by
  obtain ⟨_,_,h⟩ := h
  obtain ⟨_,_,g⟩ := g
  exact Except.ok.inj (h.symm.trans g)

/-! ### Along the run of a frame

A pass without `calls` has taken no closed call. So the premises about them
are asked for only where `calls` is true. -/

variable {t : Labels} {copies makes calls : Bool} {front tail : List Nat}

private theorem runs_on (run : RunsFrame root z) (vis : Visit root z e z) : RunsFrame e z := by
  cases vis with
  | start => exact run
  | next _ _ _ tail | resume _ _ _ _ _ tail => exact tail
  | enter _ _ _ _ _ _ loop => exact loop

/-- Every frame that the run visits is one of the code itself, with a label.
    None is entered by a closed call. -/
theorem labelled (read : flowCode t copies front makes calls = true) (first : Labelled t copies makes calls front tail false root)
    (native : calls = true → Native root z) {y : Evm fork Meter} (vis : Visit root z e y) (live : e.running = true) :
    y = z ∧ e.message = root.message ∧ Labelled t copies makes calls front tail false e := by
  induction vis with
  | start => exact ⟨rfl,rfl,first⟩
  | next here running hs _ ih =>
    obtain ⟨eq,msg,lab⟩ := ih running
    have reach : Reach _ _ := .next running hs .refl
    exact ⟨eq,(reach.keeps (b := signer)).1.trans msg,(lab.next read running hs (.inl rfl) live).1⟩
  | resume here running hs body back _ ih =>
    obtain ⟨eq,msg,lab⟩ := ih running
    have reach : Reach _ _ := .child running hs body back .refl
    exact ⟨eq,(reach.keeps (b := signer)).1.trans msg,
      (lab.next read running hs (.inr ⟨_,_,_,_,rfl,back⟩) live).1⟩
  | enter here running shut hs body ordinary _ _ _ ih =>
    obtain ⟨rfl,msg,lab⟩ := ih running
    rw [call_step shut] at hs
    obtain ⟨on,_,one⟩ := lab.closed shut
    have := (native_call (msg ▸ (native on).map) ((native on).bare here running shut) one hs).1
    rw [ordinary] at this; cases this

/-- The first frame of a message to such a code. -/
theorem labelled_start {s : TransactionState} {u : Substate} {g : Nat} (same : bytes msg.code = front ++ tail)
    (read : flowCode t copies front makes calls = true) :
    Labelled t copies makes calls front tail false (start (Meter := Meter) msg s u g) :=
  ⟨rfl,same,_,_,read,List.mem_singleton_self _,trivial⟩

section
variable (read : flowCode t copies front makes calls = true) (first : Labelled t copies makes calls front tail false root)
  (native : calls = true → Native root z)
include read first native

/-- Behind a closed call that answered zero the frame does not succeed. -/
theorem label_discipline : Discipline root z := by
  intro e y f vis live shut after run zero
  obtain ⟨rfl,_,lab⟩ := labelled read first native vis live
  have ends {r} (hs : EthLib.Execution.Evm.step fork e = .ok r)
      (from_ : r = .next f ∨ ∃ c msg k child, r = .child c msg k ∧ k child = .ok f) (on : f.running = true) :=
    (((lab.next read live hs from_ on).2 shut zero).reverts (root := root) read on run).1
  cases on : f.running with
  | true =>
    cases after with
    | direct hs => exact ends ((call_step shut).trans hs) (.inl rfl) on
    | resumed hs _ back => exact ends ((call_step shut).trans hs) (.inr ⟨_,_,_,_,rfl,back⟩) on
  | false =>
    rw [stopped run on]
    cases after with
    | direct hs =>
      exact call_stops live hs on
    | resumed hs _ back =>
      obtain ⟨_,hp,_⟩ := lab.byte
      obtain ⟨_,_,_,backs⟩ := strides live ((call_step shut).trans hs) hp
      rw [(backs _ _ _ _ _ rfl back).1] at on; cases on

theorem label_matches {ch : Chain} {mode : Bool} (signs : calls = true → Signs ch)
    (blank : copies = true → ∀ a, ch.codeAt a = []) (served : mode = true → calls = true → Served root z) :
    Matches ch root z mode := by
  intro e vis live _
  obtain ⟨_,same,lab⟩ := labelled read first native vis live
  refine ⟨fun _ _ _ dec => ?_,fun shut c msg k child a hc p body good => ?_⟩
  · have none := blank (lab.copy_ok dec)
    cases top : e.stack.val.head? with
    | some x => exact .inl ⟨x,top,none _⟩
    | none => exact .inr fun _ _ some => absurd (top.symm.trans some) nofun
  · obtain ⟨on,_,one⟩ := lab.closed shut
    have map := same ▸ (native on).map
    have bare := (native on).bare vis live shut
    refine ⟨signer_target (signs on) map bare one hc p body ?_,fun _ ordinary => ?_⟩
    · exact good.elim (fun exact_ => (served exact_ on vis live shut).2 hc body) id
    · rw [(native_call map bare one hc).1] at ordinary; cases ordinary

theorem label_small (none : makes = false) : SmallInit root z :=
  fun _ _ vis live at_ => by
    have := (labelled read first native vis live).2.2.make_ok at_
    rw [none] at this; cases this

/-- Where every closed call is served, `Fuelled` is all of `Funded`. -/
theorem label_funded (paid : Fuelled root z) (served : calls = true → Served root z) : Funded root z := by
  refine ⟨fun e y vis live => ?_,fun _ _ vis live at_ hs => (paid vis live).2.2 _ at_ hs⟩
  obtain ⟨rfl,_,lab⟩ := labelled read first native vis live
  refine ⟨(paid vis live).1,(paid vis live).2.1,fun shut f hc => ?_⟩
  exact call_stops live hc ((served (lab.closed shut).1 vis live shut).1 f hc) ((paid vis live).2.2 f (.inr shut.1) ((call_step shut).trans hc))

/-- The third end of a frame whose gas lasts: some closed call was not
    served, and the frame reverts without data. -/
theorem served_or (run : RunsFrame root z) (paid : Fuelled root z) : Served root z ∨ SameOutcome (.reverts []) z := by
  refine Classical.byCases (p := SameOutcome (.reverts []) z) .inr fun other => .inl ?_
  intro e vis live shut
  obtain ⟨_,_,lab⟩ := labelled read first native vis live
  have tail := runs_on run vis
  have dooms {f : Evm fork Meter} {r} (hs : EthLib.Execution.Evm.step fork e = .ok r)
      (from_ : r = .next f ∨ ∃ c msg k child, r = .child c msg k ∧ k child = .ok f)
      (on : f.running = true) (zero : f.stack.val.head? = some 0) (vis : Visit root z f z) (run : RunsFrame f z) :
      False :=
    other ((((lab.next read live hs from_ on).2 shut zero).reverts (root := root) read on run).2 paid vis)
  refine ⟨fun f hc => ?_,fun c msg k child hc body => ?_⟩
  · have hs := (call_step shut).trans hc
    cases on : f.running with
    | false => rfl
    | true =>
      rcases direct_call hc with ⟨off,_⟩ | zero
      · rw [on] at off; cases off
      cases unroll tail live with
      | error bad | child bad | resumeError bad => rw [hs] at bad; cases bad
      | next hs' run =>
        cases hs.symm.trans hs'
        exact (dooms hs (.inl rfl) on zero (.next vis live hs run) run).elim
  · have hs := (call_step shut).trans hc
    refine Classical.byContradiction fun bad => ?_
    cases unroll tail live with
    | error bad | next bad => rw [hs] at bad; cases bad
    | resumeError hs' body' back => exact (paid vis live).2.1 hs' body' back
    | @child _ _ _ _ f hs' body' back run =>
      cases hs.symm.trans hs'
      cases child_same body body'
      obtain ⟨a,p⟩ := prepare hc
      have on : f.running = true := by
        obtain ⟨_,hp,_⟩ := lab.byte
        obtain ⟨_,_,_,backs⟩ := strides live hs hp
        exact (backs _ _ _ _ _ rfl back).1
      exact dooms hs (.inr ⟨_,_,_,_,rfl,back⟩) on (failed_resume p back bad)
        (.resume vis live hs body back run) run
end

end Osaka.Tx
