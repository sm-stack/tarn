/- A stock run is a run of the unified machine, with the account as it was.
   The checkers of Check.lean prove runs of Evm.lean, and their results come
   over here. A closed call computes the same in both. The one stock rule
   that the machine does not follow is EXTCODECOPY of an account whose code
   the chain does not know, so a whole run has to be `Served`. -/
import Tarn.Tx.Run
import Tarn.Tx.Machine
import Tarn.Proof.Machine

namespace Tarn.Tx
open EVM (State Agrees Opens From fetch frame said closed segment start blank ofStock readsOwn fetch_stock)

/-- An EXTCODECOPY in this step names an account with code. -/
def BackedStep (cd : Call) (code : List Nat) (m : Machine) : Prop :=
  ∀ n, decode (drop m.pc code) = some (.extcodecopy,n) → ∀ a, m.stack.head? = some a →
    (cd.chain.codeAt (a % 2^160)).isEmpty = false

/-! ### One step -/

/-- A stock instruction that goes on, in a frame. A closed call and the copy
    of a code have rules of their own. -/
theorem stock_next {cd : TxCall} {code : List Nat} {m m' : Machine} {i : Instr} {pc : Nat}
    (run : execI cd.toCall code i pc m = .next m') (own : Own) (ret : List Nat)
    (plain : i ≠ .staticcall ∧ i ≠ .extcodecopy := by exact ⟨nofun,nofun⟩) :
    EVM.execute cd code (frame m own ret) pc (ofStock i) = .next (frame m' own ret) := by
  have b := EVM.base_step cd code (frame m own ret) pc i (by
    unfold Opens; split
    · exact absurd rfl plain.1
    · exact absurd rfl plain.2
    · exact id)
  rw [show execI cd.toCall code i pc ⟨(frame m own ret).pc,(frame m own ret).stack,(frame m own ret).mem⟩ = _ from run] at b
  obtain ⟨r,same,b⟩ := b
  rw [b,same plain.1]; rfl

/-- And one that ends the frame. -/
theorem stock_done {cd : TxCall} {code : List Nat} {m : Machine} {i : Instr} {pc : Nat} {out : Outcome}
    (run : execI cd.toCall code i pc m = .done out) (own : Own) (ret : List Nat)
    (plain : i ≠ .staticcall ∧ i ≠ .extcodecopy := by exact ⟨nofun,nofun⟩) :
    EVM.execute cd code (frame m own ret) pc (ofStock i) = .exit (.done (EVM.ended own out)) := by
  have b := EVM.base_step cd code (frame m own ret) pc i (by
    unfold Opens; split
    · exact absurd rfl plain.1
    · exact absurd rfl plain.2
    · exact id)
  rw [show execI cd.toCall code i pc ⟨(frame m own ret).pc,(frame m own ret).stack,(frame m own ret).mem⟩ = _ from run] at b
  exact b

/-- The frame goes on after a step. -/
theorem onward {cd : TxCall} {code : List Nat} {m m' : State} {r : Run}
    (h : EVM.step cd code m = .next m') (tail : From cd code m' r) : From cd code m r := by
  cases r <;> rw [From] at tail ⊢ <;> obtain ⟨fuel, hf⟩ := tail <;>
    exact ⟨fuel+1, by simp only [segment, h]; exact hf⟩

theorem step_next {cd : TxCall} {code : List Nat} {m m' : Machine} {own : Own} {ret : List Nat} {i : Instr} {pc : Nat}
    (dec : fetch code m.pc = some (ofStock i,pc)) (run : execI cd.toCall code i pc m = .next m')
    (plain : i ≠ .staticcall ∧ i ≠ .extcodecopy := by exact ⟨nofun,nofun⟩) :
    EVM.step cd code (frame m own ret) = .next (frame m' own ret) := by
  rw [EVM.step,show fetch code (frame m own ret).pc = _ from dec]
  exact stock_next run own ret plain

theorem step_done {cd : TxCall} {code : List Nat} {m : Machine} {own : Own} {ret : List Nat} {i : Instr} {pc : Nat} {out : Outcome}
    (dec : fetch code m.pc = some (ofStock i,pc)) (run : execI cd.toCall code i pc m = .done out)
    (plain : i ≠ .staticcall ∧ i ≠ .extcodecopy := by exact ⟨nofun,nofun⟩) :
    segment cd code 1 (frame m own ret) = some (.done (EVM.ended own out)) := by
  rw [segment,EVM.step,show fetch code (frame m own ret).pc = _ from dec]
  dsimp only
  rw [stock_done run own ret plain]

/-- A closed call of a precompile. The buffer holds its answer. -/
theorem step_precompile {cd : TxCall} {code : List Nat} {pc pc' a i n o l : Nat} {st : List Nat}
    {mem : Nat → Nat} {own : Own} {ret : List Nat} {p : Precompile}
    (dec : fetch code pc = some (.staticcall,pc')) (small : ¬ 2^160 ≤ a) (is : Precompile.ofAddr a = some p) :
    EVM.step cd code (frame ⟨pc,(W-1)::a::i::n::o::l::st,mem⟩ own ret) =
      .next (match cd.chain.precompile p (bytesAt mem i n) with
        | some out => frame ⟨pc',1::st,copyBytes out o (min l out.length) mem⟩ own out
        | none => frame ⟨pc',0::st,mem⟩ own []) := by
  simp only [EVM.step,frame,dec,EVM.execute,ite_eq_right small,is,ne_eq,not_true_eq_false,ite_false]
  cases cd.chain.precompile p (bytesAt mem i n) with
  | some out => dsimp only; rw [EVM.reply_min]; rfl
  | none => dsimp only; rw [EVM.reply_nil]; rfl

/-- One step of a frame whose next instruction is a stock one. -/
theorem step_lift (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own) (ret : List Nat)
    (runs : Tarn.step cd.toCall code m ≠ .fail) (backed : BackedStep cd.toCall code m) :
    Agrees own (fun _ => True) (Tarn.step cd.toCall code m) (EVM.step cd code (frame m own ret)) ∧
    readsOwn code m.pc = false := by
  unfold Tarn.step at runs ⊢
  cases d : Tarn.decode (Tarn.drop m.pc code) with
  | none => rw [d] at runs; exact absurd rfl runs
  | some x =>
    obtain ⟨i,n⟩ := x
    simp only [d] at runs ⊢
    have f := fetch_stock d
    have shut : ¬ Opens cd.chain i m.stack := by
      intro opens
      unfold Opens at opens
      split at opens
      · rename_i eq
        exact runs (by simp only [execI,eq]; rw [ite_eq_left opens.2])
      · rename_i a _ _ _ _ eq
        have some_ := backed n d a (by rw [eq]; rfl)
        rw [show cd.toCall.chain.codeAt (a%2^160) = [] from opens] at some_
        cases some_
      · exact opens
    refine ⟨?_,by rw [readsOwn,f]; cases i <;> rfl⟩
    have b := EVM.base_step cd code (frame m own ret) (m.pc+n) i shut
    rw [EVM.step,show (frame m own ret).pc = m.pc from rfl,f]
    revert b
    show Agrees own _ (execI cd.toCall code i (m.pc+n) m) _ → Agrees own _ (execI cd.toCall code i (m.pc+n) m) _
    cases execI cd.toCall code i (m.pc+n) m with
    | next m' => exact fun ⟨r,_,h⟩ => ⟨r,trivial,h⟩
    | done | invoke | fail => exact id

/-! ### A run -/

/-- Along a run, in the code and in each callee, EXTCODECOPY names only
    accounts whose code the chain knows. -/
def Served (cd : Call) (code : List Nat) : Nat → Tarn.Machine → Prop
  | 0, _ => True
  | n+1, m => BackedStep cd code m ∧
    match Tarn.step cd code m with
    | .next m' => Served cd code n m'
    | .invoke input target k => Served input target n ⟨0,[],fun _ => 0⟩ ∧
        ∀ out, exec input target n ⟨0,[],fun _ => 0⟩ = some out → Served cd code n (k out)
    | _ => True

/-- What `exec` computes the closed driver computes, for any caller, block
    and account. -/
theorem exec_closed : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own)
    (ret : List Nat) (out : Outcome), exec cd.toCall code fuel m = some out → Served cd.toCall code fuel m →
    closed cd code fuel (frame m own ret) = some (said out)
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | n+1, cd, code, m, own, ret, out, h, served => by
    rw [exec] at h
    obtain ⟨here,rest⟩ := served
    have runs : Tarn.step cd.toCall code m ≠ .fail := fun f => by rw [f] at h; cases h
    obtain ⟨b,reads⟩ := step_lift cd code m own ret runs here
    rw [closed,show (frame m own ret).pc = m.pc from rfl,reads]
    cases s : Tarn.step cd.toCall code m with
    | next m' =>
      simp only [s] at h rest b
      obtain ⟨r,_,b⟩ := b
      rw [b]
      exact exec_closed n cd code m' own r out h rest
    | done o =>
      simp only [s] at h b
      cases h
      rw [show EVM.step cd code (frame m own ret) = _ from b]
      cases out <;> simp only [EVM.ended,EVM.answer,said,Kernel.flatMap_wordBytes] <;> rfl
    | invoke input target k =>
      simp only [s] at h rest b
      obtain ⟨cd',k',b,same,back⟩ := b
      subst same
      cases e : exec cd'.toCall target n ⟨0,[],fun _ => 0⟩ with
      | none => rw [e] at h; cases h
      | some o =>
        rw [e] at h
        rw [b]
        have inner := exec_closed n cd' target ⟨0,[],fun _ => 0⟩ blank [] o e rest.1
        simp only [Bool.false_eq_true,ite_false]
        rw [show start blank = frame ⟨0,[],fun _ => 0⟩ blank [] from rfl,inner]
        dsimp only
        rw [back o]
        exact exec_closed n cd code (k o) own _ out h (rest.2 o e)
    | fail => exact absurd s runs

/-- A stock run is a run of the unified machine, with the account as it was.
    With this, stateless theorems can be stated by `Runs` (13d). -/
theorem lift_exec : ∀ (fuel : Nat) (cd : TxCall) (code : List Nat) (m : Tarn.Machine) (own : Own)
    (ret : List Nat) (out : Outcome), exec cd.toCall code fuel m = some out → Served cd.toCall code fuel m →
    segment cd code fuel (frame m own ret) = some (.done (EVM.ended own out))
  | 0, _, _, _, _, _, _, h, _ => by cases h
  | n+1, cd, code, m, own, ret, out, h, served => by
    rw [exec] at h
    obtain ⟨here,rest⟩ := served
    have runs : Tarn.step cd.toCall code m ≠ .fail := fun f => by rw [f] at h; cases h
    have b := (step_lift cd code m own ret runs here).1
    rw [segment]
    cases s : Tarn.step cd.toCall code m with
    | next m' =>
      simp only [s] at h rest b
      obtain ⟨r,_,b⟩ := b
      rw [b]
      exact lift_exec n cd code m' own r out h rest
    | done o =>
      simp only [s] at h b
      cases h
      rw [show EVM.step cd code (frame m own ret) = _ from b]
    | invoke input target k =>
      simp only [s] at h rest b
      obtain ⟨cd',k',b,same,back⟩ := b
      subst same
      cases e : exec cd'.toCall target n ⟨0,[],fun _ => 0⟩ with
      | none => rw [e] at h; cases h
      | some o =>
        rw [e] at h
        rw [b]
        have inner := exec_closed n cd' target ⟨0,[],fun _ => 0⟩ blank [] o e rest.1
        dsimp only
        rw [show start blank = frame ⟨0,[],fun _ => 0⟩ blank [] from rfl,inner]
        dsimp only
        rw [back o]
        exact lift_exec n cd code (k o) own _ out h (rest.2 o e)
    | fail => exact absurd s runs

theorem lift_runs {cd : TxCall} {code : List Nat} {out : Outcome} (h : Tarn.Runs cd.toCall code out)
    (own : Own) (served : ∀ n, Served cd.toCall code n ⟨0,[],fun _ => 0⟩) :
    Runs cd own code (EVM.ended own out) := by
  obtain ⟨fuel,h⟩ := h
  have run := lift_exec fuel cd code _ own [] out h (served fuel)
  cases out <;> exact ⟨fuel,run⟩

end Tarn.Tx
