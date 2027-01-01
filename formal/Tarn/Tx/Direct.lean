/- A packed satellite may carry arbitrary CODECOPY bytes after INVALID.
   An invalid opcode stops fallthrough but does not stop a jump to a
   JUMPDEST in the data. Require an immediate, in-prefix target at every
   branch, and prove the bound again whenever execution takes a branch. -/
import Tarn.Tx.Remote

namespace Tarn.EVM.Direct
open Tx

private def pushed (limit : Nat) : Instr → Bool
  | .push d => decide (d < limit)
  | _ => false

private def allowed (direct : Bool) : Instr → Bool
  | .sload | .tload | .selfbalance => false
  | .jump | .jumpi => direct
  | _ => true

/-- At a decoded boundary, direct records whether the previous instruction
    pushed a PC below limit. Skip counts PUSH payload bytes. -/
def scan (limit : Nat) : List Nat → Nat → Nat → Bool → Bool
  | [],_,_,_ => true
  | _::xs,p,n+1,b => scan limit xs (p+1) n b
  | op::xs,p,0,b =>
    match decode (op::xs) with
    | none => op == 0xfe && decide (limit ≤ p)
    | some (i,_) => allowed b i && scan limit xs (p+1) (dataLen op) (pushed limit i)

private theorem dest {limit} : ∀ (xs : List Nat) (p d skip : Nat) (b : Bool),
    scan limit xs p skip b = true → isDest xs d skip = true → p+d < limit →
    scan limit (xs.drop d) (p+d) 0 false = true
  | [],_,_,_,_,_,h,_ => by cases h
  | op::xs,_,0,0,_,ok,h,_ => by
    have : op = 0x5b := eq_of_beq (Bool.and_eq_true_iff.mp h).2
    subst op
    simpa only [List.drop_zero,Nat.add_zero,scan,show decode (0x5b::xs) = some (.jumpdest,1) from rfl,
      allowed] using ok
  | _::_,_,0,_+1,_,_,h,_ => by cases h
  | _::xs,p,d+1,n+1,b,ok,h,lt => by
    rw [List.drop_succ_cons,show p+(d+1) = p+1+d by omega]
    exact dest xs (p+1) d n b ok h (by omega)
  | op::xs,p,d+1,0,b,ok,h,lt => by
    rw [List.drop_succ_cons,show p+(d+1) = p+1+d by omega]
    rw [scan] at ok
    split at ok
    · have := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
      omega
    · exact dest xs (p+1) d (dataLen op) _ (Bool.and_eq_true_iff.mp ok).2 h (by omega)

private theorem skipData {limit b} : ∀ (xs : List Nat) (p n : Nat),
    scan limit xs p n b = true → scan limit (xs.drop n) (p+n) 0 b = true
  | [],_,_,_ => by simp [scan]
  | _::_,_,0,h => h
  | _::xs,p,n+1,h => by
    rw [List.drop_succ_cons,show p+(n+1) = p+1+n by omega]
    exact skipData xs (p+1) n h

private theorem advance {code : List Nat} {pc pc' limit b} {i : Instr}
    (ok : scan limit (code.drop pc) pc 0 b = true) (f : fetch code pc = some (i,pc')) :
    readsOwn code pc = false ∧ allowed b i = true ∧
    scan limit (code.drop pc') pc' 0 (pushed limit i) = true := by
  rw [readsOwn,f]
  unfold fetch at f
  cases eq : code.drop pc with
  | nil => rw [eq] at f; cases f
  | cons op xs =>
    rw [eq] at f ok
    cases d : decode (op::xs) with
    | none => rw [d] at f; cases f
    | some pair =>
      obtain ⟨j,n⟩ := pair
      rw [d] at f
      cases f
      rw [scan,d] at ok
      obtain ⟨a,k⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨?_,a,?_⟩
      · cases i <;> first | rfl | cases a
      · rw [← List.drop_drop,eq,(decode_size d).1,List.drop_succ_cons,
          show pc+(dataLen op+1) = pc+1+dataLen op by omega]
        exact skipData xs _ _ k

private def Safe (code : List Nat) (limit : Nat) (m : State) : Prop :=
  ∃ b, scan limit (code.drop m.pc) m.pc 0 b = true ∧
    (b = true → ∃ d st, m.stack = d::st ∧ d < limit)

private theorem jump {cd code limit m pc i m' b}
    (all : scan limit code 0 0 false = true)
    (direct : b = true → ∃ d st, m.stack = d::st ∧ d < limit)
    (a : allowed b i = true)
    (next : scan limit (code.drop pc) pc 0 (pushed limit i) = true)
    (e : execute cd code m pc i = .next m') : Safe code limit m' := by
  have fall (h : m'.pc = pc) (q : pushed limit i = false) : Safe code limit m' :=
    ⟨false,by rw [h,← q]; exact next,nofun⟩
  have take (h : m'.pc < limit) (j : isDest code m'.pc = true) : Safe code limit m' :=
    ⟨false,by simpa using dest code 0 m'.pc 0 false all j (by simpa),nofun⟩
  have linear (eq : execute cd [] m pc i = execute cd code m pc i) (q : pushed limit i = false) :
      Safe code limit m' := by
    have h := execute_leads cd [] m pc i
    rw [eq,e] at h
    exact fall (h.elim id (by simp [isDest])) q
  cases i
  case push v =>
    simp only [execute,Action.next.injEq] at e
    subst m'
    exact ⟨_,next,fun small => ⟨v,_,rfl,of_decide_eq_true small⟩⟩
  case jump | jumpi =>
    obtain ⟨d,st,stack,lt⟩ := direct a
    obtain ⟨p,_,mem,own,ret⟩ := m
    simp only at stack
    subst_vars
    cases st
    all_goals
      simp only [execute] at e
      repeat' split at e
      all_goals cases e <;> first | exact fall rfl rfl | exact take lt (by assumption)
  case codecopy =>
    obtain ⟨p,stack,mem,own,ret⟩ := m
    rcases stack with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> cases e
    exact fall rfl rfl
  all_goals
    refine linear ?_ rfl
    first
      | rfl
      | obtain ⟨p,stack,mem,own,ret⟩ := m
        rcases stack with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,st⟩⟩⟩⟩⟩⟩⟩ <;> rfl

/-- For a terminal result the ordinary Tx run also supplies the closed
    evaluator's fuel. Nested calls use exactly the same fuel on both sides. -/
private theorem finish {cd : TxCall} {code : List Nat} {limit} (all : scan limit code 0 0 false = true)
    {r : Run} : ∀ n m, Safe code limit m →
    segment cd code n m = some (.done r) → closed cd code n m = answer r
  | 0,_,_,h => by cases h
  | n+1,m,ok,h => by
    rw [segment,step] at h
    cases f : fetch code m.pc with
    | none => rw [f] at h; cases h
    | some pair =>
      obtain ⟨i,pc⟩ := pair
      obtain ⟨b,ok,direct⟩ := ok
      obtain ⟨quiet,a,next⟩ := advance ok f
      rw [closed,quiet,step,f]
      rw [f] at h
      have leads := execute_leads cd code m pc i
      cases e : execute cd code m pc i with
      | stuck => simp [e] at h
      | exit b => simp [e] at h; subst b; simp [e]
      | next m' =>
        have good := jump all direct a next e
        simp only [e, Bool.false_eq_true, ite_false] at h ⊢
        exact finish all n m' good h
      | invoke child body resume =>
        rw [e] at leads
        simp only [e, Bool.false_eq_true, ite_false] at h ⊢
        cases c : closed child body n (start blank) with
        | none => rw [c] at h; cases h
        | some a =>
          rw [c] at h
          have q : pushed limit i = false := by
            cases i <;> first | rfl | cases e
          rw [q] at next
          exact finish all n (resume a) ⟨false,by rw [leads a]; exact next,nofun⟩ h

theorem closed_of_runs {cd : TxCall} {code : List Nat} {r : Run} {a : Bool × List Nat}
    {limit} (ok : scan limit code 0 0 false = true) (runs : Runs cd blank code r) (answered : answer r = some a) :
    ∃ n, closed cd code n (start blank) = some a := by
  cases r <;> try contradiction
  all_goals
    obtain ⟨n,h⟩ := runs
    exact ⟨n,(finish ok n (start blank) ⟨false,ok,nofun⟩ h).trans answered⟩

end Tarn.EVM.Direct
