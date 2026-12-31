/- An ordered satellite is checked as an ordinary Tx program. To use that
   proof under a closed STATICCALL we also check that execution never
   consults the account of the satellite. PUSH payloads are not code. -/
import Tarn.Tx.Marking
import Tarn.Tx.Lift

namespace Tarn.EVM
open Tx

namespace Satellite

/-- Scan instruction boundaries, including possible targets of dynamic jumps. -/
def independent : List Nat → Nat → Bool
  | [],_ => true
  | _::xs,n+1 => independent xs n
  | op::xs,0 => match decode (op::xs) with
    | some (.sload,_) | some (.tload,_) | some (.selfbalance,_) => false
    | _ => independent xs (dataLen op)

private theorem dest : ∀ (code : List Nat) (pc skip : Nat), independent code skip = true →
    isDest code pc skip = true → independent (code.drop pc) 0 = true
  | [],_,_,_,h => by cases h
  | _::_,0,0,ok,_ => ok
  | _::_,0,_+1,_,h => by simp [isDest] at h
  | _::xs,pc+1,skip+1,ok,h => dest xs pc skip ok h
  | op::xs,pc+1,0,ok,h => by
    apply dest xs pc (dataLen op) _ h
    unfold independent at ok
    split at ok <;> first | assumption | contradiction

private theorem skipData : ∀ (xs : List Nat) (n : Nat), independent xs n = true →
    independent (xs.drop n) 0 = true
  | [],_,_ => by simp [independent]
  | _::_,0,h => h
  | _::xs,n+1,h => skipData xs n h

private theorem advance {code : List Nat} {pc pc' : Nat} {i : Instr}
    (ok : independent (code.drop pc) 0 = true) (f : fetch code pc = some (i,pc')) :
    readsOwn code pc = false ∧ independent (code.drop pc') 0 = true := by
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
      rw [← List.drop_drop,eq,(decode_size d).1]
      unfold independent at ok
      rw [d] at ok
      cases i <;> first | exact ⟨rfl,skipData xs _ ok⟩ | cases ok

/-- For a terminal result the ordinary Tx run also supplies the closed
    evaluator's fuel. Nested calls use exactly the same fuel on both sides. -/
private theorem finish {cd : TxCall} {code : List Nat} (all : independent code 0 = true)
    {r : Run} : ∀ n m, independent (code.drop m.pc) 0 = true →
    segment cd code n m = some (.done r) → closed cd code n m = answer r
  | 0,_,_,h => by cases h
  | n+1,m,ok,h => by
    rw [segment,step] at h
    cases f : fetch code m.pc with
    | none => rw [f] at h; cases h
    | some pair =>
      obtain ⟨i,pc⟩ := pair
      obtain ⟨quiet,next⟩ := advance ok f
      rw [closed,quiet,step,f]
      rw [f] at h
      have leads := execute_leads cd code m pc i
      cases e : execute cd code m pc i with
      | stuck => simp [e] at h
      | exit b => simp [e] at h; subst b; simp [e]
      | next m' =>
        rw [e] at leads
        have good : independent (code.drop m'.pc) 0 = true := by
          rcases leads with eq | jump
          · rwa [eq]
          · exact dest code _ 0 all jump
        simp only [e, Bool.false_eq_true, ite_false] at h ⊢
        exact finish all n m' good h
      | invoke child body resume =>
        rw [e] at leads
        simp only [e, Bool.false_eq_true, ite_false] at h ⊢
        cases c : closed child body n (start blank) with
        | none => rw [c] at h; cases h
        | some a =>
          rw [c] at h
          exact finish all n (resume a) (by rw [leads a]; exact next) h

theorem closed_of_runs {cd : TxCall} {code : List Nat} {r : Run} {a : Bool × List Nat}
    (ok : independent code 0 = true) (runs : Runs cd blank code r) (answered : answer r = some a) :
    ∃ n, closed cd code n (start blank) = some a := by
  cases r <;> try contradiction
  all_goals
    obtain ⟨n,h⟩ := runs
    exact ⟨n,(finish ok n (start blank) ok h).trans answered⟩

end Satellite
end Tarn.EVM

namespace Tarn.Tx
open EVM (From frame fetch start blank closed segment)

private theorem after_invoke {cd body : TxCall} {code target : List Nat}
    {m : EVM.State} {k : Bool × List Nat → EVM.State} {r : Run} {a : Bool × List Nat}
    (step : EVM.step cd code m = .invoke body target k)
    (runs : ∃ n, closed body target n (start blank) = some a)
    (tail : From cd code (k a) r) : From cd code m r := by
  obtain ⟨n,h⟩ := runs
  have lift {j b} (t : segment cd code j (k a) = some b) :
      segment cd code (n+j+1) m = some b := by
    rw [segment,step]
    dsimp only
    rw [EVM.closed_more n j _ _ _ _ h,Nat.add_comm n j]
    exact EVM.segment_more j n _ _ _ _ t
  cases r with
  | ask =>
    obtain ⟨j,k,t,h⟩ := tail
    exact ⟨_,k,lift t,h⟩
  | _ =>
    obtain ⟨j,t⟩ := tail
    exact ⟨_,lift t⟩

/-- The account pin and the callee proof close a STATICCALL. The caller
    must still handle the status and the actual length of the reply. -/
theorem step_satellite {cd : TxCall} {code target : List Nat} {pc pc' addr i n o l : Nat}
    {st : List Nat} {mem : Nat → Nat} {own : Own} {ret : List Nat} {r child : Run}
    {a : Bool × List Nat}
    (dec : fetch code pc = some (.staticcall,pc')) (small : addr < 2^160)
    (plain : Precompile.ofAddr addr = none) (pin : cd.chain.codeAt addr = target) (known : target ≠ [])
    (ok : EVM.Satellite.independent target 0 = true)
    (runs : Runs (EVM.callee cd addr mem i n) blank target child) (reply : EVM.answer child = some a)
    (tail : From cd code (frame ⟨pc',(if a.1 then 1 else 0)::st,EVM.writeReply mem o l a.2⟩ own a.2) r) :
    From cd code (frame ⟨pc,(W-1)::addr::i::n::o::l::st,mem⟩ own ret) r := by
  apply after_invoke (k := fun b => frame ⟨pc',(if b.1 then 1 else 0)::st,EVM.writeReply mem o l b.2⟩ own b.2)
    _ (EVM.Satellite.closed_of_runs ok runs reply) tail
  cases target with
  | nil => contradiction
  | cons => simp only [EVM.step,frame,dec,EVM.execute,ite_eq_right (Nat.not_le.mpr small),ne_eq,
      not_true_eq_false,ite_false,plain,pin]

/-- A pinned ROM can be copied without an open question to the caller.
    The address, source offset and byte count are the actual stack operands. -/
theorem step_rom {cd : TxCall} {code data : List Nat} {pc pc' addr dst off len : Nat}
    {st : List Nat} {mem : Nat → Nat} {own : Own} {ret : List Nat}
    (dec : fetch code pc = some (.extcodecopy,pc')) (small : addr < 2^160)
    (pin : cd.chain.codeAt addr = data) (known : data ≠ []) :
    EVM.step cd code (frame ⟨pc,addr::dst::off::len::st,mem⟩ own ret) =
      .next (frame ⟨pc',st,EVM.write mem dst len (EVM.bytesFrom data off)⟩ own ret) := by
  cases data with
  | nil => contradiction
  | cons => simp only [EVM.step,frame,dec,EVM.execute,Nat.mod_eq_of_lt small,pin]

end Tarn.Tx
