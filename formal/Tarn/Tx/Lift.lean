/- A stock instruction in the middle of a Tx frame, one step at a time. The
   checkers of Check.lean prove runs of Evm.lean, and Proof/Machine takes a
   whole run over (`lift_runs`). -/
import Tarn.Tx.RunProof
import Tarn.Machine
import Tarn.Proof.Machine

namespace Tarn.Tx
open EVM (State Agrees Opens From fetch frame said closed segment start blank ofStock readsOwn fetch_stock)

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

end Tarn.Tx
