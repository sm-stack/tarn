import Tarn.Tx.Boundary

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

-- Forget scratch memory at a cut. Both predecessors must establish
-- exactly the same live stack, including any saved loop counter.
def cut (pc : Nat) (ts : List Tag) : CState := ⟨pc,ts,[]⟩

def fork (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (i : Nat) :
    Option (CState × CState) :=
  match s.tags with
  | .lit d :: ts =>
    if opcode code s.pc = some (ofStock .jumpi,s.pc+1) ∧ isDest code d = true ∧
        operands g w ts [i] = true then
      some (cut d (drop 1 ts), cut (s.pc+1) (drop 1 ts))
    else none
  | _ => none

/-- Each side is asked for only where the value leads to it. -/
theorem fork_to {g w code cd} {ex : Extra} {s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Resume w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Resume w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Resume w.low code cd ex s z k := by
  intro e own m hz he hm
  simp only [fork,opcode_eq] at h
  split at h <;> try contradiction
  rename_i d ts tags
  split at h <;> try contradiction
  rename_i ok
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  obtain ⟨dec,dest,args⟩ := ok
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,xs,eq,hx,tail⟩ := rel_cons stack
  change x = d at hx
  obtain ⟨r,rfl,hs⟩ := pop v args he tail
  subst x
  by_cases zero : value g cd e i = 0
  · refine onward ?_ (hb e own ⟨s.pc+1,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,memOk_nil' _⟩)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,hm.1])
  · refine onward ?_ (ha e own ⟨d,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,memOk_nil' _⟩)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,dest])

theorem fork_ok {g w code cd ex s i a b yes no z} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Resume w.low code cd ex a z yes) (hb : Resume w.low code cd ex b z no) :
    Resume w.low code cd ex s z fun e own =>
      if value g cd e i = 0 then no e own else yes e own := by
  refine fork_to v h (fun e own m hz he hm => ?_) (fun e own m hz he hm => ?_)
  · rw [ite_eq_right hz.2]; exact ha e own m hz.1 he hm
  · rw [ite_eq_left hz.2]; exact hb e own m hz.1 he hm

def pass (code : List Nat) (s t : CState) :=
  decide (cut s.pc s.tags = t) ||
    match s.tags with
    | .lit d :: ts => decide (opcode code s.pc = some (ofStock .jump,s.pc+1) ∧
        isDest code d = true ∧ cut d ts = t)
    | _ => false

theorem pass_ok {g code cd ex s t z k} (h : pass code s t = true)
    (next : Resume g code cd ex t z k) : Resume g code cd ex s z k := by
  intro e own m hz he hm
  simp only [pass,opcode_eq,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl|h
  · exact next e own m hz he ⟨hm.1,hm.2.1,memOk_nil' _⟩
  split at h <;> try contradiction
  rename_i d ts tags
  obtain ⟨dec,dest,rfl⟩ := of_decide_eq_true h
  replace dec := ex.fetch dec
  replace dest := ex.dest dest
  have stack := hm.2.1
  rw [tags] at stack
  obtain ⟨x,r,eq,hx,hs⟩ := rel_cons stack
  change x = d at hx
  subst x
  refine onward ?_ (next e own ⟨d,r,m.mem⟩ hz he ⟨rfl,hs,memOk_nil' _⟩)
  exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,dest])

end Tarn.Tx.DAG
