/-
The packed-turn proofs expose descriptors in physical order, then
scalars. The scheduler can omit, repeat or permute those columns. It
can also park columns below the heap. A schedule is a view, never a
claim that a SWAP or MSTORE was executed. The predecessor must prove
the actual stack and loads match the columns it selects.
-/
import Adder.Reopen

namespace Adder.Kernel.WordCopy

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node}

def selects {α : Type} [DecidableEq α] (xs : List α) (cols : List Nat) (ys : List α) :=
  all2 (fun i y => decide (nth? xs i = some y)) cols ys

private theorem select_rel {α β : Type} [DecidableEq α] [DecidableEq β] {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : Rel R xs ys) {cols : List Nat} {ts : List α} {vs : List β}
    (ht : selects xs cols ts = true) (hv : selects ys cols vs = true) : Rel R ts vs := by
  induction cols generalizing ts vs with
  | nil => cases ts <;> cases vs <;> simp_all [selects,all2,Rel]
  | cons i cols ih =>
    cases ts with
    | nil => cases ht
    | cons t ts =>
      cases vs with
      | nil => cases hv
      | cons v vs =>
        simp only [selects,all2,Bool.and_eq_true,decide_eq_true_eq] at ht hv
        obtain ⟨z,hz,ok⟩ := rel_nth? _ _ _ _ h ht.1
        rw [hv.1] at hz
        cases hz
        exact ⟨ok,ih ht.2 hv.2⟩

def parked (ps : List (Nat × Tag)) := ps.map fun (o,t) => Seg.word o t

private theorem remember {ws : List Seg} {m : Memory} {ps : List (Nat × Tag)}
    (saved : Rel (TagOk μ cd L env g) (ps.map Prod.snd) (ps.map fun p => loadWord m p.1))
    (mem : MemOk μ cd L env g ws m) (regs : RegsOk μ cd L env g ws m) :
    MemOk μ cd L env g (parked ps ++ ws) m ∧ RegsOk μ cd L env g (parked ps ++ ws) m := by
  induction ps with
  | nil => exact ⟨mem,regs⟩
  | cons p ps ih =>
    obtain ⟨hm,hr⟩ := ih saved.2
    exact ⟨fun a ha => holds_same saved.1 (hm a ha),
      regsOk_grew ⟨[Seg.word p.1 p.2],rfl,by simp [Seg.plain,Seg.word],fun _ _ => rfl⟩ hr⟩

def columnsOk (lo : Nat) (stack spills : List Nat) (ps : List (Nat × Tag)) (s u : CState) : Bool :=
  decide (s.pc = u.pc ∧ u.mem = parked ps ++ s.mem) &&
  ps.all (fun p => decide (p.1 + 32 ≤ lo)) &&
  selects s.tags stack u.tags && selects s.tags spills (ps.map Prod.snd)

theorem columns_ok {lo : Nat} {stack spills : List Nat} {ps : List (Nat × Tag)}
    {s u : CState} {m : Machine} {vs : List Nat}
    (check : columnsOk lo stack spills ps s u = true)
    (head : AState μ cd L env g s m)
    (onStack : selects m.stack stack vs = true)
    (inMemory : selects m.stack spills (ps.map fun p => loadWord m.mem p.1) = true) :
    AState μ cd L env g u {m with stack := vs} := by
  simp only [columnsOk,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨pc,mem⟩,_⟩,st⟩,sp⟩ := check
  obtain ⟨⟨atPc,values,hm⟩,hr⟩ := head
  obtain ⟨hm',hr'⟩ := remember (ps := ps) (select_rel values sp inMemory) hm hr
  rw [← mem] at hm' hr'
  exact ⟨⟨atPc.trans pc,select_rel values st onStack,hm'⟩,hr'⟩

end Adder.Kernel.WordCopy
