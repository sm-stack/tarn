import Tarn.Tx.Boundary

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

-- Forget scratch memory at a cut. Both predecessors must establish
-- exactly the same live stack, including any saved loop counter.
def cut (pc : Nat) (ts : List Tag) : CState := ⟨pc,ts,[]⟩

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- The two ways of a JUMPI whose condition is `ok` on top: where it jumps
    to, and on. -/
def jumps (code : List Nat) (s : CState) (ok : List Tag → Bool) : Option (CState × CState) :=
  match s.tags with
  | .lit d :: ts =>
    if opcode code s.pc = some (ofStock .jumpi,s.pc+1) ∧ isDest code d = true ∧ ok ts = true then
      some (cut d (drop 1 ts), cut (s.pc+1) (drop 1 ts))
    else none
  | _ => none

/-- Where node `i` is not zero, and where it is. A code can test `i`, or
    what `i` is the ISZERO of. The two ways change places then. -/
def fork (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (i : Nat) :
    Option (CState × CState) :=
  match jumps code s fun ts => operands g w ts [i] with
  | some ways => some ways
  | none =>
    match negatedTest (bare w.low) (w.atN i) with
    | some r => (jumps code s fun ts => decide (i < g.length) && exactAll P (bare w.low) ts [r]).map Prod.swap
    | none => none

private theorem jumps_to {code cd} {ex : Extra} {s ok a b k low} {z : Kernel.Env → Prop} {n : Kernel.Env → Nat}
    (h : jumps code s ok = some (a,b))
    (top : ∀ ts st e, ok ts = true → Bounded e → Stack low cd e ts st →
      ∃ rest, st = n e :: rest ∧ Stack low cd e (drop 1 ts) rest)
    (ha : Resume low code cd ex a (fun e => z e ∧ n e ≠ 0) k)
    (hb : Resume low code cd ex b (fun e => z e ∧ n e = 0) k) :
    Resume low code cd ex s z k := by
  intro e own m hz he hm
  simp only [jumps,opcode_eq] at h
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
  obtain ⟨r,rfl,hs⟩ := top ts xs e args he tail
  subst x
  by_cases zero : n e = 0
  · refine onward ?_ (hb e own ⟨s.pc+1,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,memOk_nil' _⟩)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,hm.1])
  · refine onward ?_ (ha e own ⟨d,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,memOk_nil' _⟩)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,dest])

/-- Each side is asked for only where the value leads to it. -/
theorem fork_to {g w code cd} {ex : Extra} {s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Resume w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Resume w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Resume w.low code cd ex s z k := by
  unfold fork at h
  split at h
  · rename_i ways hj
    cases h
    exact jumps_to hj (fun ts st e ok he hs => pop v ok he hs) ha hb
  split at h <;> try contradiction
  rename_i r hr
  obtain ⟨⟨u,t⟩,hj,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have lt : i < g.length := by
    apply Decidable.byContradiction
    intro no
    unfold jumps at hj
    split at hj <;> simp [no] at hj
  have flips : ∀ e, Bounded e → (value g cd e i = 0 ↔ value w.low cd e r ≠ 0) := by
    intro e he
    rw [← v.refines cd e i he lt]
    unfold negatedTest at hr
    split at hr <;> try contradiction
    rename_i hn
    split at hr <;> try contradiction
    rename_i below
    cases hr
    have den := Kernel.den_op P cd.toCall Kernel.noLoops e w.low (ctx_node v.low hn) (⟨below,trivial⟩ : allBelow _ [_])
    simp only [List.map_cons,List.map_nil,Op.eval] at den
    change value w.low cd e (w.atN i) = if value w.low cd e r = 0 then 1 else 0 at den
    rw [den]
    split <;> simp [*]
  refine jumps_to (n := fun e => value w.low cd e r) hj (fun ts st e ok he hs => ?_) ?_ ?_
  · obtain ⟨rest,eq,_,tail⟩ := exactAll_sound v.low _ _ _ (Bool.and_eq_true_iff.mp ok).2 hs
    exact ⟨rest,eq,tail⟩
  · exact fun e own m hz he hm => hb e own m ⟨hz.1,(flips e he).mpr hz.2⟩ he hm
  · exact fun e own m hz he hm => ha e own m ⟨hz.1,fun h => (flips e he).mp h hz.2⟩ he hm

theorem fork_ok {g w code cd ex s i a b yes no z} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Resume w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) yes)
    (hb : Resume w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) no) :
    Resume w.low code cd ex s z fun e own =>
      if value g cd e i = 0 then no e own else yes e own := by
  refine fork_to v h (fun e own m hz he hm => ?_) (fun e own m hz he hm => ?_)
  · rw [ite_eq_right hz.2]; exact ha e own m hz he hm
  · rw [ite_eq_left hz.2]; exact hb e own m hz he hm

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
