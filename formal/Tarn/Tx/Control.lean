import Tarn.Tx.Boundary

namespace Tarn.Tx.DAG
open Kernel
open EVM (ofStock From frame segment)

-- Forget scratch memory where paths meet. Both predecessors must establish
-- exactly the same live stack, including any saved loop counter.
def cut (pc : Nat) (ts : List Tag) : CState := ⟨pc,ts,[]⟩

private local instance : Modulus P := ⟨by decide, by decide⟩

/-- The two ways of a JUMPI whose condition is `ok` on top: where it jumps
    to, and on. It writes nothing, so both know of memory what it did. -/
def jumps (code : List Nat) (s : CState) (ok : List Tag → Bool) : Option (CState × CState) :=
  match s.tags with
  | .lit d :: ts =>
    if opcode code s.pc = some (ofStock .jumpi,s.pc+1) ∧ isDest code d = true ∧ ok ts = true then
      some (⟨d,drop 1 ts,s.mem⟩, ⟨s.pc+1,drop 1 ts,s.mem⟩)
    else none
  | _ => none

/-- What is zero just where node `i` is not, as the word under the target:
    what `i` is the ISZERO of, or for an EQ the XOR of the same two words. -/
def zeroOf (c : Ctx) (ts : List Tag) (i : Nat) : Option Nat :=
  match negatedTest c i with
  | some r => some r
  | none =>
    match ts with
    | _ :: .is r :: _ =>
      match c.node i,c.node r with
      | some (.op .eq [x,y]),some (.op .xor [a,b]) =>
        if x < i ∧ y < i ∧ a < r ∧ b < r ∧ x = a ∧ y = b then some r else none
      | _,_ => none
    | _ => none

/-- An ordered guard or buffer length may name the original operation
    after the span checker evaluated its two literal operands. -/
def foldedWord (c : Ctx) (ts : List Tag) (i : Nat) : Bool :=
  match ts,c.node i with
  | .lit v :: _,some (.op op [x,y]) =>
    match c.node x,c.node y with
    | some (.num a),some (.num b) =>
      (op == .lt || op == .add) && decide (x < i ∧ y < i ∧ v = op.eval [a,b])
    | _,_ => false
  | _,_ => false

def wordOperand (g : Nodes) (w : Witness) (ts : List Tag) (i : Nat) : Bool :=
  operands g w ts [i] || (decide (i < g.length) && foldedWord (bare w.low) ts (w.atN i))

theorem wordOperand_ok {g w ts i cd e st} (v : Valid g w) (h : wordOperand g w ts i = true)
    (he : Bounded e) (hs : Stack w.low cd e ts st) :
    ∃ rest, st = value g cd e i :: rest ∧ Stack w.low cd e (drop 1 ts) rest := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact pop v h he hs
  obtain ⟨lt,h⟩ := Bool.and_eq_true_iff.mp h
  rw [← v.refines cd e i he (of_decide_eq_true lt)]
  unfold foldedWord at h
  split at h <;> try contradiction
  rename_i n tags op x y nd _ _
  split at h <;> try contradiction
  rename_i a b hx hy
  obtain ⟨lx,ly,eq⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  obtain ⟨r,rest,rfl,hr,tail⟩ := rel_cons hs
  change r = n at hr
  have val := Kernel.den_op P cd.toCall Kernel.noLoops e w.low (ctx_node v.low nd)
    (⟨lx,ly,trivial⟩ : allBelow _ [_,_])
  simp only [List.map_cons,List.map_nil,Kernel.den_num _ _ _ _ _ (ctx_node v.low hx),
    Kernel.den_num _ _ _ _ _ (ctx_node v.low hy)] at val
  exact ⟨rest,congrArg (· :: rest) (hr.trans (eq.trans val.symm)),tail⟩

/-- Where node `i` is not zero, and where it is. A code can test `i`, or
    what is zero where `i` is not. The two ways change places then. -/
def fork (g : Nodes) (w : Witness) (code : List Nat) (s : CState) (i : Nat) :
    Option (CState × CState) :=
  match jumps code s fun ts => wordOperand g w ts i with
  | some ways => some ways
  | none =>
    match zeroOf (bare w.low) s.tags (w.atN i) with
    | some r => (jumps code s fun ts => decide (i < g.length) && exactAll P (bare w.low) ts [r]).map Prod.swap
    | none => none

/-- A memory invariant scoped to a checked run. In particular a resident
    table contributes one interval, independent of its number of entries. -/
def Framed (inv : (Nat → Nat) → Prop) (g : Nodes) (code : List Nat) (cd : TxCall)
    (ex : Extra) (s : CState) (z : Kernel.Env → Prop) (k : Tail) :=
  ∀ (e : Kernel.Env) own m, z e → Bounded e → At g cd e s m → inv m.mem →
    From cd (ex.full code) (frame m own ex.ret) (k e own)

theorem Resume.framed {g code cd ex s z k} (inv) (r : Resume g code cd ex s z k) :
    Framed inv g code cd ex s z k := fun e own m hz he hm _ => r e own m hz he hm

private theorem jumps_to {inv} {code cd} {ex : Extra} {s ok a b k low} {z : Kernel.Env → Prop} {n : Kernel.Env → Nat}
    (h : jumps code s ok = some (a,b))
    (top : ∀ ts st e, ok ts = true → Bounded e → Stack low cd e ts st →
      ∃ rest, st = n e :: rest ∧ Stack low cd e (drop 1 ts) rest)
    (ha : Framed inv low code cd ex a (fun e => z e ∧ n e ≠ 0) k)
    (hb : Framed inv low code cd ex b (fun e => z e ∧ n e = 0) k) :
    Framed inv low code cd ex s z k := by
  intro e own m hz he hm hi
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
  · refine onward ?_ (hb e own ⟨s.pc+1,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,hm.2.2⟩ hi)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,hm.1])
  · refine onward ?_ (ha e own ⟨d,r,m.mem⟩ ⟨hz,zero⟩ he ⟨rfl,hs,hm.2.2⟩ hi)
    exact step_next (hm.1.symm ▸ dec) (by simp [execI,eq,zero,dest])

private theorem zeroOf_ok {g : Nodes} {c : Ctx} {ts i r} {cd : TxCall} {e : Kernel.Env}
    (hc : CtxOk g c) (h : zeroOf c ts i = some r) :
    value g cd e i = 0 ↔ value g cd e r ≠ 0 := by
  unfold zeroOf at h
  split at h
  · rename_i q hq
    cases h
    unfold negatedTest at hq
    split at hq <;> try contradiction
    rename_i hn
    split at hq <;> try contradiction
    rename_i below
    cases hq
    have den := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hn) (⟨below,trivial⟩ : allBelow _ [_])
    simp only [List.map_cons,List.map_nil,Op.eval] at den
    change value g cd e i = if value g cd e r = 0 then 1 else 0 at den
    rw [den]
    split <;> simp [*]
  · split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i x y a b hi hr
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨hx,hy,ha,hb,rfl,rfl⟩ := ok
    cases h
    have di := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hi) (⟨hx,hy,trivial⟩ : allBelow _ [_,_])
    have dr := Kernel.den_op P cd.toCall Kernel.noLoops e g (ctx_node hc hr) (⟨ha,hb,trivial⟩ : allBelow _ [_,_])
    simp only [List.map_cons,List.map_nil,Op.eval] at di dr
    change value g cd e i = if value g cd e x = value g cd e y then 1 else 0 at di
    change value g cd e r = value g cd e x ^^^ value g cd e y at dr
    rw [di,dr]
    by_cases eq : value g cd e x = value g cd e y
    · simp [eq]
    · have ne : value g cd e x ^^^ value g cd e y ≠ 0 := fun h => eq (by
        have h := congrArg (· ^^^ value g cd e y) h
        simpa [Nat.xor_assoc] using h)
      simp [eq,ne]

/-- Each side is asked for only where the value leads to it. -/
theorem fork_framed {inv} {g w code cd} {ex : Extra} {s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Framed inv w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Framed inv w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Framed inv w.low code cd ex s z k := by
  unfold fork at h
  split at h
  · rename_i ways hj
    cases h
    exact jumps_to hj (fun ts st e ok he hs => wordOperand_ok v ok he hs) ha hb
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
    exact zeroOf_ok v.low hr
  refine jumps_to (n := fun e => value w.low cd e r) hj (fun ts st e ok he hs => ?_) ?_ ?_
  · obtain ⟨rest,eq,_,tail⟩ := exactAll_sound v.low _ _ _ (Bool.and_eq_true_iff.mp ok).2 hs
    exact ⟨rest,eq,tail⟩
  · exact fun e own m hz he hm => hb e own m ⟨hz.1,(flips e he).mpr hz.2⟩ he hm
  · exact fun e own m hz he hm => ha e own m ⟨hz.1,fun h => (flips e he).mp h hz.2⟩ he hm

theorem fork_to {g w code cd} {ex : Extra} {s i a b k} {z : Kernel.Env → Prop} (v : Valid g w)
    (h : fork g w code s i = some (a,b))
    (ha : Resume w.low code cd ex a (fun e => z e ∧ value g cd e i ≠ 0) k)
    (hb : Resume w.low code cd ex b (fun e => z e ∧ value g cd e i = 0) k) :
    Resume w.low code cd ex s z k :=
  fun e own m hz he hm => fork_framed v h (ha.framed (fun _ => True)) (hb.framed _) e own m hz he hm True.intro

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
  decide (cut s.pc s.tags = t ∨ s = t) ||
    match s.tags with
    | .lit d :: ts => decide (opcode code s.pc = some (ofStock .jump,s.pc+1) ∧
        isDest code d = true ∧ cut d ts = t)
    | _ => false

theorem pass_ok {g code cd ex s t z k} (h : pass code s t = true)
    (next : Resume g code cd ex t z k) : Resume g code cd ex s z k := by
  intro e own m hz he hm
  simp only [pass,opcode_eq,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (rfl|rfl)|h
  · exact next e own m hz he ⟨hm.1,hm.2.1,memOk_nil' _⟩
  · exact next e own m hz he hm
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
