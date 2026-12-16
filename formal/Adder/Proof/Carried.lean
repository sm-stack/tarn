/- Bounds for a buffer allocated from a tally over a carried array. -/
import Adder.Proof.RefineArr
import Adder.Proof.HeapRegion

namespace Adder.Kernel.WordCopy

variable {μ : Nat} {cd : Call} {bs : List Body} {level : Nat} {g : List Node} {c : Ctx}

/-- Follow length-preserving and shrinking array operations on either
    side of a tally. The fuel only limits proof search. -/
def tallySource (bs : List Body) (level : Nat) (g : List Node) (c : Ctx) (x : Nat) : Option Nat := do
  let a := lengthSource bs 12 level g x
  let some (.anew n v) := c.node a | none
  let some (.loop b count ws as (.word j)) := c.node n | none
  let some (.alen src) := c.node count | none
  let some B := bodyAt bs b | none
  let some z := nth? ws j | none
  let some o := nth? B.next j | none
  let some (.ite t inc w) := nodeAt B.nodes o | none
  let some (.op .add [_,y]) := nodeAt B.nodes inc | none
  if (n < a && v < a && b < level && src < count &&
    countedSizeOk c n b count j z ws as && tallyOk B j o t inc w y) then
    some (lengthSource bs 12 level g src)
  else none

theorem tallySource_le (hc : CtxOk g c) {x u : Nat}
    (ok : tallySource bs level g c x = some u) (e : Env) :
    let A := aden μ cd (loopsBelow μ cd bs level) e g
    (A x).length ≤ (A u).length := by
  intro A
  unfold tallySource at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i n v ha
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i src hs
  split at ok <;> try contradiction
  rename_i B hb
  iterate 5 (split at ok <;> try contradiction)
  rename_i check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨hn,hv⟩,hl⟩,hlt⟩,count⟩,step⟩ := check
  cases Option.some.inj ok
  refine Nat.le_trans (lengthSource_ok μ cd bs 12 level g x e) ?_
  rw [aden_anew _ _ _ _ _ (ctx_node hc ha) hn hv,List.length_replicate]
  refine Nat.le_trans (tally_le hc hb hl count step) ?_
  rw [den_alen _ _ _ _ _ (ctx_node hc hs) hlt]
  exact Nat.le_trans (Nat.mod_le _ _) (lengthSource_ok μ cd bs 12 level g src e)

def startsSmall (bs : List Body) (g : List Node) (c : Ctx) (as : List Nat) (j k : Nat) : Bool :=
  match nth? as j with
  | some x =>
    match tallySource bs bs.length g c x with
    | some a =>
      match c.node a with
      | some (.anew n v) => decide (n < a ∧ v < a ∧ c.node n = some (.num k))
      | _ => false
    | _ => false
  | _ => false

def sizeInv (j k : Nat) (σ : St) := (anth σ.arrs j).length ≤ k

theorem startsSmall_ok (hc : CtxOk g c) {as : List Nat} {j k : Nat}
    (h : startsSmall bs g c as j k = true) (e : Env) (ws : List Nat) :
    sizeInv j k ⟨ws, as.map (aden μ cd (loopsOf μ cd bs) e g)⟩ := by
  unfold startsSmall at h
  split at h <;> try contradiction
  rename_i x hx
  split at h <;> try contradiction
  rename_i a ha
  split at h <;> try contradiction
  rename_i n v hn
  obtain ⟨lt,lv,num⟩ := of_decide_eq_true h
  unfold sizeInv
  dsimp only
  rw [anth_map_at _ _ _ hx]
  refine Nat.le_trans (tallySource_le (μ:=μ) (cd:=cd) hc ha e) ?_
  rw [aden_anew _ _ _ _ _ (ctx_node hc hn) lt lv,List.length_replicate,
      den_num _ _ _ _ _ (ctx_node hc num)]
  exact Nat.le_refl _

def shrinks (bs : List Body) (level : Nat) (B : Body) (c : Ctx) (j : Nat) : Bool :=
  match nth? B.anext j with
  | some o =>
    match tallySource bs level B.nodes c (retained bs 8 level B.nodes B.requires o) with
    | some a => decide (c.node a = some (.avar j))
    | _ => false
  | _ => false

theorem shrinks_ok {B : Body} (hc : CtxOk B.nodes c) {j k : Nat}
    (h : shrinks bs level B c j = true) (r : Nat) (σ τ : St)
    (ht : turn μ cd (loopsBelow μ cd bs level) B r σ = .go τ)
    (inv : sizeInv j k σ) : sizeInv j k τ := by
  unfold shrinks at h
  split at h <;> try contradiction
  rename_i o ho
  split at h <;> try contradiction
  rename_i a ha
  let e := loopEnv B.next.length σ r
  let L := loopsBelow μ cd bs level
  have noninc (hf : askedAt μ cd L e B.nodes B.requires = none) :
      (aden μ cd L e B.nodes o).length ≤ k := by
    rw [← retained_ok μ cd bs 8 level B.nodes B.requires o e hf]
    have hh := tallySource_le (μ:=μ) (cd:=cd) hc ha e
    dsimp only at hh
    rw [aden_avar _ _ _ _ _ (ctx_node hc (of_decide_eq_true h))] at hh
    exact Nat.le_trans hh inv
  unfold turn at ht
  dsimp only at ht
  split at ht <;> try contradiction
  rename_i hf
  have hh := noninc hf
  have hx : sizeInv j k ⟨B.next.map (den μ cd L e B.nodes),B.anext.map (aden μ cd L e B.nodes)⟩ := by
    unfold sizeInv
    dsimp only
    rw [anth_map_at _ _ _ ho]
    exact hh
  split at ht
  · cases ht; exact hx
  · split at ht <;> cases ht
    exact hx

/-- Size of a table with a bounded power-of-two stride. -/
def tableSmall (bs : List Body) (level : Nat) (g : List Node) (c : Ctx)
    (n j k d : Nat) : Bool :=
  match c.node n with
  | some (.op .mul [p,l]) =>
    match c.node p, c.node l with
    | some (.op .shl [e,one]), some (.alen a) =>
      match c.node e, tallySource bs level g c a with
      | some (.ite t x y), some src =>
        decide (p < n ∧ l < n ∧ a < l ∧ c.node src = some (.avar j)) &&
          cappedPow c p e t x y one d && decide (2^d * k < 2^32)
      | _,_ => false
    | _,_ => false
  | _ => false

theorem tableSmall_ok (hc : CtxOk g c) {n j k d : Nat} {e : Env}
    (h : tableSmall bs level g c n j k d = true) (small : (e.arr j).length ≤ k) :
    den μ cd (loopsBelow μ cd bs level) e g n < 2^32 := by
  unfold tableSmall at h
  split at h <;> try contradiction
  rename_i p l hn
  split at h <;> try contradiction
  rename_i hp hl
  split at h <;> try contradiction
  rename_i he hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp',hl',ha,hv⟩,cap⟩,lt⟩ := h
  rw [den_op _ _ _ _ _ (ctx_node hc hn) ⟨hp',hl',trivial⟩]
  simp only [List.map,Op.eval]
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul (cappedPow_le hc cap) ?_) lt
  rw [den_alen _ _ _ _ _ (ctx_node hc hl) ha]
  have le := tallySource_le (μ:=μ) (cd:=cd) hc hs e
  dsimp only at le
  rw [aden_avar _ _ _ _ _ (ctx_node hc hv)] at le
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans le small)

end Adder.Kernel.WordCopy
