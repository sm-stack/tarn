/-
The upper check: a kernel of words stands for a source kernel.

Before code is laid out, the optimizer lowers a kernel to one whose nodes are
calldata words, numbers and the EVM's own instructions (`op`): a field
product becomes a MULMOD by p, a sum whose operands leave room becomes a
plain ADD, and so on. The lower check (`Check.lean`, `Sound.lean`) then says
the bytecode computes that kernel of words exactly. This file says the kernel
of words computes the source kernel, and no bytecode appears in it.

The certificate is a numbered list of facts. A fact says how one node of the
lowered kernel stands for the source: its tag, read over the source kernel's
nodes, describes that node's value, as a tag describes a word on the stack.
Each fact names the earlier facts it rests on and must follow from them by
one local rule, so the facts are checked one by one, in any number of pieces.

Not here yet: branches, requirements and loops; rules that fold constants or
share work; a source side that is more than one node.
-/
import Adder.Sound

namespace Adder

/-- Node `w` of the lowered kernel is described by `tag`, a tag over the
    source kernel's nodes, by the facts numbered `pre`. -/
structure Fact where
  w : Nat
  tag : Tag
  pre : List Nat
  deriving DecidableEq

/-- Fact number `i`, if it comes before fact `k`. -/
def prem (T : Trie Fact) (k i : Nat) : Option Fact :=
  if i < k then T.get i else none

/-- The fact about lowered node `nd` follows from the facts it names. `src` is
    the context of the source kernel. A calldata word and a number are what
    they are. An ADD stands for a field sum if its operands stand for the
    summands and their bounds leave room below 2^256; an ADDMOD or a MULMOD
    by p stands for the sum or the product, reduced; a MOD by p stands for
    what its operand stands for, reduced. -/
def ruleOk (src : Ctx) (T : Trie Fact) (k : Nat) (f : Fact) (nd : Node) : Bool :=
  match nd, f.tag, f.pre with
  | .word o, .word o', [] => o == o'
  | .num v, .lit v', [] => v == v'
  | .op .add [x, y], .val r b, [i, j] =>
    match prem T k i, prem T k j, src.node r with
    | some fx, some fy, some (.add sx sy) =>
      fx.w == x && fy.w == y && okPair src fx.tag fy.tag sx sy && decide (sx < r ∧ sy < r) &&
        decide (bnd fx.tag + bnd fy.tag < W) && b == bnd fx.tag + bnd fy.tag
    | _, _, _ => false
  | .op .addmod [x, y, p], .val r b, [i, j, q] =>
    match prem T k i, prem T k j, prem T k q, src.node r with
    | some fx, some fy, some fp, some (.add sx sy) =>
      fx.w == x && fy.w == y && fp.w == p && decide (fp.tag = .lit P) && okPair src fx.tag fy.tag sx sy &&
        decide (sx < r ∧ sy < r) && b == P - 1
    | _, _, _, _ => false
  | .op .mulmod [x, y, p], .val r b, [i, j, q] =>
    match prem T k i, prem T k j, prem T k q, src.node r with
    | some fx, some fy, some fp, some (.mul sx sy) =>
      fx.w == x && fy.w == y && fp.w == p && decide (fp.tag = .lit P) && okPair src fx.tag fy.tag sx sy &&
        decide (sx < r ∧ sy < r) && b == P - 1
    | _, _, _, _ => false
  | .op .mod [x, p], .val r b, [i, q] =>
    match prem T k i, prem T k q with
    | some fx, some fp =>
      fx.w == x && fp.w == p && decide (fp.tag = .lit P) && tagIs src fx.tag r && b == P - 1
    | _, _ => false
  | _, _, _ => false

/-- The nodes an `op` reads come before it. -/
def readsOk (w : Nat) : Node → Bool
  | .op _ args => allBelowB w args
  | _ => true

/-- `f`, taken as fact number `k`, is about a node of the lowered kernel `ir`
    and follows from the facts before it. -/
def factAt (src ir : Ctx) (T : Trie Fact) (k : Nat) (f : Fact) : Bool :=
  match ir.node f.w with
  | some nd => readsOk f.w nd && ruleOk src T k f nd
  | none => false

/-- Fact `k` is there and passes. -/
def factOk (src ir : Ctx) (T : Trie Fact) (k : Nat) : Bool :=
  match T.get k with
  | some f => factAt src ir T k f
  | none => false

/-- The same for the `n` facts from number `lo`. -/
def factsOk (src ir : Ctx) (T : Trie Fact) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => factOk src ir T (lo + n) && factsOk src ir T lo n

/-- Every fact from `lo` up to `hi` is checked. -/
def Covered (src ir : Ctx) (T : Trie Fact) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → factOk src ir T k = true

theorem covered_of {src ir : Ctx} {T : Trie Fact} {lo : Nat} :
    ∀ {n : Nat}, factsOk src ir T lo n = true → Covered src ir T lo (lo + n)
  | 0, _ => fun k h1 h2 => absurd h2 (by omega)
  | n + 1, h => by
      simp only [factsOk, Bool.and_eq_true] at h
      intro k h1 h2
      by_cases hk : k = lo + n
      · rw [hk]; exact h.1
      · exact covered_of h.2 k h1 (by omega)

theorem Covered.append {src ir : Ctx} {T : Trie Fact} {a b c : Nat}
    (h1 : Covered src ir T a b) (h2 : Covered src ir T b c) : Covered src ir T a c := by
  intro k hk1 hk2
  by_cases hb : k < b
  · exact h1 k hk1 hb
  · exact h2 k (by omega) hk2

/-- What a fact says: its tag, over the source kernel `g`, describes the value
    of its node in the lowered kernel `ir`, which has no loop and no parameter. -/
def Fact.Holds (cd : Calldata) (L : Loops) (env : Env) (g ir : List Node) (f : Fact) : Prop :=
  TagOk cd L env g f.tag (den cd noLoops noEnv ir f.w)

/-- One rule: a fact that follows from facts that hold, holds. -/
theorem rule_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {src : Ctx}
    (hg : CtxOk g src) (hcd : ∀ o, cd o < W) {T : Trie Fact} {k : Nat} {f : Fact} {nd : Node}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds cd L env g ir)
    (hnd : nodeAt ir f.w = some nd) (hreads : readsOk f.w nd = true) (h : ruleOk src T k f nd = true) :
    f.Holds cd L env g ir := by
  obtain ⟨w, tag, pre⟩ := f
  have hP : P ≠ 0 := Nat.pos_iff_ne_zero.mp P_pos
  simp only [Fact.Holds]
  simp only at hnd hreads
  unfold ruleOk at h
  simp only at h
  split at h
  -- A calldata word.
  · rename_i o o'
    have ho : o = o' := by simpa using h
    subst ho
    exact den_word cd noLoops noEnv ir hnd
  -- A number.
  · rename_i v v'
    have hv : v = v' := by simpa using h
    subst hv
    exact den_num cd noLoops noEnv ir hnd
  -- ADD.
  · rename_i x y r b i j
    split at h
    · rename_i fx fy sx sy hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hx, hy⟩, hok⟩, hlt⟩, hroom⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      simp only [Fact.Holds] at hax hay
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨la, lb, hor⟩ := okPair_sound hg hcd hax hay hok
      have hv : den cd noLoops noEnv ir w =
          (den cd noLoops noEnv ir x + den cd noLoops noEnv ir y) % W := by
        rw [den_op cd noLoops noEnv ir hnd (allBelowB_sound _ hreads)]; rfl
      have hsum : den cd noLoops noEnv ir x + den cd noLoops noEnv ir y < W := by omega
      rw [hv, Nat.mod_eq_of_lt hsum]
      refine ⟨?_, by omega⟩
      rw [den_add cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.add_mod]
      rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, Nat.add_comm]
    · cases h
  -- ADDMOD by p.
  · rename_i x y p r b i j q
    split at h
    · rename_i fx fy fp sx sy hfx hfy hfp hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hp⟩, hlit⟩, hok⟩, hlt⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      have hap := hpre q fp hfp
      simp only [Fact.Holds] at hax hay hap
      rw [hx] at hax
      rw [hy] at hay
      rw [hp, hlit] at hap
      have hpv : den cd noLoops noEnv ir p = P := hap
      obtain ⟨_, _, hor⟩ := okPair_sound hg hcd hax hay hok
      have hv : den cd noLoops noEnv ir w =
          (den cd noLoops noEnv ir x + den cd noLoops noEnv ir y) % P := by
        rw [den_op cd noLoops noEnv ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod, den_add cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.add_mod]
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, Nat.add_comm]
      · have := Nat.mod_lt (den cd noLoops noEnv ir x + den cd noLoops noEnv ir y) P_pos
        omega
    · cases h
  -- MULMOD by p.
  · rename_i x y p r b i j q
    split at h
    · rename_i fx fy fp sx sy hfx hfy hfp hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hp⟩, hlit⟩, hok⟩, hlt⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hay := hpre j fy hfy
      have hap := hpre q fp hfp
      simp only [Fact.Holds] at hax hay hap
      rw [hx] at hax
      rw [hy] at hay
      rw [hp, hlit] at hap
      have hpv : den cd noLoops noEnv ir p = P := hap
      obtain ⟨_, _, hor⟩ := okPair_sound hg hcd hax hay hok
      have hv : den cd noLoops noEnv ir w =
          (den cd noLoops noEnv ir x * den cd noLoops noEnv ir y) % P := by
        rw [den_op cd noLoops noEnv ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod, den_mul cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.mul_mod]
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, Nat.mul_comm]
      · have := Nat.mod_lt (den cd noLoops noEnv ir x * den cd noLoops noEnv ir y) P_pos
        omega
    · cases h
  -- MOD by p.
  · rename_i x p r b i q
    split at h
    · rename_i fx fp hfx hfp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hx, hp⟩, hlit⟩, hstands⟩, hb⟩ := h
      have hax := hpre i fx hfx
      have hap := hpre q fp hfp
      simp only [Fact.Holds] at hax hap
      rw [hx] at hax
      rw [hp, hlit] at hap
      have hpv : den cd noLoops noEnv ir p = P := hap
      obtain ⟨hval, _⟩ := tagIs_sound hg hcd hax hstands
      have hv : den cd noLoops noEnv ir w = den cd noLoops noEnv ir x % P := by
        rw [den_op cd noLoops noEnv ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨by rw [Nat.mod_mod]; exact hval, ?_⟩
      have := Nat.mod_lt (den cd noLoops noEnv ir x) P_pos
      omega
    · cases h
  · cases h

/-- Checked facts hold: each by the rule it passed, from the facts before it. -/
theorem facts_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) (hcd : ∀ o, cd o < W) {T : Trie Fact} {n : Nat}
    (h : Covered src ic T 0 n) :
    ∀ (k : Nat), k < n → ∀ f, T.get k = some f → f.Holds cd L env g ir := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk f hf
    have hok := h k (Nat.zero_le k) hk
    unfold factOk at hok
    rw [hf] at hok
    simp only [factAt] at hok
    split at hok
    · rename_i nd hnd
      simp only [Bool.and_eq_true] at hok
      refine rule_sound hg hcd (fun i f' hp => ?_) (ctx_node hi hnd) hok.1 hok.2
      unfold prem at hp
      split at hp
      · rename_i hik
        exact ih i hik (by omega) f' hp
      · cases hp
    · cases hok

/-- Each output of the lowered kernel is exactly the source output it is
    paired with: fact `k` of the pair says so. -/
def outsOk (src : Ctx) (T : Trie Fact) (n : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | o :: os, w :: ws, k :: ks =>
    (match (if k < n then T.get k else none) with
      | some f => f.w == w && exactIs src f.tag o
      | none => false) && outsOk src T n os ws ks
  | _, _, _ => false

/-- REFINEMENT, for a kernel in a straight line: with every fact checked and
    the outputs paired, the lowered kernel returns what the source kernel
    returns. -/
theorem refine_outs {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) (hcd : ∀ o, cd o < W) {T : Trie Fact} {n : Nat}
    (h : Covered src ic T 0 n) :
    ∀ (outs irOuts ks : List Nat), outsOk src T n outs irOuts ks = true →
      irOuts.map (den cd noLoops noEnv ir) = outs.map (den cd L env g)
  | [], [], [], _ => rfl
  | o :: os, w :: ws, k :: ks, ho => by
      simp only [outsOk, Bool.and_eq_true] at ho
      obtain ⟨hone, hrest⟩ := ho
      have ih := refine_outs (L := L) (env := env) hg hi hcd h os ws ks hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        split at hf
        · rename_i hk
          have hholds := facts_sound (L := L) (env := env) hg hi hcd h k hk f hf
          simp only [Fact.Holds] at hholds
          rw [hone.1] at hholds
          obtain ⟨e, _⟩ := exactIs_sound hg hcd hholds hone.2
          simp only [List.map, e, ih]
        · cases hf
      · cases hone
  | [], _ :: _, _, ho => by simp [outsOk] at ho
  | [], [], _ :: _, ho => by simp [outsOk] at ho
  | _ :: _, [], _, ho => by simp [outsOk] at ho
  | _ :: _, _ :: _, [], ho => by simp [outsOk] at ho

end Adder

/-- info: 'Adder.refine_outs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.refine_outs
