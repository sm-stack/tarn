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

A branch and a requirement keep their place: an `ite` of the lowered kernel
stands for an `ite` of the source, and the requirements are paired like the
outputs.

Not here yet: loops; rules that fold constants or share work; a source side
that is more than one node.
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

/-- The facts `pre` say the lowered nodes `xs` are exactly the source nodes
    `ss`, one for one. -/
def exactArgs (src : Ctx) (T : Trie Fact) (k : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | x :: xs, s :: ss, i :: pre =>
    (match prem T k i with
      | some f => f.w == x && exactIs src f.tag s
      | none => false) && exactArgs src T k xs ss pre
  | _, _, _ => false

/-- The fact about lowered node `nd` follows from the facts it names. `src` is
    the context of the source kernel. A calldata word and a number are what
    they are. An ADD stands for a field sum if its operands stand for the
    summands and their bounds leave room below 2^256; an ADDMOD or a MULMOD
    by p stands for the sum or the product, reduced; a MOD by p stands for
    what its operand stands for, reduced; p minus a word that is at most p
    stands for a negation. An instruction on exact words stands for the same
    instruction of the source. An `ite` stands for an `ite` whose condition
    it has exactly: as a residue if its arms are residues, exactly if they
    are exact. -/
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
  | .op .sub [p, x], .val r b, [q, i] =>
    match prem T k q, prem T k i, src.node r with
    | some fp, some fx, some (.neg sy) =>
      fp.w == p && fx.w == x && decide (fp.tag = .lit P) && tagIs src fx.tag sy && decide (sy < r) &&
        decide (bnd fx.tag ≤ P) && b == P
    | _, _, _ => false
  | .op o args, .is r, pre =>
    match src.node r with
    | some (.op o' sargs) =>
      decide (o = o') && exactArgs src T k args sargs pre && allBelowB r sargs && decide (sargs.length = o.arity)
    | _ => false
  | .ite c x y, .val r b, [ic, ix, iy] =>
    match prem T k ic, prem T k ix, prem T k iy, src.node r with
    | some fc, some fx, some fy, some (.ite sc sx sy) =>
      fc.w == c && fx.w == x && fy.w == y && exactIs src fc.tag sc && tagIs src fx.tag sx &&
        tagIs src fy.tag sy && decide (sc < r ∧ sx < r ∧ sy < r) && decide (bnd fx.tag ≤ b ∧ bnd fy.tag ≤ b)
    | _, _, _, _ => false
  | .ite c x y, .is r, [ic, ix, iy] =>
    match prem T k ic, prem T k ix, prem T k iy, src.node r with
    | some fc, some fx, some fy, some (.ite sc sx sy) =>
      fc.w == c && fx.w == x && fy.w == y && exactIs src fc.tag sc && exactIs src fx.tag sx &&
        exactIs src fy.tag sy && decide (sc < r ∧ sx < r ∧ sy < r)
    | _, _, _, _ => false
  | _, _, _ => false

/-- The nodes an `op` or an `ite` reads come before it. -/
def readsOk (w : Nat) : Node → Bool
  | .op _ args => allBelowB w args
  | .ite c x y => decide (c < w ∧ x < w ∧ y < w)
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

theorem exactArgs_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {src : Ctx}
    (hg : CtxOk g src) (hcd : ∀ o, cd o < W) {T : Trie Fact} {k : Nat}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds cd L env g ir) :
    ∀ (xs ss pre : List Nat), exactArgs src T k xs ss pre = true →
      xs.map (den cd noLoops noEnv ir) = ss.map (den cd L env g) ∧
        ∀ v, v ∈ ss.map (den cd L env g) → v < W
  | [], [], [], _ => ⟨rfl, fun v hv => by simp at hv⟩
  | x :: xs, s :: ss, i :: pre, h => by
      simp only [exactArgs, Bool.and_eq_true] at h
      obtain ⟨hone, hrest⟩ := h
      obtain ⟨ih, hlt⟩ := exactArgs_sound hg hcd hpre xs ss pre hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        have hh := hpre i f hf
        simp only [Fact.Holds] at hh
        rw [hone.1] at hh
        obtain ⟨e, l⟩ := exactIs_sound hg hcd hh hone.2
        refine ⟨by simp only [List.map, e, ih], ?_⟩
        intro v hv
        simp only [List.map, List.mem_cons] at hv
        rcases hv with rfl | hv
        · rw [← e]; exact l
        · exact hlt v hv
      · cases hone
  | [], _ :: _, _, h => by simp [exactArgs] at h
  | [], [], _ :: _, h => by simp [exactArgs] at h
  | _ :: _, [], _, h => by simp [exactArgs] at h
  | _ :: _, _ :: _, [], h => by simp [exactArgs] at h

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
  -- p minus a word: a negation.
  · rename_i p x r b q i
    split at h
    · rename_i fp fx sy hfp hfx hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hp, hx⟩, hlit⟩, hstands⟩, hlt⟩, hle⟩, hb⟩ := h
      have hap := hpre q fp hfp
      have hax := hpre i fx hfx
      simp only [Fact.Holds] at hap hax
      rw [hx] at hax
      rw [hp, hlit] at hap
      have hpv : den cd noLoops noEnv ir p = P := hap
      obtain ⟨hval, hbound⟩ := tagIs_sound hg hcd hax hstands
      have hv : den cd noLoops noEnv ir w = (P + W - den cd noLoops noEnv ir x) % W := by
        rw [den_op cd noLoops noEnv ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv]
      rw [hv, hb]
      exact neg_ok (den_neg cd L env g (ctx_node hg hn) hlt) hval (Nat.le_trans hbound hle)
    · cases h
  -- An instruction on exact words.
  · rename_i _ o args r
    split at h
    · rename_i o' sargs hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨ho, hargs⟩, hbelow⟩, hlen⟩ := h
      subst ho
      obtain ⟨hmap, hlt⟩ := exactArgs_sound hg hcd hpre args sargs pre hargs
      have hv : den cd noLoops noEnv ir w = den cd L env g r := by
        rw [den_op cd noLoops noEnv ir hnd (allBelowB_sound _ hreads),
          den_op cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow), hmap]
      refine ⟨hv, ?_⟩
      rw [hv, den_op cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)]
      exact Op.eval_lt o (by simpa using hlen) hlt
    · cases h
  -- An `ite` of residues.
  · rename_i c x y r b ic ix iy
    split at h
    · rename_i fc fx fy sc sx sy hfc hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hc, hx⟩, hy⟩, hcond⟩, hsx⟩, hsy⟩, hlt⟩, hb⟩ := h
      have hac := hpre ic fc hfc
      have hax := hpre ix fx hfx
      have hay := hpre iy fy hfy
      simp only [Fact.Holds] at hac hax hay
      rw [hc] at hac
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨ec, _⟩ := exactIs_sound hg hcd hac hcond
      obtain ⟨vx, lx⟩ := tagIs_sound hg hcd hax hsx
      obtain ⟨vy, ly⟩ := tagIs_sound hg hcd hay hsy
      simp only [readsOk, decide_eq_true_eq] at hreads
      have hs := den_ite cd L env g (ctx_node hg hn) hlt.1 hlt.2.1 hlt.2.2
      rw [den_ite cd noLoops noEnv ir hnd hreads.1 hreads.2.1 hreads.2.2, ec]
      by_cases hz : den cd L env g sc = 0
      · rw [if_pos hz]
        rw [if_pos hz] at hs
        exact ⟨by rw [hs]; exact vy, Nat.le_trans ly hb.2⟩
      · rw [if_neg hz]
        rw [if_neg hz] at hs
        exact ⟨by rw [hs]; exact vx, Nat.le_trans lx hb.1⟩
    · cases h
  -- An `ite` of exact words.
  · rename_i c x y r ic ix iy
    split at h
    · rename_i fc fx fy sc sx sy hfc hfx hfy hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hc, hx⟩, hy⟩, hcond⟩, hsx⟩, hsy⟩, hlt⟩ := h
      have hac := hpre ic fc hfc
      have hax := hpre ix fx hfx
      have hay := hpre iy fy hfy
      simp only [Fact.Holds] at hac hax hay
      rw [hc] at hac
      rw [hx] at hax
      rw [hy] at hay
      obtain ⟨ec, _⟩ := exactIs_sound hg hcd hac hcond
      obtain ⟨ex, lx⟩ := exactIs_sound hg hcd hax hsx
      obtain ⟨ey, ly⟩ := exactIs_sound hg hcd hay hsy
      simp only [readsOk, decide_eq_true_eq] at hreads
      have hs := den_ite cd L env g (ctx_node hg hn) hlt.1 hlt.2.1 hlt.2.2
      rw [den_ite cd noLoops noEnv ir hnd hreads.1 hreads.2.1 hreads.2.2, ec]
      by_cases hz : den cd L env g sc = 0
      · rw [if_pos hz]
        rw [if_pos hz] at hs
        exact ⟨by rw [hs]; exact ey, ly⟩
      · rw [if_neg hz]
        rw [if_neg hz] at hs
        exact ⟨by rw [hs]; exact ex, lx⟩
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

/-- Each requirement of the lowered kernel is exactly the source requirement
    it is paired with, and reverts with the same data. -/
def reqsOk (src : Ctx) (T : Trie Fact) (n : Nat) :
    List (Nat × List Nat) → List (Nat × List Nat) → List Nat → Bool
  | [], [], [] => true
  | (r, d) :: rs, (w, d') :: ws, k :: ks =>
    decide (d = d') &&
      (match (if k < n then T.get k else none) with
        | some f => f.w == w && exactIs src f.tag r
        | none => false) && reqsOk src T n rs ws ks
  | _, _, _ => false

/-- REFINEMENT, with requirements: the lowered kernel reverts where the source
    does, with the same data, and returns what it returns where it does not. -/
theorem refine_outcome {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) (hcd : ∀ o, cd o < W) {T : Trie Fact} {n : Nat}
    (h : Covered src ic T 0 n) {outs irOuts ks : List Nat} (ho : outsOk src T n outs irOuts ks = true) :
    ∀ (reqs irReqs : List (Nat × List Nat)) (js : List Nat), reqsOk src T n reqs irReqs js = true →
      outcomeOf cd noLoops noEnv ir irOuts irReqs = outcomeOf cd L env g outs reqs
  | [], [], [], _ => by
      simp only [outcomeOf]
      rw [refine_outs (L := L) (env := env) hg hi hcd h outs irOuts ks ho]
  | (r, d) :: rs, (w, d') :: ws, k :: js, hr => by
      simp only [reqsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hd, hone⟩, hrest⟩ := hr
      have ih := refine_outcome (L := L) (env := env) hg hi hcd h ho rs ws js hrest
      subst hd
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        split at hf
        · rename_i hk
          have hholds := facts_sound (L := L) (env := env) hg hi hcd h k hk f hf
          simp only [Fact.Holds] at hholds
          rw [hone.1] at hholds
          obtain ⟨e, _⟩ := exactIs_sound hg hcd hholds hone.2
          simp only [outcomeOf, e, ih]
        · cases hf
      · cases hone
  | [], _ :: _, _, hr => by simp [reqsOk] at hr
  | [], [], _ :: _, hr => by simp [reqsOk] at hr
  | _ :: _, [], _, hr => by simp [reqsOk] at hr
  | (_, _) :: _, (_, _) :: _, [], hr => by simp [reqsOk] at hr

end Adder

/-- info: 'Adder.refine_outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.refine_outcome
