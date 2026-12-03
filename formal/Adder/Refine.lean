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

A loop keeps its place too. The lowered kernel carries the state as words
(`wvar`, `wloop`) where the source carries residues (`var`, `loop`), and the
certificate gives a bound for each component. A body's facts start from "a
component is congruent to the source's and within its bound" and must end
there for the next state (`bodyOk`); then the same holds after any number of
turns (`turns_rel`), which is the fact about a `wloop` node.

Not here yet: rules that fold constants or share work; a source side that is
more than one node.
-/
import Adder.Sound

namespace Adder

/-! ### A word that stands for a field element -/

/-- Node `x` is some word read as a field element, and the tagged word is exactly that word. -/
def viaWord (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match c.node x with
  | some (.ofWord y) => decide (y < x) && exactIs c t y
  | _ => false

/-- The tagged word stands for node `x` as a field element: it is congruent to it. -/
def tagIs (c : Ctx) (t : Tag) (x : Nat) : Bool :=
  match t with
  | .val i _ => i == x || viaWord c t x
  | .lit k =>
    match c.node x with
    | some (.const k') => k' == k
    | some (.ofWord y) => decide (y < x) && exactIs c t y
    | _ => false
  | .word o =>
    match c.node x with
    | some (.input o') => o' == o
    | some (.ofWord y) => decide (y < x) && exactIs c t y
    | _ => false
  | .is _ => viaWord c t x
  | _ => false

def okPair (c : Ctx) (a b : Tag) (x y : Nat) : Bool :=
  (tagIs c a x && tagIs c b y) || (tagIs c a y && tagIs c b x)

theorem viaWord_sound {cd : Calldata} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {t : Tag} {v x : Nat} (ht : TagOk cd L env g t v) (h : viaWord c t x = true) :
    v % P = den cd L env g x := by
  unfold viaWord at h
  split at h
  · rename_i y hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hy, hex⟩ := h
    rw [den_ofWord cd L env g (ctx_node hc hn) hy, (exactIs_sound hc hcd ht hex).1]
  · cases h

theorem tagIs_sound {cd : Calldata} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) (hcd : ∀ o, cd o < W)
    {t : Tag} {v x : Nat} (ht : TagOk cd L env g t v) (h : tagIs c t x = true) :
    v % P = den cd L env g x ∧ v ≤ bnd t := by
  refine ⟨?_, tag_bound hcd ht⟩
  cases t with
  | val i b =>
    simp only [tagIs, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ht.1
    · exact viaWord_sound hc hcd ht h
  | lit k =>
    have hv : v = k := ht
    simp only [tagIs] at h
    split at h
    · rename_i k' hk
      have : k' = k := by simpa using h
      subst this
      rw [den_const cd L env g (ctx_node hc hk), hv]
    · rename_i y hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [den_ofWord cd L env g (ctx_node hc hn) h.1, (exactIs_sound hc hcd ht h.2).1]
    · cases h
  | word o =>
    have hv : v = cd o := ht
    simp only [tagIs] at h
    split at h
    · rename_i o' ho
      have : o' = o := by simpa using h
      subst this
      rw [den_input cd L env g (ctx_node hc ho), hv]
    · rename_i y hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [den_ofWord cd L env g (ctx_node hc hn) h.1, (exactIs_sound hc hcd ht h.2).1]
    · cases h
  | is i => exact viaWord_sound hc hcd ht (by simpa [tagIs] using h)
  | exact k => simp [tagIs] at h
  | pos k => simp [tagIs] at h
  | pred k => simp [tagIs] at h
  | slot k mask scale base => simp [tagIs] at h

/-- Both operands stand for the two nodes read, in one order or the other. -/
theorem okPair_sound {cd : Calldata} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {a b : Tag} {va vb x y : Nat}
    (hcd : ∀ o, cd o < W)
    (ha : TagOk cd L env g a va) (hb : TagOk cd L env g b vb) (h : okPair c a b x y = true) :
    va ≤ bnd a ∧ vb ≤ bnd b ∧
      ((va % P = den cd L env g x ∧ vb % P = den cd L env g y) ∨ (va % P = den cd L env g y ∧ vb % P = den cd L env g x)) := by
  simp only [okPair, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ⟨e1, b1⟩ := tagIs_sound hc hcd ha h1
    have ⟨e2, b2⟩ := tagIs_sound hc hcd hb h2
    exact ⟨b1, b2, Or.inl ⟨e1, e2⟩⟩
  · have ⟨e1, b1⟩ := tagIs_sound hc hcd ha h1
    have ⟨e2, b2⟩ := tagIs_sound hc hcd hb h2
    exact ⟨b1, b2, Or.inr ⟨e1, e2⟩⟩

/-- p - y is the field element -y, while y is at most p. -/
theorem neg_ok {cd : Calldata} {L : Loops} {env : Env} {g : List Node} {r y vb : Nat}
    (hden : den cd L env g r = (P - den cd L env g y % P) % P)
    (hval : vb % P = den cd L env g y) (hvb : vb ≤ P) :
    TagOk cd L env g (.val r P) ((P + W - vb) % W) := by
  have hW := P_lt_W
  have e : P + W - vb = (P - vb) + W := by omega
  have hsub : (P + W - vb) % W = P - vb := by
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [hsub]; omega⟩
  rw [hsub, hden, ← hval, Nat.mod_mod]
  rcases Nat.lt_or_eq_of_le hvb with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
  · subst heq
    simp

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

/-- What the rules about a loop are checked against: where the facts are
    about a loop's body, the bound of each component of its state, and where
    they are about a kernel, for each of its loop bodies those bounds and the
    number of the source's body it stands for. Two bodies of the kernel of
    words may stand for one of the source: a loop is lowered for the bounds
    it starts from. -/
structure Frame where
  inv : List Nat
  invs : List (List Nat × Nat)

/-- The facts `pre` say the lowered nodes `xs` stand for the source nodes `ss`,
    one for one, each within its bound of `inv`. -/
def initsOk (src : Ctx) (T : Trie Fact) (k : Nat) : List Nat → List Nat → List Nat → List Nat → Bool
  | [], [], [], [] => true
  | b :: inv, x :: xs, s :: ss, i :: pre =>
    (match prem T k i with
      | some f => f.w == x && tagIs src f.tag s && decide (bnd f.tag ≤ b)
      | none => false) && initsOk src T k inv xs ss pre
  | _, _, _, _ => false

/-- The fact about lowered node `nd` follows from the facts it names. `src` is
    the context of the source kernel. A calldata word and a number are what
    they are. An ADD stands for a field sum if its operands stand for the
    summands and their bounds leave room below 2^256; an ADDMOD or a MULMOD
    by p stands for the sum or the product, reduced; a MOD by p stands for
    what its operand stands for, reduced; p minus a word that is at most p
    stands for a negation. An instruction on exact words stands for the same
    instruction of the source. An `ite` stands for an `ite` whose condition
    it has exactly: as a residue if its arms are residues, exactly if they
    are exact. In a loop's body, a component of the state stands for the
    source's within the frame's bound, and an entry of a table read by the
    turns left is the source's entry. In a kernel, a component of the state
    a loop ends in stands for the source's, within the bound, if the values
    the loop starts from stand for the source's within theirs. -/
def ruleOk (F : Frame) (src : Ctx) (T : Trie Fact) (k : Nat) (f : Fact) (nd : Node) : Bool :=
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
  | .wvar j, .val r b, [] =>
    match src.node r with
    | some (.var j') => j == j' && decide (nth? F.inv j = some b)
    | _ => false
  | .pick table mask j, .val r b, [] =>
    match src.node r with
    | some (.pick table' mask' j') =>
      decide (table = table') && mask == mask' && j == j' && j == F.inv.length && b == P - 1
    | _ => false
  | .wloop lb count init j, .val r b, pre =>
    match src.node r, nth? F.invs lb with
    | some (.loop lb' count' sinit j'), some (inv, sb) =>
      sb == lb' && count == count' && j == j' && initsOk src T k inv init sinit pre &&
        allBelowB r sinit && decide (nth? inv j = some b)
    | _, _ => false
  | _, _, _ => false

/-- The nodes an `op`, an `ite` or a `wloop` reads come before it. -/
def readsOk (w : Nat) : Node → Bool
  | .op _ args => allBelowB w args
  | .ite c x y => decide (c < w ∧ x < w ∧ y < w)
  | .wloop _ _ init _ => allBelowB w init
  | _ => true

/-- `f`, taken as fact number `k`, is about a node of the lowered kernel `ir`
    and follows from the facts before it. -/
def factAt (F : Frame) (src ir : Ctx) (T : Trie Fact) (k : Nat) (f : Fact) : Bool :=
  match ir.node f.w with
  | some nd => readsOk f.w nd && ruleOk F src T k f nd
  | none => false

/-- Fact `k` is there and passes. -/
def factOk (F : Frame) (src ir : Ctx) (T : Trie Fact) (k : Nat) : Bool :=
  match T.get k with
  | some f => factAt F src ir T k f
  | none => false

/-- The same for the `n` facts from number `lo`. -/
def factsOk (F : Frame) (src ir : Ctx) (T : Trie Fact) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => factOk F src ir T (lo + n) && factsOk F src ir T lo n

/-- Every fact from `lo` up to `hi` is checked. -/
def Covered (F : Frame) (src ir : Ctx) (T : Trie Fact) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → factOk F src ir T k = true

theorem covered_of {F : Frame} {src ir : Ctx} {T : Trie Fact} {lo : Nat} :
    ∀ {n : Nat}, factsOk F src ir T lo n = true → Covered F src ir T lo (lo + n)
  | 0, _ => fun k h1 h2 => absurd h2 (by omega)
  | n + 1, h => by
      simp only [factsOk, Bool.and_eq_true] at h
      intro k h1 h2
      by_cases hk : k = lo + n
      · rw [hk]; exact h.1
      · exact covered_of h.2 k h1 (by omega)

theorem Covered.append {F : Frame} {src ir : Ctx} {T : Trie Fact} {a b c : Nat}
    (h1 : Covered F src ir T a b) (h2 : Covered F src ir T b c) : Covered F src ir T a c := by
  intro k hk1 hk2
  by_cases hb : k < b
  · exact h1 k hk1 hb
  · exact h2 k (by omega) hk2

/-- What a fact says: its tag, over the source kernel `g` with its loops and
    parameters, describes the value of its node in the lowered kernel `ir`
    with its own. -/
def Fact.Holds (cd : Calldata) (L : Loops) (env : Env) (g : List Node) (Li : Loops) (envi : Env)
    (ir : List Node) (f : Fact) : Prop :=
  TagOk cd L env g f.tag (den cd Li envi ir f.w)

/-- Two states of a loop, the lowered kernel's and the source's: each
    component is congruent to the source's and within its bound. -/
def StateRel (inv σi σs : List Nat) : Prop :=
  ∀ j b, nth? inv j = some b → nth σi j % P = nth σs j % P ∧ nth σi j ≤ b

/-- The parameters of a body in the two kernels: the state as in `StateRel`,
    and the same number of turns left. -/
def EnvRel (inv : List Nat) (envi envs : Env) : Prop :=
  (∀ j b, nth? inv j = some b → envi j % P = envs j % P ∧ envi j ≤ b) ∧ envi inv.length = envs inv.length

/-- The loops of the two kernels: from related states, any number of turns
    of body `b` and of the source's body it stands for end in related states. -/
def LoopsRel (invs : List (List Nat × Nat)) (Li Ls : Loops) : Prop :=
  ∀ b inv sb, nth? invs b = some (inv, sb) →
    ∀ r σi σs, StateRel inv σi σs → StateRel inv (Li b r σi) (Ls sb r σs)

/-- A kernel has no parameters. -/
theorem EnvRel.none : EnvRel [] noEnv noEnv :=
  ⟨fun j b h => by simp [nth?] at h, rfl⟩

/-- A kernel with no loop. -/
theorem LoopsRel.nil (Li Ls : Loops) : LoopsRel [] Li Ls :=
  fun b inv sb h => by simp [nth?] at h

/-- A body has no loop inside. -/
theorem LoopsRel.same (invs : List (List Nat × Nat)) : LoopsRel invs noLoops noLoops :=
  fun _ _ _ _ _ _ _ h => h

theorem exactArgs_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src : Ctx}
    (hg : CtxOk g src) (hcd : ∀ o, cd o < W) {T : Trie Fact} {k : Nat}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds cd L env g Li envi ir) :
    ∀ (xs ss pre : List Nat), exactArgs src T k xs ss pre = true →
      xs.map (den cd Li envi ir) = ss.map (den cd L env g) ∧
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

theorem initsOk_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env}
    {src : Ctx} (hg : CtxOk g src) (hcd : ∀ o, cd o < W) {T : Trie Fact} {k : Nat}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds cd L env g Li envi ir) :
    ∀ (inv xs ss pre : List Nat), initsOk src T k inv xs ss pre = true →
      StateRel inv (xs.map (den cd Li envi ir)) (ss.map (den cd L env g))
  | [], [], [], [], _ => fun j b hj => by simp [nth?] at hj
  | b0 :: inv, x :: xs, s :: ss, i :: pre, h => by
      simp only [initsOk, Bool.and_eq_true] at h
      obtain ⟨hone, hrest⟩ := h
      have ih := initsOk_sound hg hcd hpre inv xs ss pre hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hone
        obtain ⟨⟨hw, hstands⟩, hle⟩ := hone
        have hh := hpre i f hf
        simp only [Fact.Holds] at hh
        rw [hw] at hh
        obtain ⟨e, l⟩ := tagIs_sound hg hcd hh hstands
        intro j b hj
        cases j with
        | zero =>
          have hb : b0 = b := by simpa [nth?] using hj
          subst hb
          simp only [List.map, nth]
          exact ⟨by rw [← e, Nat.mod_mod], Nat.le_trans l hle⟩
        | succ j =>
          have hj' : nth? inv j = some b := by simpa [nth?] using hj
          simpa [nth] using ih j b hj'
      · cases hone
  | [], _ :: _, _, _, h => by simp [initsOk] at h
  | [], [], _ :: _, _, h => by simp [initsOk] at h
  | [], [], [], _ :: _, h => by simp [initsOk] at h
  | _ :: _, [], _, _, h => by simp [initsOk] at h
  | _ :: _, _ :: _, [], _, h => by simp [initsOk] at h
  | _ :: _, _ :: _, _ :: _, [], h => by simp [initsOk] at h

/-- One rule: a fact that follows from facts that hold, holds. -/
theorem rule_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src : Ctx}
    (hg : CtxOk g src) (hcd : ∀ o, cd o < W) {F : Frame} (hE : EnvRel F.inv envi env)
    (hL : LoopsRel F.invs Li L) {T : Trie Fact} {k : Nat} {f : Fact} {nd : Node}
    (hpre : ∀ i f', prem T k i = some f' → f'.Holds cd L env g Li envi ir)
    (hnd : nodeAt ir f.w = some nd) (hreads : readsOk f.w nd = true) (h : ruleOk F src T k f nd = true) :
    f.Holds cd L env g Li envi ir := by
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
    exact den_word cd Li envi ir hnd
  -- A number.
  · rename_i v v'
    have hv : v = v' := by simpa using h
    subst hv
    exact den_num cd Li envi ir hnd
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
      have hv : den cd Li envi ir w =
          (den cd Li envi ir x + den cd Li envi ir y) % W := by
        rw [den_op cd Li envi ir hnd (allBelowB_sound _ hreads)]; rfl
      have hsum : den cd Li envi ir x + den cd Li envi ir y < W := by omega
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
      have hpv : den cd Li envi ir p = P := hap
      obtain ⟨_, _, hor⟩ := okPair_sound hg hcd hax hay hok
      have hv : den cd Li envi ir w =
          (den cd Li envi ir x + den cd Li envi ir y) % P := by
        rw [den_op cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod, den_add cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.add_mod]
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, Nat.add_comm]
      · have := Nat.mod_lt (den cd Li envi ir x + den cd Li envi ir y) P_pos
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
      have hpv : den cd Li envi ir p = P := hap
      obtain ⟨_, _, hor⟩ := okPair_sound hg hcd hax hay hok
      have hv : den cd Li envi ir w =
          (den cd Li envi ir x * den cd Li envi ir y) % P := by
        rw [den_op cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_mod, den_mul cd L env g (ctx_node hg hn) hlt.1 hlt.2, Nat.mul_mod]
        rcases hor with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · rw [e1, e2, Nat.mul_comm]
      · have := Nat.mod_lt (den cd Li envi ir x * den cd Li envi ir y) P_pos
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
      have hpv : den cd Li envi ir p = P := hap
      obtain ⟨hval, _⟩ := tagIs_sound hg hcd hax hstands
      have hv : den cd Li envi ir w = den cd Li envi ir x % P := by
        rw [den_op cd Li envi ir hnd (allBelowB_sound _ hreads)]
        simp [Op.eval, hpv, hP]
      rw [hv, hb]
      refine ⟨by rw [Nat.mod_mod]; exact hval, ?_⟩
      have := Nat.mod_lt (den cd Li envi ir x) P_pos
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
      have hpv : den cd Li envi ir p = P := hap
      obtain ⟨hval, hbound⟩ := tagIs_sound hg hcd hax hstands
      have hv : den cd Li envi ir w = (P + W - den cd Li envi ir x) % W := by
        rw [den_op cd Li envi ir hnd (allBelowB_sound _ hreads)]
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
      have hv : den cd Li envi ir w = den cd L env g r := by
        rw [den_op cd Li envi ir hnd (allBelowB_sound _ hreads),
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
      rw [den_ite cd Li envi ir hnd hreads.1 hreads.2.1 hreads.2.2, ec]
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
      rw [den_ite cd Li envi ir hnd hreads.1 hreads.2.1 hreads.2.2, ec]
      by_cases hz : den cd L env g sc = 0
      · rw [if_pos hz]
        rw [if_pos hz] at hs
        exact ⟨by rw [hs]; exact ey, ly⟩
      · rw [if_neg hz]
        rw [if_neg hz] at hs
        exact ⟨by rw [hs]; exact ex, lx⟩
    · cases h
  -- A component of a loop's state, in its body.
  · rename_i j r b
    split at h
    · rename_i j' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨hj, hb⟩ := h
      subst hj
      rw [den_wvar cd Li envi ir hnd]
      obtain ⟨e, l⟩ := hE.1 j b hb
      exact ⟨by rw [den_var cd L env g (ctx_node hg hn)]; exact e, l⟩
    · cases h
  -- An entry of a table, read by the turns left.
  · rename_i table mask j r b
    split at h
    · rename_i table' mask' j' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ht, hm⟩, hj⟩, hsize⟩, hb⟩ := h
      subst ht hm hj
      have hctr : envi j = env j := by rw [hsize]; exact hE.2
      rw [den_pick cd Li envi ir hnd, hb, hctr]
      refine ⟨by rw [Nat.mod_mod, den_pick cd L env g (ctx_node hg hn)], ?_⟩
      have := Nat.mod_lt (nth table (Nat.land (env j) mask)) P_pos
      omega
    · cases h
  -- A component of the state a loop ends in.
  · rename_i lb count init j r b
    split at h
    · rename_i lb' count' sinit j' inv sb hn hinv
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hb', hc⟩, hj⟩, hinit⟩, hbelow⟩, hbound⟩ := h
      subst hb' hc hj
      have hrel := initsOk_sound hg hcd hpre inv init sinit pre hinit
      obtain ⟨e, l⟩ := hL lb inv sb hinv (cd count) _ _ hrel j b hbound
      rw [den_wloop cd Li envi ir hnd (allBelowB_sound _ hreads)]
      exact ⟨by rw [den_loop cd L env g (ctx_node hg hn) (allBelowB_sound _ hbelow)]; exact e, l⟩
    · cases h
  · cases h

/-- Checked facts hold: each by the rule it passed, from the facts before it. -/
theorem facts_sound {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) (hcd : ∀ o, cd o < W) {F : Frame} (hE : EnvRel F.inv envi env)
    (hL : LoopsRel F.invs Li L) {T : Trie Fact} {n : Nat}
    (h : Covered F src ic T 0 n) :
    ∀ (k : Nat), k < n → ∀ f, T.get k = some f → f.Holds cd L env g Li envi ir := by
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
      refine rule_sound hg hcd hE hL (fun i f' hp => ?_) (ctx_node hi hnd) hok.1 hok.2
      unfold prem at hp
      split at hp
      · rename_i hik
        exact ih i hik (by omega) f' hp
      · cases hp
    · cases hok

/-! ### A loop

A body is checked once, like the kernel: its facts start from the frame's
bounds on the state and `bodyOk` says the next state is within them again. -/

/-- The two bodies carry a state of as many components as there are bounds,
    and facts `ks` say each next value of the lowered body stands for the
    source's, within its bound. -/
def bodyOk (src : Ctx) (T : Trie Fact) (n : Nat) (inv snext inext ks : List Nat) : Bool :=
  decide (inext.length = inv.length) && decide (snext.length = inv.length) && initsOk src T n inv inext snext ks

theorem nth?_lt {α : Type} : ∀ (l : List α) (j : Nat) (b : α), nth? l j = some b → j < l.length
  | [], _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, j + 1, b, h => by
      have h' : nth? l j = some b := by simpa [nth?] using h
      have := nth?_lt l j b h'
      simp only [List.length_cons]
      omega

/-- Related states are related parameters of the body, with the same turns left. -/
theorem envRel_loop {inv σi σs : List Nat} (h : StateRel inv σi σs) (r : Nat) :
    EnvRel inv (loopEnv inv.length σi r) (loopEnv inv.length σs r) := by
  refine ⟨fun j b hj => ?_, by simp [loopEnv]⟩
  have hne : j ≠ inv.length := Nat.ne_of_lt (nth?_lt inv j b hj)
  simp only [loopEnv, hne, if_false]
  exact h j b hj

/-- One turn keeps the states related. -/
theorem turn_rel {cd : Calldata} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    (hcd : ∀ o, cd o < W) {F : Frame} {T : Trie Fact} {n : Nat} (h : Covered F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk src T n F.inv snext inext ks = true) (r : Nat)
    {σi σs : List Nat} (hσ : StateRel F.inv σi σs) :
    StateRel F.inv (turn cd ib inext inext.length r σi) (turn cd sb snext snext.length r σs) := by
  simp only [bodyOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨hli, hls⟩, hnext⟩ := hb
  rw [hli, hls]
  unfold turn
  refine initsOk_sound hg hcd (fun i f' hp => ?_) F.inv inext snext ks hnext
  unfold prem at hp
  split at hp
  · rename_i hin
    exact facts_sound hg hi hcd (envRel_loop hσ r) (LoopsRel.same F.invs) h i hin f' hp
  · cases hp

/-- LOOP, in the upper check: any number of turns keeps the states related. -/
theorem turns_rel {cd : Calldata} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    (hcd : ∀ o, cd o < W) {F : Frame} {T : Trie Fact} {n : Nat} (h : Covered F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk src T n F.inv snext inext ks = true) :
    ∀ (r : Nat) (σi σs : List Nat), StateRel F.inv σi σs →
      StateRel F.inv (turns cd ib inext inext.length r σi) (turns cd sb snext snext.length r σs)
  | 0, _, _, hσ => hσ
  | r + 1, _, _, hσ => by
      simp only [turns]
      exact turns_rel hg hi hcd h hb r _ _ (turn_rel hg hi hcd h hb (r + 1) hσ)

/-- What a checked body gives: its loop in the lowered kernel against the
    source's. -/
def BodyRel (cd : Calldata) (inv : List Nat) (BI BS : Body) : Prop :=
  ∀ r σi σs, StateRel inv σi σs →
    StateRel inv (turns cd BI.nodes BI.next BI.next.length r σi) (turns cd BS.nodes BS.next BS.next.length r σs)

theorem body_rel {cd : Calldata} {sb ib : List Node} {src ic : Ctx} (hg : CtxOk sb src) (hi : CtxOk ib ic)
    (hcd : ∀ o, cd o < W) {F : Frame} {T : Trie Fact} {n : Nat} (h : Covered F src ic T 0 n)
    {snext inext ks : List Nat} (hb : bodyOk src T n F.inv snext inext ks = true) :
    BodyRel cd F.inv ⟨ib, inext⟩ ⟨sb, snext⟩ :=
  fun r σi σs hσ => turns_rel hg hi hcd h hb r σi σs hσ

/-- Every body of the kernel of words is checked against the body of the
    source, among `Bs`, that the bounds name for it. -/
def BodiesRel (cd : Calldata) (Bs : List Body) : List (List Nat × Nat) → List Body → Prop
  | [], _ => True
  | (inv, sb) :: invs, BI :: Bi => (∃ BS, bodyAt Bs sb = some BS ∧ BodyRel cd inv BI BS) ∧ BodiesRel cd Bs invs Bi
  | _ :: _, [] => False

theorem loops_rel {cd : Calldata} {Bs : List Body} :
    ∀ (invs : List (List Nat × Nat)) (Bi : List Body), BodiesRel cd Bs invs Bi →
      LoopsRel invs (loopsOf cd Bi) (loopsOf cd Bs)
  | [], _, _ => LoopsRel.nil _ _
  | (inv, sb) :: invs, BI :: Bi, h => by
      obtain ⟨⟨BS, hBS, h1⟩, h2⟩ := h
      intro b inv' sb' hb r σi σs hσ
      cases b with
      | zero =>
        have hpair : inv = inv' ∧ sb = sb' := by simpa [nth?] using hb
        obtain ⟨rfl, rfl⟩ := hpair
        rw [loopsOf_at cd hBS]
        simpa [loopsOf, bodyAt] using h1 r σi σs hσ
      | succ b =>
        have hb' : nth? invs b = some (inv', sb') := by simpa [nth?] using hb
        simpa [loopsOf, bodyAt] using loops_rel invs Bi h2 b inv' sb' hb' r σi σs hσ
  | _ :: _, [], h => by cases h

theorem BodiesRel.nil (cd : Calldata) (Bs Bi : List Body) : BodiesRel cd Bs [] Bi := trivial

theorem BodiesRel.cons {cd : Calldata} {inv : List Nat} {sb : Nat} {invs : List (List Nat × Nat)} {BI BS : Body}
    {Bi Bs : List Body} (hs : bodyAt Bs sb = some BS) (h1 : BodyRel cd inv BI BS) (h2 : BodiesRel cd Bs invs Bi) :
    BodiesRel cd Bs ((inv, sb) :: invs) (BI :: Bi) := ⟨⟨BS, hs, h1⟩, h2⟩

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
theorem refine_outs {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) (hcd : ∀ o, cd o < W) {F : Frame} (hE : EnvRel F.inv envi env)
    (hL : LoopsRel F.invs Li L) {T : Trie Fact} {n : Nat}
    (h : Covered F src ic T 0 n) :
    ∀ (outs irOuts ks : List Nat), outsOk src T n outs irOuts ks = true →
      irOuts.map (den cd Li envi ir) = outs.map (den cd L env g)
  | [], [], [], _ => rfl
  | o :: os, w :: ws, k :: ks, ho => by
      simp only [outsOk, Bool.and_eq_true] at ho
      obtain ⟨hone, hrest⟩ := ho
      have ih := refine_outs hg hi hcd hE hL h os ws ks hrest
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        split at hf
        · rename_i hk
          have hholds := facts_sound hg hi hcd hE hL h k hk f hf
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
theorem refine_outcome {cd : Calldata} {L : Loops} {env : Env} {g ir : List Node} {Li : Loops} {envi : Env} {src ic : Ctx}
    (hg : CtxOk g src) (hi : CtxOk ir ic) (hcd : ∀ o, cd o < W) {F : Frame} (hE : EnvRel F.inv envi env)
    (hL : LoopsRel F.invs Li L) {T : Trie Fact} {n : Nat}
    (h : Covered F src ic T 0 n) {outs irOuts ks : List Nat} (ho : outsOk src T n outs irOuts ks = true) :
    ∀ (reqs irReqs : List (Nat × List Nat)) (js : List Nat), reqsOk src T n reqs irReqs js = true →
      outcomeOf cd Li envi ir irOuts irReqs = outcomeOf cd L env g outs reqs
  | [], [], [], _ => by
      simp only [outcomeOf]
      rw [refine_outs hg hi hcd hE hL h outs irOuts ks ho]
  | (r, d) :: rs, (w, d') :: ws, k :: js, hr => by
      simp only [reqsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hd, hone⟩, hrest⟩ := hr
      have ih := refine_outcome hg hi hcd hE hL h ho rs ws js hrest
      subst hd
      split at hone
      · rename_i f hf
        simp only [Bool.and_eq_true, beq_iff_eq] at hone
        split at hf
        · rename_i hk
          have hholds := facts_sound hg hi hcd hE hL h k hk f hf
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

/-- info: 'Adder.body_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.body_rel

/-- info: 'Adder.loops_rel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Adder.loops_rel
