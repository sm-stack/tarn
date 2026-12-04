/-
Soundness of the checker: if every segment of a check is accepted, running the
bytecode returns the values of the kernel's output nodes, on every calldata.
-/
import Adder.Check

namespace Adder

/-- What the soundness of the checks asks of a kernel's modulus: that it is
    above zero and that it is a word. Nothing asks that it be prime. -/
class Modulus (μ : Nat) : Prop where
  pos : 0 < μ
  lt : μ < W

variable {μ : Nat}

/-- What a tag promises about the word it labels. -/
def TagOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : Tag → Nat → Prop
  | .lit c, v => v = c
  | .val i b, v => v % μ = den μ cd L env g i ∧ v ≤ b
  | .is i, v => v = den μ cd L env g i ∧ v < W
  | .word o, v => v = cd o
  | .exact k, v => v = env k ∧ v < W
  | .pos k, v => v = env k ∧ v < W ∧ 0 < v
  | .pred k, v => v + 1 = env k ∧ env k < W
  | .slot k mask scale base, v => v = base + scale * Nat.land (env k) mask ∧ base + scale * mask < W

/-- Two lists related item by item. -/
def Rel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel R as bs
  | _, _ => False

theorem rel_nth? {α β : Type} {R : α → β → Prop} :
    ∀ (ts : List α) (st : List β) (k : Nat) (t : α),
      Rel R ts st → nth? ts k = some t → ∃ v, nth? st k = some v ∧ R t v
  | [], _, _, _, _, h => by simp [nth?] at h
  | _ :: _, [], _, _, hr, _ => by simp [Rel] at hr
  | a :: _, b :: _, 0, t, hr, h => by
      have : a = t := by simpa [nth?] using h
      subst this
      exact ⟨b, rfl, hr.1⟩
  | _ :: ts, _ :: st, k + 1, t, hr, h => by
      have h' : nth? ts k = some t := by simpa [nth?] using h
      obtain ⟨v, hv, hR⟩ := rel_nth? ts st k t hr.2 h'
      exact ⟨v, by simpa [nth?] using hv, hR⟩

theorem rel_setN {α β : Type} {R : α → β → Prop} {t : α} {v : β} (htv : R t v) :
    ∀ (ts : List α) (st : List β) (k : Nat), Rel R ts st → Rel R (setN ts k t) (setN st k v)
  | [], [], _, _ => by simp [setN, Rel]
  | [], _ :: _, _, hr => by simp [Rel] at hr
  | _ :: _, [], _, hr => by simp [Rel] at hr
  | _ :: _, _ :: _, 0, hr => by exact ⟨htv, hr.2⟩
  | _ :: ts, _ :: st, k + 1, hr => by exact ⟨hr.1, rel_setN htv ts st k hr.2⟩

theorem rel_dupN {α β : Type} {R : α → β → Prop} {j : Nat} {ts ts' : List α} {st : List β}
    (hr : Rel R ts st) (h : dupN j ts = some ts') : ∃ st', dupN j st = some st' ∧ Rel R ts' st' := by
  unfold dupN at h
  split at h
  · rename_i t ht
    obtain ⟨v, hv, hR⟩ := rel_nth? ts st _ t hr ht
    have : ts' = t :: ts := by simpa using h.symm
    subst this
    exact ⟨v :: st, by simp [dupN, hv], hR, hr⟩
  · simp at h

theorem rel_swapN {α β : Type} {R : α → β → Prop} {j : Nat} {ts ts' : List α} {st : List β}
    (hr : Rel R ts st) (h : swapN j ts = some ts') : ∃ st', swapN j st = some st' ∧ Rel R ts' st' := by
  cases ts with
  | nil => simp [swapN] at h
  | cons a tl =>
    cases st with
    | nil => simp [Rel] at hr
    | cons b sl =>
      simp only [swapN] at h
      split at h
      · rename_i t ht
        obtain ⟨v, hv, hR⟩ := rel_nth? tl sl _ t hr.2 ht
        have : ts' = t :: setN tl (j - 1) a := by simpa using h.symm
        subst this
        exact ⟨v :: setN sl (j - 1) b, by simp [swapN, hv], hR, rel_setN hr.1 tl sl _ hr.2⟩
      · simp at h

/-- What tagged memory promises: a word a tag is found for is in the
    machine's memory at that offset, and is what its tag says. A word the
    machine holds that no tag is found for is forgotten: the checker lets
    no instruction read it. So a state may drop tags, as a loop's head does
    with what a turn wrote. -/
def MemOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (mt : List (Nat × Tag))
    (mem : List (Nat × Nat)) : Prop :=
  ∀ k t, lookup mt k = some t → ∃ v, lookup mem k = some v ∧ TagOk μ cd L env g t v

theorem mem_lookup {cd : Call} {L : Loops} {env : Env} {g : List Node} :
    ∀ (mt : List (Nat × Tag)) (mem : List (Nat × Nat)) (k : Nat) (t : Tag),
      MemOk μ cd L env g mt mem → lookup mt k = some t → ∃ v, lookup mem k = some v ∧ TagOk μ cd L env g t v :=
  fun _ _ k t h hl => h k t hl

/-- A word stored, with its tag. -/
theorem memOk_cons {cd : Call} {L : Loops} {env : Env} {g : List Node} {mt : List (Nat × Tag)}
    {mem : List (Nat × Nat)} {o : Nat} {t : Tag} {v : Nat} (hv : TagOk μ cd L env g t v)
    (h : MemOk μ cd L env g mt mem) : MemOk μ cd L env g ((o, t) :: mt) ((o, v) :: mem) := by
  intro k t' hl
  by_cases hk : o = k
  · have : t = t' := by simpa [lookup, hk] using hl
    subst this
    exact ⟨v, by simp [lookup, hk], hv⟩
  · have hl' : lookup mt k = some t' := by simpa [lookup, hk] using hl
    obtain ⟨v', hv', ht'⟩ := h k t' hl'
    exact ⟨v', by simpa [lookup, hk] using hv', ht'⟩

/-- The checker's tries stand for this kernel and for the checker's code. -/
structure CtxOk (g : List Node) (c : Ctx) : Prop where
  graph : graphOk g c.graph c.nodes = true
  table : tableOk c.table c.stop c.code 0 0 = true

theorem ctx_node {g : List Node} {c : Ctx} (hc : CtxOk g c) {r : Nat} {nd : Node}
    (h : c.node r = some nd) : nodeAt g r = some nd := by
  unfold Ctx.node at h
  split at h
  · rename_i hr
    exact graph_node hc.graph hr h
  · cases h

/-- No tagged word is above the bound its tag gives. -/
theorem tag_bound {cd : Call} {L : Loops} {env : Env} {g : List Node} (hcd : ∀ o, cd o < W)
    {t : Tag} {v : Nat} (ht : TagOk μ cd L env g t v) : v ≤ bnd t := by
  cases t with
  | lit k => exact Nat.le_of_eq ht
  | val i b => exact ht.2
  | is i =>
    have : v < W := ht.2
    simp only [bnd]
    omega
  | word o =>
    have hv : v = cd o := ht
    have := hcd o
    simp only [bnd]
    omega
  | exact k =>
    have : v < W := ht.2
    simp only [bnd]
    omega
  | pos k =>
    have : v < W := ht.2.1
    simp only [bnd]
    omega
  | pred k =>
    have h1 : v + 1 = env k := ht.1
    have h2 : env k < W := ht.2
    simp only [bnd]
    omega
  | slot k mask scale base =>
    have h1 : v = base + scale * Nat.land (env k) mask := ht.1
    have h2 : base + scale * mask < W := ht.2
    have h3 : scale * Nat.land (env k) mask ≤ scale * mask := Nat.mul_le_mul_left scale Nat.and_le_right
    simp only [bnd]
    omega

/-- A word tagged as exactly a node is that node's value, and below 2^256. -/
theorem exactIs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {t : Tag} {v x : Nat} (ht : TagOk μ cd L env g t v) (h : exactIs μ c t x = true) :
    v = den μ cd L env g x ∧ v < W := by
  cases t with
  | is i =>
    have : i = x := by simpa [exactIs] using h
    subst this
    exact ht
  | val i b =>
    simp only [exactIs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hb⟩ := h
    obtain ⟨hval, hle⟩ := ht
    have hv : v < μ := by omega
    have := (Modulus.lt (μ := μ))
    exact ⟨by rw [← hval, Nat.mod_eq_of_lt hv], by omega⟩
  | word o =>
    have hv : v = cd o := ht
    simp only [exactIs] at h
    split at h
    · rename_i o' hn
      have : o' = o := by simpa using h
      subst this
      exact ⟨by rw [den_word μ cd L env g (ctx_node hc hn), hv], by rw [hv]; exact hcd o'⟩
    · cases h
  | lit k =>
    have hv : v = k := ht
    simp only [exactIs] at h
    split at h
    · rename_i k' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hk⟩ := h
      exact ⟨by rw [den_num μ cd L env g (ctx_node hc hn), hv], by rw [hv]; exact hk⟩
    · rename_i k' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hk⟩ := h
      have := (Modulus.lt (μ := μ))
      exact ⟨by rw [den_const μ cd L env g (ctx_node hc hn), hv, Nat.mod_eq_of_lt hk], by rw [hv]; omega⟩
    · cases h
  | exact k =>
    simp only [exactIs] at h
    split at h
    · rename_i k' hn
      have : k' = k := by simpa using h
      subst this
      exact ⟨by rw [den_wvar μ cd L env g (ctx_node hc hn)]; exact ht.1, ht.2⟩
    · cases h
  | pos k =>
    simp only [exactIs] at h
    split at h
    · rename_i k' hn
      have : k' = k := by simpa using h
      subst this
      exact ⟨by rw [den_wvar μ cd L env g (ctx_node hc hn)]; exact ht.1, ht.2.1⟩
    · cases h
  | pred k => simp [exactIs] at h
  | slot k mask scale base => simp [exactIs] at h

theorem checkOuts_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {mt : List (Nat × Tag)} {mem : List (Nat × Nat)} (hm : MemOk μ cd L env g mt mem) :
    ∀ (outs : List Nat) (off : Nat), checkOuts μ c mt off outs = true →
      readWords mem off outs.length = some (outs.map (den μ cd L env g))
  | [], _, _ => rfl
  | o :: os, off, h => by
      simp only [checkOuts] at h
      split at h
      · rename_i t hl
        simp only [Bool.and_eq_true] at h
        obtain ⟨hex, hrest⟩ := h
        obtain ⟨v, hv, htag⟩ := mem_lookup mt mem off _ hm hl
        have hval := (exactIs_sound hc hcd htag hex).1
        have ih := checkOuts_sound hc hcd hm os (off + 32) hrest
        simp [readWords, hv, ih, hval]
      · cases h

/-- A comparison's result is a word. -/
theorem bit_lt_W (p : Prop) [Decidable p] : (if p then 1 else 0) < W := by
  have h1 : 1 < W := by decide
  split <;> omega

theorem rel_cons {α β : Type} {R : α → β → Prop} {a : α} {t : List α} {st : List β}
    (h : Rel R (a :: t) st) : ∃ va sl, st = va :: sl ∧ R a va ∧ Rel R t sl := by
  cases st with
  | nil => simp [Rel] at h
  | cons va sl => exact ⟨va, sl, rfl, h.1, h.2⟩

theorem rel_cons2 {α β : Type} {R : α → β → Prop} {a b : α} {t : List α} {st : List β}
    (h : Rel R (a :: b :: t) st) : ∃ va vb sl, st = va :: vb :: sl ∧ R a va ∧ R b vb ∧ Rel R t sl := by
  obtain ⟨va, sl, rfl, ha, h'⟩ := rel_cons h
  obtain ⟨vb, sl', rfl, hb, h''⟩ := rel_cons h'
  exact ⟨va, vb, sl', rfl, ha, hb, h''⟩

theorem rel_cons3 {α β : Type} {R : α → β → Prop} {a b c : α} {t : List α} {st : List β}
    (h : Rel R (a :: b :: c :: t) st) :
    ∃ va vb vc sl, st = va :: vb :: vc :: sl ∧ R a va ∧ R b vb ∧ R c vc ∧ Rel R t sl := by
  obtain ⟨va, vb, sl, rfl, ha, hb, h'⟩ := rel_cons2 h
  obtain ⟨vc, sl', rfl, hc, h''⟩ := rel_cons h'
  exact ⟨va, vb, vc, sl', rfl, ha, hb, hc, h''⟩

/-- A literal on the tag stack is that word on the machine's. -/
theorem rel_lit {cd : Call} {L : Loops} {env : Env} {g : List Node} {k : Nat} {t : List Tag} {st : List Nat}
    (h : Rel (TagOk μ cd L env g) (.lit k :: t) st) : ∃ sl, st = k :: sl ∧ Rel (TagOk μ cd L env g) t sl := by
  obtain ⟨v, sl, rfl, hv, ht⟩ := rel_cons h
  have : v = k := hv
  subst this
  exact ⟨sl, rfl, ht⟩

/-- Subtracting one from a nonzero word by adding 2^256 - 1. -/
theorem pred_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {k v a : Nat}
    (hv : v = env k) (hlt : v < W) (hgt : 0 < v) (ha : a = W - 1) :
    TagOk μ cd L env g (.pred k) ((v + a) % W) := by
  subst ha
  have e : v + (W - 1) = (v - 1) + W := by omega
  have hmod : (v + (W - 1)) % W = v - 1 := by
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  show (v + (W - 1)) % W + 1 = env k ∧ env k < W
  rw [hmod, ← hv]
  exact ⟨by omega, hlt⟩

theorem copy_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} :
    ∀ (n : Nat) (src : List Nat) (dest : Nat) (mt : List (Nat × Tag)) (mem : List (Nat × Nat)),
      MemOk μ cd L env g mt mem → MemOk μ cd L env g (copyTags src dest n mt) (copyWords src dest n mem)
  | 0, _, _, _, _, h => h
  | n + 1, src, dest, mt, mem, h => by
      simp only [copyTags, copyWords]
      exact copy_ok n (drop 32 src) (dest + 32) _ _ (memOk_cons rfl h)

/-! ### The instruction table -/

theorem decode_len {op : Nat} {rest : List Nat} {i : Instr} {len : Nat} (h : decode (op :: rest) = some (i, len)) :
    len - 1 = (if 0x5f ≤ op ∧ op ≤ 0x7f then op - 0x5f else 0) := by
  unfold decode at h
  by_cases hp : 0x5f ≤ op ∧ op ≤ 0x7f
  · simp only [hp, and_self, if_true] at h ⊢
    split at h
    · cases h
      omega
    · cases h
  · simp only [hp, if_false] at h ⊢
    split at h
    · cases h
      rfl
    · cases h

theorem drop_succ {α : Type} (n : Nat) (a : α) (l : List α) : drop (n + 1) (a :: l) = drop n l := rfl

/-- An entry of a checked table is the instruction the model decodes there,
    and a JUMPDEST entry is a destination the model allows. -/
theorem table_get {t : Trie (Instr × Nat)} {stop : Nat} :
    ∀ (l : List Nat) (base skip : Nat), tableOk t stop l base skip = true →
      ∀ (pc : Nat) (i : Instr) (len : Nat), base ≤ pc → pc < stop → t.get pc = some (i, len) →
        decode (drop (pc - base) l) = some (i, len) ∧ (i = .jumpdest → elem pc (jumpdests l base skip) = true)
  | [], base, _, h, pc, _, _, hb, hp, _ => by
      simp only [tableOk, decide_eq_true_eq] at h
      omega
  | op :: rest, base, s + 1, h, pc, i, len, hb, hp, hg => by
      simp only [tableOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with hstop | ⟨hnone, hrest⟩
      · omega
      · have hne : pc ≠ base := by
          intro e
          subst e
          rw [hnone] at hg
          cases hg
        have e : pc - base = (pc - (base + 1)) + 1 := by omega
        have ih := table_get rest (base + 1) s hrest pc i len (by omega) hp hg
        rw [e, drop_succ]
        exact ⟨ih.1, fun hj => by simpa [jumpdests] using ih.2 hj⟩
  | op :: rest, base, 0, h, pc, i, len, hb, hp, hg => by
      simp only [tableOk, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hstop | h
      · omega
      · split at h
        · rename_i i0 len0 hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hhere, hjd⟩, hrest⟩ := h
          by_cases e : pc = base
          · subst e
            rw [hhere] at hg
            cases hg
            refine ⟨by simpa [drop] using hd, fun hj => ?_⟩
            have hop := hjd hj
            simp [jumpdests, hop, elem]
          · have e' : pc - base = (pc - (base + 1)) + 1 := by omega
            have ih := table_get rest (base + 1) (len0 - 1) hrest pc i len (by omega) hp hg
            rw [e', drop_succ]
            refine ⟨ih.1, fun hj => ?_⟩
            have hmem := ih.2 hj
            rw [decode_len hd] at hmem
            simp only [jumpdests]
            split
            · simp only [elem]
              split
              · rfl
              · exact hmem
            · exact hmem
        · cases h

theorem instr_decode {g : List Node} {c : Ctx} (hc : CtxOk g c) {pc : Nat} {i : Instr} {len : Nat}
    (h : c.instr pc = some (i, len)) : decode (drop pc c.code) = some (i, len) := by
  unfold Ctx.instr at h
  split at h
  · rename_i hp
    have := (table_get c.code 0 0 hc.table pc i len (Nat.zero_le _) hp h).1
    simpa using this
  · cases h

theorem dest_sound {g : List Node} {c : Ctx} (hc : CtxOk g c) {d : Nat}
    (h : c.dest d = true) : isDest c.code d = true := by
  unfold Ctx.dest at h
  split at h
  · rename_i len hi
    unfold Ctx.instr at hi
    split at hi
    · rename_i hp
      exact (table_get c.code 0 0 hc.table d .jumpdest len (Nat.zero_le _) hp hi).2 rfl
    · cases hi
  · cases h

/-! ### One instruction -/

/-- The machine is where the checker thinks it is, and the tags describe it. -/
def StateOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (s : CState) (m : Machine) : Prop :=
  m.pc = s.pc ∧ Rel (TagOk μ cd L env g) s.tags m.stack ∧ MemOk μ cd L env g s.mem m.mem

/-- One accepted instruction: the machine takes the same step and the tags still describe it. -/
theorem cexec_next {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cexec μ c i nxt s w = .next s' w') :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  cases i with
  | push v =>
    simp only [cexec] at h
    cases h
    exact ⟨⟨nxt, v :: st, mem⟩, rfl, rfl, ⟨rfl, hs⟩, hm⟩
  | revert => simp [cexec] at h
  | cdsize => simp [cexec] at h
  | callvalue => simp [cexec] at h
  | keccak => simp [cexec] at h
  | mul => simp [cexec] at h
  | div => simp [cexec] at h
  | or => simp [cexec] at h
  | xor => simp [cexec] at h
  | not =>
    simp only [cexec] at h
    split at h
    · rename_i a t
      cases h
      obtain ⟨sl, rfl, ht⟩ := rel_lit hs
      exact ⟨⟨nxt, _ :: sl, mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | sdiv => simp [cexec] at h
  | smod => simp [cexec] at h
  | slt => simp [cexec] at h
  | sar => simp [cexec] at h
  | exp => simp [cexec] at h
  | shl =>
    simp only [cexec] at h
    split at h
    · rename_i sh a t
      cases h
      obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
      exact ⟨⟨nxt, _ :: sl', mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | dup j =>
    simp only [cexec] at h
    split at h
    · rename_i t ht
      cases h
      obtain ⟨st', hd, hr⟩ := rel_dupN hs ht
      exact ⟨⟨nxt, st', mem⟩, by simp [execI, hd], rfl, hr, hm⟩
    · cases h
  | swap j =>
    simp only [cexec] at h
    split at h
    · rename_i t ht
      cases h
      obtain ⟨st', hd, hr⟩ := rel_swapN hs ht
      exact ⟨⟨nxt, st', mem⟩, by simp [execI, hd], rfl, hr, hm⟩
    · cases h
  | pop =>
    simp only [cexec] at h
    split at h
    · cases h
      obtain ⟨va, sl, rfl, _, ht⟩ := rel_cons hs
      exact ⟨⟨nxt, sl, mem⟩, rfl, rfl, ht, hm⟩
    · cases h
  | cdload =>
    simp only [cexec] at h
    split at h
    · rename_i o t
      cases h
      obtain ⟨sl, rfl, ht⟩ := rel_lit hs
      exact ⟨⟨nxt, cd o :: sl, mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | add =>
    simp only [cexec] at h
    split at h
    · rename_i a b t
      cases h
      obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
      exact ⟨⟨nxt, (a + b) % W :: sl', mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · rename_i k a t
      split at h
      · rename_i ha
        cases h
        obtain ⟨va, sl, rfl, hpos, hs'⟩ := rel_cons hs
        obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
        obtain ⟨hv, hlt, hgt⟩ := hpos
        exact ⟨⟨nxt, (va + a) % W :: sl', mem⟩, rfl, rfl, ⟨pred_ok hv hlt hgt ha, ht⟩, hm⟩
      · cases h
    · rename_i a k t
      split at h
      · rename_i ha
        cases h
        obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
        obtain ⟨vb, sl', rfl, hpos, ht⟩ := rel_cons hs'
        obtain ⟨hv, hlt, hgt⟩ := hpos
        refine ⟨⟨nxt, (a + vb) % W :: sl', mem⟩, rfl, rfl, ⟨?_, ht⟩, hm⟩
        rw [Nat.add_comm]
        exact pred_ok hv hlt hgt ha
      · cases h
    · cases h
  | mod => simp [cexec] at h
  | addmod => simp [cexec] at h
  | mulmod => simp [cexec] at h
  | lt =>
    simp only [cexec] at h
    split at h
    · rename_i a b t
      cases h
      obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
      exact ⟨⟨nxt, (if a < b then 1 else 0) :: sl', mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | sub => simp [cexec] at h
  | eq => simp [cexec] at h
  | iszero => simp [cexec] at h
  | and => simp [cexec] at h
  | shr => simp [cexec] at h
  | mload =>
    simp only [cexec] at h
    split at h
    · rename_i o t
      split at h
      · rename_i ho
        split at h
        · rename_i v hv
          cases h
          obtain ⟨sl, rfl, ht⟩ := rel_lit hs
          obtain ⟨val, hval, hok⟩ := mem_lookup mt mem o v hm hv
          exact ⟨⟨nxt, val :: sl, mem⟩, by simp [execI, ho, hval], rfl, ⟨hok, ht⟩, hm⟩
        · cases h
      · cases h
    · cases h
  | mstore =>
    simp only [cexec] at h
    split at h
    · rename_i o v t
      split at h
      · rename_i ho
        cases h
        obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
        obtain ⟨vv, sl', rfl, hv, ht⟩ := rel_cons hs'
        exact ⟨⟨nxt, sl', (o, vv) :: mem⟩, by simp [execI, ho], rfl, ht, memOk_cons hv hm⟩
      · cases h
    · cases h
  | codecopy =>
    simp only [cexec] at h
    split at h
    · rename_i dest off len t
      split at h
      · rename_i hal
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, hs2⟩ := rel_lit hs1
        obtain ⟨sl2, rfl, ht⟩ := rel_lit hs2
        exact ⟨⟨nxt, sl2, copyWords (drop off c.code) dest (len / 32) mem⟩, by simp [execI, hal], rfl, ht,
          copy_ok _ _ _ _ _ hm⟩
      · cases h
    · cases h
  | jump =>
    simp only [cexec] at h
    split at h
    · rename_i d t
      split at h
      · rename_i hd
        cases h
        obtain ⟨sl, rfl, ht⟩ := rel_lit hs
        exact ⟨⟨d, sl, mem⟩, by simp [execI, dest_sound hc hd], rfl, ht, hm⟩
      · cases h
    · cases h
  | jumpi =>
    simp only [cexec] at h
    split at h
    · rename_i d cond t
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨sl1, rfl, ht⟩ := rel_lit hs1
      split at h
      · rename_i hz
        cases h
        exact ⟨⟨nxt, sl1, mem⟩, by simp [execI, hz], rfl, ht, hm⟩
      · rename_i hz
        split at h
        · rename_i hd
          cases h
          exact ⟨⟨d, sl1, mem⟩, by simp [execI, hz, dest_sound hc hd], rfl, ht, hm⟩
        · cases h
    · cases h
  | jumpdest =>
    simp only [cexec] at h
    cases h
    exact ⟨⟨nxt, st, mem⟩, rfl, rfl, hs, hm⟩
  | ret =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h

/-- Only RETURN ends the check, and then the machine returns the output nodes' values. -/
theorem cexec_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {i : Instr} {nxt : Nat} {s : CState} {w : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cexec μ c i nxt s w = .done) :
    execI cd c.code i nxt m = .done (.returns (c.outs.map (den μ cd L env g))) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  cases i with
  | ret =>
    simp only [cexec] at h
    split at h
    · rename_i o len t
      split at h
      · rename_i hcond
        obtain ⟨ho, hlen, hout⟩ := hcond
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, _⟩ := rel_lit hs1
        subst hlen
        have hw := checkOuts_sound hc hcd hm c.outs o hout
        simp [execI, ho, Nat.mul_mod_right, hw]
      · cases h
    · cases h
  | push v => simp [cexec] at h
  | jumpdest => simp [cexec] at h
  | revert => simp [cexec] at h
  | cdsize => simp [cexec] at h
  | callvalue => simp [cexec] at h
  | keccak => simp [cexec] at h
  | mul => simp [cexec] at h
  | div => simp [cexec] at h
  | or => simp [cexec] at h
  | xor => simp [cexec] at h
  | not => simp only [cexec] at h; split at h <;> cases h
  | sdiv => simp [cexec] at h
  | smod => simp [cexec] at h
  | slt => simp [cexec] at h
  | sar => simp [cexec] at h
  | exp => simp [cexec] at h
  | shl => simp only [cexec] at h; split at h <;> cases h
  | dup j => simp only [cexec] at h; split at h <;> cases h
  | swap j => simp only [cexec] at h; split at h <;> cases h
  | pop => simp only [cexec] at h; split at h <;> cases h
  | cdload => simp only [cexec] at h; split at h <;> cases h
  | add =>
    simp only [cexec] at h
    split at h
    · cases h
    · split at h <;> cases h
    · split at h <;> cases h
    · cases h
  | addmod => simp [cexec] at h
  | mulmod => simp [cexec] at h
  | lt => simp only [cexec] at h; split at h <;> cases h
  | sub => simp [cexec] at h
  | eq => simp [cexec] at h
  | iszero => simp [cexec] at h
  | and => simp [cexec] at h
  | shr => simp [cexec] at h
  | mod => simp [cexec] at h
  | mload =>
    simp only [cexec] at h
    split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  | mstore =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h
  | codecopy =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h
  | jump =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h
  | jumpi =>
    simp only [cexec] at h
    split at h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h

/-! ### Reading a table by a region parameter -/

theorem holdsTable_get {mem : List (Nat × Tag)} {base : Nat} {table : List Nat} :
    ∀ (n i : Nat), holdsTable μ mem base table n = true → i ≤ n → holdsEntry μ mem base table i = true
  | 0, i, h, hi => by
      have : i = 0 := by omega
      subst this
      exact h
  | n + 1, i, h, hi => by
      simp only [holdsTable, Bool.and_eq_true] at h
      by_cases he : i = n + 1
      · subst he
        exact h.1
      · exact holdsTable_get n i h.2 (by omega)

/-- The steps `cslot` accepts: the machine takes the same step and the tags
    still describe it. -/
theorem cslot_next {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cslot μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  simp only [cslot] at h
  split at h
  · rename_i _ mk k t
    split at h
    · rename_i hlt
      cases h
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨vk, sl', rfl, hk, ht⟩ := rel_cons hs1
      have hv : vk = env k := hk.1
      refine ⟨⟨nxt, Nat.land mk vk :: sl', mem⟩, rfl, rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
      · rw [hv, Nat.zero_add, Nat.one_mul]
        exact Nat.and_comm _ _
      · omega
    · cases h
  · rename_i _ sh k mk sc base t
    split at h
    · rename_i hcond
      cases h
      obtain ⟨hsh, hfit⟩ := hcond
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨va, sl', rfl, ha, ht⟩ := rel_cons hs1
      obtain ⟨hv, _⟩ := ha
      have hle : sc * Nat.land (env k) mk ≤ sc * mk := Nat.mul_le_mul_left sc Nat.and_le_right
      have hva : va * 2 ^ sh ≤ (base + sc * mk) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨nxt, (va * 2 ^ sh) % W :: sl', mem⟩, by simp [execI, hsh], rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
      · rw [Nat.mod_eq_of_lt (by omega), hv, Nat.add_mul, Nat.mul_right_comm]
      · rw [← Nat.mul_right_comm, ← Nat.add_mul]
        exact hfit
    · cases h
  · rename_i _ b k mk sc base t
    split at h
    · rename_i hfit
      cases h
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨va, sl', rfl, ha, ht⟩ := rel_cons hs1
      obtain ⟨hv, _⟩ := ha
      have hle : sc * Nat.land (env k) mk ≤ sc * mk := Nat.mul_le_mul_left sc Nat.and_le_right
      refine ⟨⟨nxt, (b + va) % W :: sl', mem⟩, rfl, rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
      · rw [Nat.mod_eq_of_lt (by omega), hv]
        omega
      · omega
    · cases h
  · rename_i k mk sc base t r w0
    split at h
    · rename_i table mask j hn
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hj, hmask, hsc, hbase, hholds⟩ := hcond
        subst hj hmask hsc
        obtain ⟨va, sl, rfl, ha, ht⟩ := rel_cons hs
        obtain ⟨hv, _⟩ := ha
        have hentry := holdsTable_get mask (Nat.land (env j) mask) hholds Nat.and_le_right
        simp only [holdsEntry, Bool.and_eq_true, decide_eq_true_eq] at hentry
        obtain ⟨hlook, hlt⟩ := hentry
        obtain ⟨val, hval, hok⟩ := mem_lookup mt mem _ _ hm hlook
        have hval' : val = nth table (Nat.land (env j) mask) := hok
        have hval2 : lookup mem (base + 32 * (env j &&& mask)) = some val := hval
        refine ⟨⟨nxt, val :: sl, mem⟩, ?_, rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
        · rw [hv]
          simp [execI, hbase, hval2]
        · rw [den_pick μ cd L env g (ctx_node hc hn), hval']
        · rw [hval']
          omega
      · cases h
    · cases h
  · cases h

/-! ### Arithmetic on words -/

theorem W_eq : W = 2 ^ 256 := rfl

theorem signed_lt (negative : Bool) (m : Nat) : signed negative m < W := by
  unfold signed
  split <;> exact Nat.mod_lt _ (by decide)

theorem sdivW_lt (x y : Nat) : sdivW x y < W := by
  unfold sdivW
  split
  · decide
  · exact signed_lt _ _

theorem smodW_lt (x y : Nat) : smodW x y < W := by
  unfold smodW
  split
  · decide
  · exact signed_lt _ _

theorem sltW_lt (x y : Nat) : sltW x y < W := by
  unfold sltW
  split <;> exact bit_lt_W _

theorem sarW_lt (s : Nat) {x : Nat} (hx : x < W) : sarW s x < W := by
  have hW : 0 < W := by decide
  unfold sarW
  split
  · split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    · omega
  · split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    · exact hW

theorem allBelowB_sound {k : Nat} : ∀ (l : List Nat), allBelowB k l = true → allBelow k l
  | [], _ => trivial
  | x :: l, h => by
      simp only [allBelowB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, allBelowB_sound l h.2⟩

theorem len1 {α : Type} : ∀ {l : List α}, l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => nomatch h
  | _ :: _ :: l, h => absurd (Nat.succ.inj h) (Nat.succ_ne_zero l.length)

theorem len2 {α : Type} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => nomatch h
  | [_], h => nomatch h
  | _ :: _ :: _ :: l, h => absurd (Nat.succ.inj (Nat.succ.inj h)) (Nat.succ_ne_zero l.length)

theorem len3 {α : Type} : ∀ {l : List α}, l.length = 3 → ∃ a b c, l = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h => nomatch h
  | [_], h => nomatch h
  | [_, _], h => nomatch h
  | _ :: _ :: _ :: _ :: l, h =>
    absurd (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))) (Nat.succ_ne_zero l.length)

theorem swap2_length {α : Type} : ∀ (l : List α), (swap2 l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem map_swap2 {α β : Type} (f : α → β) : ∀ (l : List α), (swap2 l).map f = swap2 (l.map f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- The machine's step for an `Op`: its words leave the stack and its word
    takes their place. -/
theorem execI_op (cd : Call) (code : List Nat) (o : Op) (nxt pc : Nat) (vals rest : List Nat)
    (mem : List (Nat × Nat)) (h : vals.length = o.arity) :
    execI cd code (instrOf o) nxt ⟨pc, vals ++ rest, mem⟩ = .next ⟨nxt, o.eval vals :: rest, mem⟩ := by
  cases o
  all_goals first
    | (obtain ⟨a, b, rfl⟩ := len2 h; rfl)
    | (obtain ⟨a, rfl⟩ := len1 h; rfl)
    | (obtain ⟨a, b, n, rfl⟩ := len3 h; rfl)

/-- What an `Op` leaves from words is a word. -/
theorem Op.eval_lt (o : Op) {vals : List Nat} (h : vals.length = o.arity) (hv : ∀ v, v ∈ vals → v < W) :
    o.eval vals < W := by
  have hW : 0 < W := by decide
  cases o
  case iszero => obtain ⟨a, rfl⟩ := len1 h; exact bit_lt_W _
  case not =>
    obtain ⟨a, rfl⟩ := len1 h
    show W - 1 - a < W
    omega
  case addmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    have hn : n < W := hv n (by simp)
    show (if n = 0 then 0 else (a + b) % n) < W
    split
    · exact hW
    · rename_i hz
      exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) hn
  case mulmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    have hn : n < W := hv n (by simp)
    show (if n = 0 then 0 else (a * b) % n) < W
    split
    · exact hW
    · rename_i hz
      exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) hn
  all_goals
    obtain ⟨a, b, rfl⟩ := len2 h
    have ha : a < W := hv a (by simp)
    have hb : b < W := hv b (by simp)
  case add => exact Nat.mod_lt _ hW
  case mul => exact Nat.mod_lt _ hW
  case sub => exact Nat.mod_lt _ hW
  case exp => exact Nat.mod_lt _ hW
  case div =>
    show (if b = 0 then 0 else a / b) < W
    split
    · exact hW
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  case mod =>
    show (if b = 0 then 0 else a % b) < W
    split
    · exact hW
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  case sdiv => exact sdivW_lt _ _
  case smod => exact smodW_lt _ _
  case slt => exact sltW_lt _ _
  case lt => exact bit_lt_W _
  case eq => exact bit_lt_W _
  case and => exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  case or =>
    rw [W_eq] at ha hb ⊢
    exact Nat.or_lt_two_pow ha hb
  case xor =>
    rw [W_eq] at ha hb ⊢
    exact Nat.xor_lt_two_pow ha hb
  case shl =>
    show (if a < 256 then (b * 2 ^ a) % W else 0) < W
    split
    · exact Nat.mod_lt _ hW
    · exact hW
  case shr =>
    show (if a < 256 then b / 2 ^ a else 0) < W
    split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
    · exact hW
  case sar => exact sarW_lt _ hb

/-- An `Op` that commutes gives the same word with its first two exchanged. -/
theorem Op.eval_comm (o : Op) (hc : o.comm = true) {vals : List Nat} (h : vals.length = o.arity) :
    o.eval (swap2 vals) = o.eval vals := by
  cases o <;> simp only [Op.comm] at hc <;> try cases hc
  case add => obtain ⟨a, b, rfl⟩ := len2 h; show (b + a) % W = (a + b) % W; rw [Nat.add_comm]
  case mul => obtain ⟨a, b, rfl⟩ := len2 h; show (b * a) % W = (a * b) % W; rw [Nat.mul_comm]
  case addmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    show (if n = 0 then 0 else (b + a) % n) = (if n = 0 then 0 else (a + b) % n)
    rw [Nat.add_comm]
  case mulmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    show (if n = 0 then 0 else (b * a) % n) = (if n = 0 then 0 else (a * b) % n)
    rw [Nat.mul_comm]
  case eq =>
    obtain ⟨a, b, rfl⟩ := len2 h
    show (if b = a then 1 else 0) = (if a = b then 1 else 0)
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab.symm]
    · rw [if_neg hab, if_neg (fun e => hab e.symm)]
  case and => obtain ⟨a, b, rfl⟩ := len2 h; exact Nat.and_comm _ _
  case or => obtain ⟨a, b, rfl⟩ := len2 h; exact Nat.or_comm _ _
  case xor => obtain ⟨a, b, rfl⟩ := len2 h; exact Nat.xor_comm _ _

/-- Tags that are exactly some nodes: the stack starts with those nodes'
    values, each a word, and the tags after them describe the rest. -/
theorem exactAll_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) :
    ∀ (tags : List Tag) (xs : List Nat) (st : List Nat),
      exactAll μ c tags xs = true → Rel (TagOk μ cd L env g) tags st →
      ∃ rest, st = xs.map (den μ cd L env g) ++ rest ∧ (∀ v, v ∈ xs.map (den μ cd L env g) → v < W) ∧
        Rel (TagOk μ cd L env g) (drop xs.length tags) rest
  | tags, [], st, _, hr => ⟨st, rfl, fun v hv => by simp at hv, hr⟩
  | [], _ :: _, _, h, _ => by simp [exactAll] at h
  | t :: ts, x :: xs, st, h, hr => by
      simp only [exactAll, Bool.and_eq_true] at h
      obtain ⟨v, sl, rfl, hv, hrest⟩ := rel_cons hr
      obtain ⟨ev, lv⟩ := exactIs_sound hc hcd hv h.1
      obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc hcd ts xs sl h.2 hrest
      refine ⟨rest, by simp [ev], ?_, hdrop⟩
      intro u hu
      simp only [List.map, List.mem_cons] at hu
      rcases hu with rfl | hu
      · rw [← ev]; exact lv
      · exact hlt u hu

/-- The step `cword` accepts: the machine takes the same step and the tags
    still describe it. One proof for every `Op`. -/
theorem cword_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cword μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold cword at h
  split at h
  · cases h
  · rename_i r w0
    simp only at h
    split at h
    · rename_i o args hn
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hi, hlen, hbelow, hexact⟩ := hcond
        subst hi
        have hden := den_op μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hbelow)
        -- The words the instruction takes, as the stack holds them.
        have key : ∃ vals rest, st = vals ++ rest ∧ vals.length = o.arity ∧ (∀ v, v ∈ vals → v < W) ∧
            o.eval vals = den μ cd L env g r ∧ Rel (TagOk μ cd L env g) (drop o.arity tags) rest := by
          rcases hexact with he | ⟨hcomm, he⟩
          · obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc hcd tags args st he hs
            exact ⟨_, rest, rfl, by simp [hlen], hlt, hden.symm, by rw [← hlen]; exact hdrop⟩
          · obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc hcd tags (swap2 args) st he hs
            refine ⟨_, rest, rfl, by simp [swap2_length, hlen], hlt, ?_,
              by rw [← hlen, ← swap2_length args]; exact hdrop⟩
            rw [hden, map_swap2, Op.eval_comm o hcomm (by simp [hlen])]
        obtain ⟨vals, rest, rfl, hvl, hlt, heval, hrel⟩ := key
        exact ⟨⟨nxt, o.eval vals :: rest, mem⟩, execI_op cd c.code o nxt mpc vals rest mem hvl, rfl,
          ⟨⟨heval, Op.eval_lt o hvl hlt⟩, hrel⟩, hm⟩
      · cases h
    · cases h

/-- The step `ccall` accepts: the machine takes the same step and the tags
    still describe it. -/
theorem ccall_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : ccall μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  have hW : 0 < W := by decide
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold ccall at h
  split at h
  · rename_i r w0
    split at h
    · rename_i hn
      cases h
      exact ⟨⟨nxt, cd.size % W :: st, mem⟩, rfl, rfl,
        ⟨⟨(den_size μ cd L env g (ctx_node hc hn)).symm, Nat.mod_lt _ hW⟩, hs⟩, hm⟩
    · cases h
  · rename_i r w0
    split at h
    · rename_i hn
      cases h
      exact ⟨⟨nxt, cd.value % W :: st, mem⟩, rfl, rfl,
        ⟨⟨(den_value μ cd L env g (ctx_node hc hn)).symm, Nat.mod_lt _ hW⟩, hs⟩, hm⟩
    · cases h
  · rename_i r w0
    split at h
    · rename_i t ts x htags hn
      simp only at htags
      subst htags
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hx, hex⟩ := hcond
        obtain ⟨v, sl, rfl, hv, hrest⟩ := rel_cons hs
        obtain ⟨ev, _⟩ := exactIs_sound hc hcd hv hex
        refine ⟨⟨nxt, cd v :: sl, mem⟩, rfl, rfl, ⟨⟨?_, hcd v⟩, hrest⟩, hm⟩
        rw [den_read μ cd L env g (ctx_node hc hn) hx, ev]
      · cases h
    · cases h
  · rename_i r w0
    split at h
    · rename_i o len ts args htags hn
      simp only at htags
      subst htags
      split at h
      · rename_i hcond
        cases h
        obtain ⟨ho, hlen, hbelow, hmem⟩ := hcond
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, hrest⟩ := rel_lit hs1
        have hread := checkOuts_sound hc hcd hm args o hmem
        have hl : len % 32 = 0 := by rw [hlen]; exact Nat.mul_mod_right 32 _
        have hd : len / 32 = args.length := by rw [hlen]; exact Nat.mul_div_cancel_left _ (by decide)
        refine ⟨⟨nxt, cd.hashWords (args.map (den μ cd L env g)) :: sl1, mem⟩, ?_, rfl, ⟨⟨?_, ?_⟩, hrest⟩, hm⟩
        · simp [execI, ho, hl, hd, hread]
        · exact (den_keccak μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hbelow)).symm
        · exact Nat.mod_lt _ hW
      · cases h
    · cases h
  · cases h

theorem isNum_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {r k : Nat}
    (h : isNum c r k = true) : den μ cd L env g r = k := by
  unfold isNum at h
  split at h
  · rename_i k' hn
    have : k' = k := by simpa using h
    subst this
    exact den_num μ cd L env g (ctx_node hc hn)
  · cases h

/-- A node `isBit` accepts is 0 or 1. -/
theorem isBit_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {r : Nat}
    (h : isBit c r = true) : den μ cd L env g r = 0 ∨ den μ cd L env g r = 1 := by
  unfold isBit at h
  split at h
  · rename_i o args hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, hk⟩ := h
    rw [den_op μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hb)]
    split at hk
    · simp only [List.map, Op.eval]
      split <;> simp
    · simp only [List.map, Op.eval, sltW]
      repeat' split
      all_goals simp
    · simp only [List.map, Op.eval]
      split <;> simp
    · simp only [List.map, Op.eval]
      split <;> simp
    · rename_i x y
      simp only [List.map, Op.eval]
      simp only [Bool.or_eq_true] at hk
      have hle : Nat.land (den μ cd L env g x) (den μ cd L env g y) ≤ 1 := by
        rcases hk with hx | hy
        · rw [isNum_sound hc hx]
          exact Nat.and_le_left
        · rw [isNum_sound hc hy]
          exact Nat.and_le_right
      omega
    · cases hk
  · cases h

/-- The step `cstore` accepts: the machine stores the word at 0 or at 32,
    and the two `ite` nodes are what memory holds there afterwards. -/
theorem cstore_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cstore μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold cstore at h
  split at h
  · rename_i o v ts m0 m1 w0 htags
    simp only at htags
    subst htags
    split at h
    · rename_i k b t0 t1 b0 x0 y0 b1 x1 y1 hno hl0 hl1 hn0 hn1
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hko, hbo, hk5, hbit, hbe0, hb0, hx0, hy0, het0, hev0, hbe1, hb1, hx1, hy1, hev1, het1⟩ := hcond
        obtain ⟨vo, sl0, rfl, ho, hs1⟩ := rel_cons hs
        obtain ⟨vv, sl, rfl, hv, hrest⟩ := rel_cons hs1
        obtain ⟨u0, hu0, htu0⟩ := hm 0 t0 hl0
        obtain ⟨u1, hu1, htu1⟩ := hm 32 t1 hl1
        obtain ⟨e0, hw0⟩ := exactIs_sound hc hcd htu0 het0
        obtain ⟨e1, hw1⟩ := exactIs_sound hc hcd htu1 het1
        obtain ⟨ev0, hwv⟩ := exactIs_sound hc hcd hv hev0
        obtain ⟨ev1, _⟩ := exactIs_sound hc hcd hv hev1
        have d0 := den_ite μ cd L env g (ctx_node hc hn0) (hbe0 ▸ hb0) hx0 hy0
        have d1 := den_ite μ cd L env g (ctx_node hc hn1) (hbe1 ▸ hb1) hx1 hy1
        rw [hbe0] at d0
        rw [hbe1] at d1
        have hoff : vo = Op.eval .shl [5, den μ cd L env g b] := by
          rw [ho.1, den_op μ cd L env g (ctx_node hc hno) ⟨hko, hbo, trivial⟩]
          simp only [List.map, isNum_sound hc hk5]
        rcases isBit_sound (cd := cd) (L := L) (env := env) hc hbit with hz | hone
        · have hvo : vo = 0 := by rw [hoff, hz]; simp [Op.eval]
          subst hvo
          refine ⟨⟨nxt, sl, (0, vv) :: mem⟩, by simp [execI], rfl, hrest, ?_⟩
          intro q t hq
          by_cases q0 : 0 = q
          · subst q0
            have : t = .is m0 := by simpa [lookup] using hq.symm
            subst this
            exact ⟨vv, by simp [lookup], by rw [d0, hz]; simpa using ev0, hwv⟩
          · by_cases q1 : 32 = q
            · subst q1
              have : t = .is m1 := by simpa [lookup] using hq.symm
              subst this
              exact ⟨u1, by simpa [lookup] using hu1, by rw [d1, hz]; simpa using e1, hw1⟩
            · have hq' : lookup mt q = some t := by simpa [lookup, q0, q1] using hq
              obtain ⟨u, hu, htu⟩ := hm q t hq'
              exact ⟨u, by simpa [lookup, q0] using hu, htu⟩
        · have h32 : (1 * 2 ^ 5) % W = 32 := by decide
          have hvo : vo = 32 := by rw [hoff, hone]; simpa [Op.eval] using h32
          subst hvo
          refine ⟨⟨nxt, sl, (32, vv) :: mem⟩, by simp [execI], rfl, hrest, ?_⟩
          intro q t hq
          by_cases q0 : 0 = q
          · subst q0
            have : t = .is m0 := by simpa [lookup] using hq.symm
            subst this
            exact ⟨u0, by simpa [lookup] using hu0, by rw [d0, hone]; simpa using e0, hw0⟩
          · by_cases q1 : 32 = q
            · subst q1
              have : t = .is m1 := by simpa [lookup, q0] using hq.symm
              subst this
              exact ⟨vv, by simp [lookup], by rw [d1, hone]; simpa using ev1, hwv⟩
            · have hq' : lookup mt q = some t := by simpa [lookup, q0, q1] using hq
              obtain ⟨u, hu, htu⟩ := hm q t hq'
              exact ⟨u, by simpa [lookup, q1] using hu, htu⟩
      · cases h
    · cases h
  · cases h

/-! ### Steps, segments, whole runs -/

theorem cstep_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : cstep μ c s w = .next s' w') :
    ∃ m', step cd c.code m = .next m' ∧ StateOk μ cd L env g s' m' := by
  unfold cstep at h
  split at h
  · rename_i i len hi
    obtain ⟨hpc, hst, hmem⟩ := hs
    have hgoal : ∃ m', execI cd c.code i (s.pc + len) m = .next m' ∧ StateOk μ cd L env g s' m' := by
      split at h
      · rename_i s1 w1 hslot
        cases h
        exact cslot_next hc hst hmem hslot
      · split at h
        · rename_i s1 w1 hword
          cases h
          exact cword_next hc hcd hst hmem hword
        · split at h
          · rename_i s1 w1 hcall
            cases h
            exact ccall_next hc hcd hst hmem hcall
          · split at h
            · rename_i s1 w1 hstore
              cases h
              exact cstore_next hc hcd hst hmem hstore
            · exact cexec_next hc hst hmem h
    obtain ⟨m', hm', hok⟩ := hgoal
    refine ⟨m', ?_, hok⟩
    unfold step
    rw [hpc, instr_decode hc hi]
    exact hm'
  · cases h

theorem cstep_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {s : CState} {w : List Nat} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : cstep μ c s w = .done) :
    step cd c.code m = .done (.returns (c.outs.map (den μ cd L env g))) := by
  unfold cstep at h
  split at h
  · rename_i i len hi
    obtain ⟨hpc, hst, hmem⟩ := hs
    unfold step
    rw [hpc, instr_decode hc hi]
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · exact cexec_done hc hcd hst hmem h
  · cases h

theorem reaches_next {cd : Call} {code : List Nat} {m m' : Machine} {out : Outcome}
    (h : step cd code m = .next m') : Reaches cd code m' out → Reaches cd code m out
  | ⟨fuel, hf⟩ => ⟨fuel + 1, by simp [exec, h, hf]⟩

theorem reaches_done {cd : Call} {code : List Nat} {m : Machine} {out : Outcome}
    (h : step cd code m = .done out) : Reaches cd code m out :=
  ⟨1, by simp [exec, h]⟩

/-- A run that has ended ends the same way with more fuel. -/
theorem exec_more (cd : Call) (code : List Nat) : ∀ (fuel k : Nat) (m : Machine) (out : Outcome),
    exec cd code fuel m = some out → exec cd code (fuel + k) m = some out
  | 0, _, _, _, h => by simp [exec] at h
  | fuel + 1, k, m, out, h => by
      rw [show fuel + 1 + k = fuel + k + 1 by omega]
      simp only [exec] at h ⊢
      cases hs : step cd code m with
      | next m' => rw [hs] at h; simpa [hs] using exec_more cd code fuel k m' out h
      | done o => rw [hs] at h; simpa [hs] using h
      | fail => rw [hs] at h; simp at h

/-- A call ends one way: the model is a function of the code and the
    calldata. So two theorems about the same bytes are about the same
    outcome. -/
theorem Runs.unique {cd : Call} {code : List Nat} {a b : Outcome} (ha : Runs cd code a) (hb : Runs cd code b) :
    a = b := by
  obtain ⟨fa, ha⟩ := ha
  obtain ⟨fb, hb⟩ := hb
  have h1 := exec_more cd code fa fb _ _ ha
  have h2 := exec_more cd code fb fa _ _ hb
  rw [Nat.add_comm] at h2
  exact Option.some.inj (h1.symm.trans h2)

/-- Checked steps that stop at a state: the machine gets to a state it describes. -/
theorem crun_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {b : CState} {out : Outcome}
    (k : ∀ m', StateOk μ cd L env g b m' → Reaches cd c.code m' out) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .at b → Reaches cd c.code m out
  | 0, s, _, m, hs, h => by
      simp only [crun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hcd hs hstep
        exact reaches_next hm' (crun_at hc hcd k n s' w' m' hs' h)
      · cases h
      · cases h

/-- Checked steps that end in RETURN: the machine returns the kernel's outputs. -/
theorem crun_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .done →
        Reaches cd c.code m (.returns (c.outs.map (den μ cd L env g)))
  | 0, _, _, _, _, h => by simp [crun] at h
  | n + 1, s, w, m, hs, h => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hcd hs hstep
        exact reaches_next hm' (crun_done hc hcd n s' w' m' hs' h)
      · rename_i hstep
        exact reaches_done (cstep_done hc hcd hs hstep)
      · cases h

/-! ### A branch on a region parameter -/

theorem rel_map {cd : Call} {L : Loops} {env : Env} {g : List Node} {f : Tag → Tag}
    (hf : ∀ t v, TagOk μ cd L env g t v → TagOk μ cd L env g (f t) v) :
    ∀ (ts : List Tag) (st : List Nat), Rel (TagOk μ cd L env g) ts st → Rel (TagOk μ cd L env g) (ts.map f) st
  | [], [], _ => by simp [Rel]
  | [], _ :: _, h => by simp [Rel] at h
  | _ :: _, [], h => by simp [Rel] at h
  | t :: ts, v :: st, h => ⟨hf t v h.1, rel_map hf ts st h.2⟩

theorem toPos_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {k : Nat} (hk : env k ≠ 0) :
    ∀ (t : Tag) (v : Nat), TagOk μ cd L env g t v → TagOk μ cd L env g (toPos k t) v
  | .exact j, v, h => by
      simp only [toPos]
      split
      · rename_i hj
        subst hj
        have h1 : v = env j := h.1
        exact ⟨h.1, h.2, by omega⟩
      · exact h
  | .lit _, _, h => h
  | .val _ _, _, h => h
  | .is _, _, h => h
  | .word _, _, h => h
  | .pos _, _, h => h
  | .pred _, _, h => h
  | .slot _ _ _ _, _, h => h

theorem toZero_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {k : Nat} (hk : env k = 0) :
    ∀ (t : Tag) (v : Nat), TagOk μ cd L env g t v → TagOk μ cd L env g (toZero k t) v
  | .exact j, v, h => by
      simp only [toZero]
      split
      · rename_i hj
        subst hj
        have h1 : v = env j := h.1
        show v = 0
        omega
      · exact h
  | .lit _, _, h => h
  | .val _ _, _, h => h
  | .is _, _, h => h
  | .word _, _, h => h
  | .pos _, _, h => h
  | .pred _, _, h => h
  | .slot _ _ _ _, _, h => h

/-- The machine takes the JUMPI when the parameter is not zero and passes it
    when it is; either way the matching state describes it. -/
theorem cfork_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {k : Nat} {s t f : CState} {m : Machine} (hs : StateOk μ cd L env g s m) (h : cfork c k s = some (t, f)) :
    ∃ m', step cd c.code m = .next m' ∧
      ((env k ≠ 0 ∧ StateOk μ cd L env g t m') ∨ (env k = 0 ∧ StateOk μ cd L env g f m')) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold cfork at h
  split at h
  · rename_i len hi
    simp only at h
    split at h
    · rename_i d j tl
      split at h
      · rename_i hcond
        obtain ⟨hj, hd⟩ := hcond
        subst hj
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
        obtain ⟨vc, sl1, rfl, hvc, ht⟩ := rel_cons hs1
        have hv : vc = env j := hvc.1
        have hdec := instr_decode hc hi
        by_cases hz : vc = 0
        · refine ⟨⟨mpc + len, sl1, mem⟩, by simp [step, hdec, execI, hz], Or.inr ⟨by omega, rfl, ?_, hmem⟩⟩
          exact rel_map (toZero_ok (by omega)) tl sl1 ht
        · refine ⟨⟨d, sl1, mem⟩, by simp [step, hdec, execI, hz, dest_sound hc hd], Or.inl ⟨by omega, rfl, ?_, hmem⟩⟩
          exact rel_map (toPos_ok (by omega)) tl sl1 ht
      · cases h
    · cases h
  · cases h

/-- FORK. Checked steps up to a JUMPI on parameter `k`: what holds from the
    taken state when `k` is not zero and from the other when it is, holds from here. -/
theorem fork_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {n k : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkOk μ c n a k taken fall w = true) {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (kT : env k ≠ 0 → ∀ m', StateOk μ cd L env g taken m' → Reaches cd c.code m' out)
    (kF : env k = 0 → ∀ m', StateOk μ cd L env g fall m' → Reaches cd c.code m' out) :
    Reaches cd c.code m out := by
  unfold forkOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine crun_at hc hcd (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cfork_sound hc hs' hf
      rcases hcase with ⟨hk, ht⟩ | ⟨hk, hf'⟩
      · exact reaches_next hstep (kT hk m'' ht)
      · exact reaches_next hstep (kF hk m'' hf')
    · cases h
  · cases h

theorem all2_rel {α β γ : Type} {p : α → β → Bool} {R : β → γ → Prop} {R' : α → γ → Prop}
    (hp : ∀ a b v, p a b = true → R b v → R' a v) :
    ∀ (as : List α) (bs : List β) (vs : List γ), all2 p as bs = true → Rel R bs vs → Rel R' as vs
  | [], [], [], _, _ => by simp [Rel]
  | [], [], _ :: _, _, h => by simp [Rel] at h
  | [], _ :: _, _, h, _ => by simp [all2] at h
  | _ :: _, [], _, h, _ => by simp [all2] at h
  | _ :: _, _ :: _, [], _, h => by simp [Rel] at h
  | a :: as, b :: bs, v :: vs, h, hr => by
      simp only [all2, Bool.and_eq_true] at h
      exact ⟨hp a b v h.1 hr.1, all2_rel hp as bs vs h.2 hr.2⟩

/-! ### A branch on a node's value -/

/-- What a path knows about a condition: it took the branch for nonzero, or the other. -/
def Chosen (v : Nat) : Bool → Prop
  | true => v ≠ 0
  | false => v = 0

theorem cforkVal_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {x : Nat} {s t f : CState} {m : Machine} (hs : StateOk μ cd L env g s m)
    (h : cforkVal μ c x s = some (t, f)) :
    ∃ m', step cd c.code m = .next m' ∧
      ((Chosen (den μ cd L env g x) true ∧ StateOk μ cd L env g t m') ∨
        (Chosen (den μ cd L env g x) false ∧ StateOk μ cd L env g f m')) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold cforkVal at h
  split at h
  · rename_i len hi
    simp only at h
    split at h
    · rename_i d a tl
      split at h
      · rename_i hcond
        obtain ⟨hex, hd⟩ := hcond
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
        obtain ⟨vc, sl1, rfl, hvc, ht⟩ := rel_cons hs1
        have hv : vc = den μ cd L env g x := (exactIs_sound hc hcd hvc hex).1
        have hdec := instr_decode hc hi
        by_cases hz : vc = 0
        · exact ⟨⟨mpc + len, sl1, mem⟩, by simp [step, hdec, execI, hz], Or.inr ⟨by rw [← hv]; exact hz, rfl, ht, hmem⟩⟩
        · exact ⟨⟨d, sl1, mem⟩, by simp [step, hdec, execI, hz, dest_sound hc hd],
            Or.inl ⟨by rw [← hv]; exact hz, rfl, ht, hmem⟩⟩
      · cases h
    · cases h
  · cases h

/-- BRANCH. Checked steps up to a JUMPI on node `x`: what holds from the taken
    state when `x` is not zero and from the other when it is, holds from here.
    Two branches join by ending in the same state and sharing what follows. -/
theorem forkVal_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {n x : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkValOk μ c n a x taken fall w = true) {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (kT : Chosen (den μ cd L env g x) true → ∀ m', StateOk μ cd L env g taken m' → Reaches cd c.code m' out)
    (kF : Chosen (den μ cd L env g x) false → ∀ m', StateOk μ cd L env g fall m' → Reaches cd c.code m' out) :
    Reaches cd c.code m out := by
  unfold forkValOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine crun_at hc hcd (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cforkVal_sound hc hcd hs' hf
      rcases hcase with ⟨hk, ht⟩ | ⟨hk, hf'⟩
      · exact reaches_next hstep (kT hk m'' ht)
      · exact reaches_next hstep (kF hk m'' hf')
    · cases h
  · cases h

theorem slotChoose_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {x : Nat} {nz : Bool} (hfact : Chosen (den μ cd L env g x) nz) (b a : Tag) (v : Nat)
    (h : slotChoose μ c x nz b a = true) (ha : TagOk μ cd L env g a v) : TagOk μ cd L env g b v := by
  simp only [slotChoose, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact ha
  · split at h
    · rename_i o
      split at h
      · rename_i x' t e hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hx, hlt⟩, harm⟩ := h
        subst hx
        obtain ⟨hval, hw⟩ := exactIs_sound hc hcd ha harm
        refine ⟨?_, hw⟩
        rw [den_ite μ cd L env g (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2]
        cases nz with
        | true =>
          have hne : den μ cd L env g x' ≠ 0 := hfact
          simp only [if_true] at hval
          rw [if_neg hne]
          exact hval
        | false =>
          have he : den μ cd L env g x' = 0 := hfact
          have hval' : v = den μ cd L env g e := by simpa using hval
          rw [if_pos he]
          exact hval'
      · cases h
    · cases h

/-- CHOOSE. On a path that knows which way the condition went, the arm it
    computed is the `ite` node. -/
theorem choose_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {x : Nat} {nz : Bool} (hfact : Chosen (den μ cd L env g x) nz) {a b : CState}
    {m : Machine} (h : chooseOk μ c x nz a b = true) (hm : StateOk μ cd L env g a m) : StateOk μ cd L env g b m := by
  simp only [chooseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, hslots⟩, hmem⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotChoose_sound hc hcd hfact) _ _ _ hslots mst, ?_⟩
  rw [hmem]
  exact mmem

/-- SEGMENT. An accepted segment carries any machine its first state describes
    to one its last state describes; what holds from there holds from here. -/
theorem seg_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {n : Nat} {a b : CState} {w : List Nat} (h : segOk μ c n a b w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (k : ∀ m', StateOk μ cd L env g b m' → Reaches cd c.code m' out) : Reaches cd c.code m out := by
  unfold segOk at h
  split at h
  · rename_i s hrun
    have : s = b := by simpa using h
    subst this
    exact crun_at hc hcd k n a w m hm hrun
  · cases h

/-- LAST SEGMENT. An accepted final segment returns the kernel's output values. -/
theorem last_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {n : Nat} {a : CState} {w : List Nat} (h : lastOk μ c n a w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) :
    Reaches cd c.code m (.returns (c.outs.map (den μ cd L env g))) := by
  unfold lastOk at h
  split at h
  · rename_i hrun
    exact crun_done hc hcd n a w m hm hrun
  · cases h

/-! ### Requirements -/

/-- Every requirement in the list is known to hold. -/
def Held (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List (Nat × List Nat) → Prop
  | [] => True
  | (r, _) :: reqs => den μ cd L env g r ≠ 0 ∧ Held μ cd L env g reqs

theorem Held.nil {cd : Call} {L : Loops} {env : Env} {g : List Node} : Held μ cd L env g [] := trivial

theorem Held.cons {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List (Nat × List Nat)} (hr : Chosen (den μ cd L env g r) true) (h : Held μ cd L env g reqs) :
    Held μ cd L env g ((r, data) :: reqs) := ⟨hr, h⟩

theorem outcomeOf_held {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs : List Nat} :
    ∀ {reqs : List (Nat × List Nat)}, Held μ cd L env g reqs →
      outcomeOf μ cd L env g outs reqs = .returns (outs.map (den μ cd L env g))
  | [], _ => rfl
  | (r, _) :: reqs, ⟨hr, hrest⟩ => by
      simp only [outcomeOf, if_neg hr]
      exact outcomeOf_held hrest

/-- The first requirement that fails is one whose data is `data`: those before
    it are known to hold. -/
def FailsAt (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List (Nat × List Nat) → List Nat → Prop
  | [], _ => False
  | (r, d) :: reqs, data =>
    (den μ cd L env g r = 0 ∧ d = data) ∨ (den μ cd L env g r ≠ 0 ∧ FailsAt μ cd L env g reqs data)

theorem FailsAt.here {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List (Nat × List Nat)} (hr : Chosen (den μ cd L env g r) false) :
    FailsAt μ cd L env g ((r, data) :: reqs) data := Or.inl ⟨hr, rfl⟩

theorem FailsAt.skip {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {d data : List Nat}
    {reqs : List (Nat × List Nat)} (hr : Chosen (den μ cd L env g r) true) (h : FailsAt μ cd L env g reqs data) :
    FailsAt μ cd L env g ((r, d) :: reqs) data := Or.inr ⟨hr, h⟩

theorem outcomeOf_failsAt {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs data : List Nat} :
    ∀ {reqs : List (Nat × List Nat)}, FailsAt μ cd L env g reqs data →
      outcomeOf μ cd L env g outs reqs = .reverts data
  | [], h => nomatch h
  | (r, d) :: reqs, h => by
      rcases h with ⟨hz, rfl⟩ | ⟨hnz, hrest⟩
      · simp only [outcomeOf, if_pos hz]
      · simp only [outcomeOf, if_neg hnz]
        exact outcomeOf_failsAt hrest

/-- LAST SEGMENT of a kernel with requirements, each known to hold on this
    path: returning the outputs is the kernel's outcome. -/
theorem last_held [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {n : Nat} {a : CState} {w : List Nat} (h : lastOk μ c n a w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) {reqs : List (Nat × List Nat)} (hr : Held μ cd L env g reqs) :
    Reaches cd c.code m (outcomeOf μ cd L env g c.outs reqs) := by
  rw [outcomeOf_held hr]
  exact last_sound hc hcd h hm

theorem readLits_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {mt : List (Nat × Tag)}
    {mem : List (Nat × Nat)} (hm : MemOk μ cd L env g mt mem) :
    ∀ (n off : Nat) (ws : List Nat), readLits mt off n = some ws → readWords mem off n = some ws
  | 0, _, ws, h => by simpa [readLits, readWords] using h
  | n + 1, off, ws, h => by
      simp only [readLits] at h
      split at h
      · rename_i w ws' hl hr
        cases h
        obtain ⟨val, hval, hok⟩ := mem_lookup mt mem off _ hm hl
        have hv : val = w := hok
        subst hv
        simp [readWords, hval, readLits_sound hm n (off + 32) ws' hr]
      · cases h

theorem crevert_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s : CState} {m : Machine} {data : List Nat} (hs : StateOk μ cd L env g s m) (h : crevert c s = some data) :
    step cd c.code m = .done (.reverts data) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold crevert at h
  split at h
  · rename_i len hi
    simp only at h
    split at h
    · rename_i o k t
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
      obtain ⟨sl1, rfl, _⟩ := rel_lit hs1
      split at h
      · rename_i hk
        cases h
        simp [step, instr_decode hc hi, execI, hk]
      · rename_i hk
        split at h
        · rename_i ho
          split at h
          · rename_i ws hread
            cases h
            simp [step, instr_decode hc hi, execI, hk, ho, readLits_sound hmem _ _ _ hread]
          · cases h
        · cases h
    · cases h
  · cases h

/-- REVERT. Checked steps up to a REVERT: the machine reverts with the data
    the checker read there. -/
theorem revert_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    (hcd : ∀ o, cd o < W) {n : Nat} {a : CState} {w data : List Nat} (h : revertOk μ c n a w data = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) : Reaches cd c.code m (.reverts data) := by
  unfold revertOk at h
  split at h
  · rename_i s hrun
    have hdata : crevert c s = some data := by simpa using h
    exact crun_at hc hcd (b := s) (fun m' hs' => reaches_done (crevert_sound hc hs' hdata)) n a w m hm hrun
  · cases h

/-- On a path where the first requirement to fail has this data, reverting
    with it is the kernel's outcome. -/
theorem revert_at {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs data : List Nat}
    {reqs : List (Nat × List Nat)} (hf : FailsAt μ cd L env g reqs data) {code : List Nat} {m : Machine}
    (h : Reaches cd code m (.reverts data)) : Reaches cd code m (outcomeOf μ cd L env g outs reqs) := by
  rw [outcomeOf_failsAt hf]
  exact h

/-- The machine starts as the first checker state says: at offset 0, empty. -/
theorem start_ok (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : StateOk μ cd L env g ⟨0, [], []⟩ ⟨0, [], []⟩ :=
  ⟨rfl, by simp [Rel], fun k t h => by simp [lookup] at h⟩

end Adder
