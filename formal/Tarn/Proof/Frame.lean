/- Frame conditions for ordered machine steps. -/
import Tarn.Proof.Sound

namespace Tarn.Kernel

variable {μ : Nat}

/-! ### Where an instruction writes -/

/-- Whether an instruction writes memory. -/
def _root_.Tarn.Instr.writes : Instr → Bool
  | .mstore | .mstore8 | .cdcopy | .codecopy | .mcopy | .extcodecopy | .staticcall => true
  | _ => false

/-- Where an instruction writes memory, from the stack it finds: an offset
    and how many bytes. -/
def wrote (i : Instr) (st : List Nat) : Option (Nat × Nat) :=
  match i, st with
  | .mstore, o :: _ => some (o, 32)
  | .mstore8, o :: _ => some (o, 1)
  | .cdcopy, d :: _ :: n :: _ => some (d, n)
  | .extcodecopy, _ :: d :: _ :: n :: _ => some (d, n)
  | .mcopy, d :: _ :: n :: _ => some (d, n)
  | .codecopy, d :: _ :: n :: _ => some (d, n)
  | .staticcall, _ :: _ :: _ :: _ :: d :: n :: _ => some (d, n)
  | _, _ => none

theorem wrote_none {i : Instr} (h : i.writes = false) (st : List Nat) : wrote i st = none := by
  cases i <;> first | rfl | exact absurd h (by decide)

/-- An instruction changes memory only where it writes. -/
theorem execI_frame {cd : Call} {code : List Nat} {i : Instr} {nxt : Nat} {m m' : Machine}
    (h : execI cd code i nxt m = .next m') (k : Nat)
    (hk : ∀ o n, wrote i m.stack = some (o, n) → k < o ∨ o + n ≤ k) : m'.mem k = m.mem k := by
  obtain ⟨pc, st, mem⟩ := m
  cases i
  case mstore =>
    simp only [execI] at h
    split at h
    · cases h
      exact storeWord_out mem _ _ (hk _ 32 rfl)
    · cases h
  case mstore8 =>
    simp only [execI] at h
    split at h
    · cases h
      have := hk _ 1 rfl
      simp only [storeByte]
      rw [ite_eq_right (by omega)]
    · cases h
  case staticcall =>
    simp only [execI] at h
    split at h
    · have away := hk _ _ rfl
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
          simp only [copyBytes]
          rw [ite_eq_right (by omega)]
        · cases h
          rfl
      · split at h <;> cases h
    · cases h
  case cdcopy =>
    simp only [execI] at h
    split at h
    · cases h
      have := hk _ _ rfl
      simp only [copyData]
      rw [ite_eq_right (by omega)]
    · cases h
  case mcopy | extcodecopy | codecopy =>
    simp only [execI] at h
    split at h
    · cases h
      have := hk _ _ rfl
      simp only [copyCode, copyMem]
      rw [ite_eq_right (by omega)]
    · cases h
  all_goals
    simp only [execI] at h
    first
    | (cases h; rfl)
    | cases h
    | (split at h <;> first
        | (cases h; rfl)
        | cases h
        | (split at h <;> first
            | (cases h; rfl)
            | cases h
            | (split at h <;> first | (cases h; rfl) | cases h)))

/-! ### Where the writes remembered reach -/

/-- Whether a write remembered may reach offset `k`, the parameters being
    `env`. -/
def Seg.covers (env : Env) (w : Seg) (k : Nat) : Prop :=
  match w.place with
  | .lit off => off ≤ k ∧ k < off + w.len
  | .when _ _ off => off ≤ k ∧ k < off + w.len
  | .gone off => off ≤ k ∧ k < off + w.len
  | .past j off _ => env j + off ≤ k ∧ k < env j + off + w.len
  -- A store there whose test fails writes word 0.
  | .region j _ => k < 32 ∨ (env.base j ≤ k ∧ k < env.base j + 32 * env.cap j)

/-- A write that is not a region's: none of the rules here adds one. -/
def Seg.plain (w : Seg) : Prop := ∀ j lo, w.place ≠ .region j lo

/-- The writes remembered grew, by `add`, none of it a region's, and
    memory changed only where those reach. -/
def Grew (env : Env) (old new : List Seg) (mem mem' : Nat → Nat) : Prop :=
  ∃ add, new = add ++ old ∧ (∀ w, w ∈ add → w.plain) ∧ ∀ k, (∀ w, w ∈ add → ¬ w.covers env k) → mem' k = mem k

theorem Grew.none {env : Env} {ws : List Seg} {mem mem' : Nat → Nat} (h : ∀ k, mem' k = mem k) :
    Grew env ws ws mem mem' :=
  ⟨[], rfl, fun _ hw => (by cases hw), fun k _ => h k⟩

theorem Grew.trans {env : Env} {a b c : List Seg} {m1 m2 m3 : Nat → Nat} (h1 : Grew env a b m1 m2)
    (h2 : Grew env b c m2 m3) : Grew env a c m1 m3 := by
  obtain ⟨add1, rfl, p1, k1⟩ := h1
  obtain ⟨add2, rfl, p2, k2⟩ := h2
  refine ⟨add2 ++ add1, by simp, fun w hw => ?_, fun k hk => ?_⟩
  · rcases List.mem_append.mp hw with h | h
    · exact p2 w h
    · exact p1 w h
  rw [k2 k (fun w hw => hk w (by simp [hw])), k1 k (fun w hw => hk w (by simp [hw]))]

theorem segsAt_plain {c : Ctx} {d : Tag} {w w' : List Nat} {ps : List Place} (hp : placesOf c d w = some (ps, w'))
    (n : Nat) (t : Tag) (s : Nat) : ∀ x, x ∈ segsAt n t s ps → x.plain := by
  unfold placesOf at hp
  split at hp
  · cases hp
    intro x hx j lo
    simp only [segsAt, List.mem_singleton] at hx
    subst hx
    simp
  · split at hp
    · split at hp
      · cases hp
        intro x hx j lo
        simp only [segsAt, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl <;> simp
      · cases hp
    · cases hp
  · cases hp
    intro x hx j lo
    simp only [segsAt, List.mem_singleton] at hx
    subst hx
    simp
  · cases hp

/-- A write at the places `placesOf` gives reaches every byte from the
    offset its tag is. -/
theorem places_cover [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {d : Tag} {a : Nat} (hd : TagOk μ cd L env g d a) {w w' : List Nat} {ps : List Place}
    (hp : placesOf c d w = some (ps, w')) (n : Nat) (t : Tag) (s : Nat) (k : Nat) (h1 : a ≤ k) (h2 : k < a + n) :
    ∃ x, x ∈ segsAt n t s ps ∧ x.covers env k := by
  unfold placesOf at hp
  split at hp
  · rename_i w0 o
    cases hp
    have ha : a = o := hd
    subst ha
    exact ⟨⟨.lit a, n, t, s⟩, by simp [segsAt], ⟨h1, h2⟩⟩
  · rename_i p b w1
    split at hp
    · rename_i c0 c1 h0 h1'
      split at hp
      · rename_i hbit
        cases hp
        have ha : a = den μ cd L env g p := hd.1
        rcases isBit_sound (cd := cd) (L := L) (env := env) hc hbit with hz | hone
        · have e : a = c0 := ha.trans (evalAt_sound hc hz _ _ _ h0)
          subst e
          exact ⟨⟨.when b 0 a, n, t, s⟩, by simp [segsAt], ⟨h1, h2⟩⟩
        · have e : a = c1 := ha.trans (evalAt_sound hc hone _ _ _ h1')
          subst e
          exact ⟨⟨.when b 1 a, n, t, s⟩, by simp [segsAt], ⟨h1, h2⟩⟩
      · cases hp
    · cases hp
  · rename_i w0 j off lo hi
    cases hp
    obtain ⟨ha, _⟩ := hd
    subst ha
    exact ⟨⟨.past j off lo, n, t, s⟩, by simp [segsAt], ⟨h1, h2⟩⟩
  · cases hp

/-- What the checker adds for a CODECOPY reaches every byte copied. -/
theorem copyTags_adds (env : Env) : ∀ (n : Nat) (src : List Nat) (dest : Nat) (mem : List Seg),
    ∃ add, copyTags src dest n mem = add ++ mem ∧ (∀ w, w ∈ add → w.plain) ∧
      ∀ k, dest ≤ k → k < dest + 32 * n → ∃ w, w ∈ add ∧ w.covers env k
  | 0, _, _, mem => ⟨[], rfl, fun _ hw => (by cases hw), fun k h1 h2 => by
      rw [Nat.mul_zero, Nat.add_zero] at h2
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
  | n + 1, src, dest, mem => by
      obtain ⟨add, he, hpl, hcov⟩ := copyTags_adds env n (drop 32 src) (dest + 32)
        (Seg.word dest (.lit (loadWord (fun k => src.getD k 0) 0)) :: mem)
      refine ⟨add ++ [Seg.word dest (.lit (loadWord (fun k => src.getD k 0) 0))], ?_, fun w hw => ?_,
        fun k h1 h2 => ?_⟩
      · simp only [copyTags]
        rw [he, List.append_assoc]
        rfl
      · rcases List.mem_append.mp hw with h | h
        · exact hpl w h
        · have := List.mem_singleton.mp h
          subst this
          intro j lo
          simp
      rcases Nat.lt_or_ge k (dest + 32) with hlt | hge
      · refine ⟨Seg.word dest (.lit (loadWord (fun k => src.getD k 0) 0)),
          List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), ?_⟩
        show dest ≤ k ∧ k < dest + 32
        exact ⟨h1, hlt⟩
      · obtain ⟨w, hw, hc⟩ := hcov k hge (by rw [Nat.mul_succ] at h2; omega)
        exact ⟨w, List.mem_append.mpr (Or.inl hw), hc⟩

/-! ### One checked instruction -/

theorem cslot_adds {c : Ctx} {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat}
    (h : cslot μ c i nxt s w = some (s', w')) : s'.mem = s.mem ∧ i.writes = false := by
  unfold cslot at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem cword_adds {c : Ctx} {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat}
    (h : cword μ c i nxt s w = some (s', w')) : s'.mem = s.mem ∧ i.writes = false := by
  unfold cword at h
  split at h
  · cases h
  · split at h
    · rename_i o args hn
      split at h
      · rename_i hcond
        cases h
        refine ⟨rfl, ?_⟩
        rcases hcond.2.2 with ⟨rfl,_⟩ | ⟨⟨_,rfl⟩ | ⟨_,rfl⟩,_⟩
        · cases o <;> rfl
        · rfl
        · rfl
      · cases h
    · cases h

theorem ccall_adds {c : Ctx} {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat}
    (h : ccall μ c i nxt s w = some (s', w')) : s'.mem = s.mem ∧ i.writes = false := by
  unfold ccall at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · cases h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
    · cases h
  · cases h

/-- What one accepted instruction does to the writes remembered and to
    memory: it adds writes, and memory changes only where those reach. -/
def Adds (env : Env) (i : Instr) (s s' : CState) (st : List Nat) : Prop :=
  ∃ add, s'.mem = add ++ s.mem ∧ (∀ x, x ∈ add → x.plain) ∧
    ∀ o n, wrote i st = some (o, n) → ∀ k, o ≤ k → k < o + n → ∃ x, x ∈ add ∧ x.covers env k

theorem Adds.of_same {env : Env} {i : Instr} {s s' : CState} {st : List Nat} (h : s'.mem = s.mem ∧ i.writes = false) :
    Adds env i s s' st :=
  ⟨[], by simpa using h.1, fun _ hx => (by cases hx), fun o n hw => by rw [wrote_none h.2] at hw; cases hw⟩

theorem cstore_adds [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {st : List Nat}
    (hs : Rel (TagOk μ cd L env g) s.tags st) (h : cstore μ c i nxt s w = some (s', w')) : Adds env i s s' st := by
  obtain ⟨spc, tags, mt⟩ := s
  simp only at hs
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
        obtain ⟨hko, hbo, hk5, hbit, _⟩ := hcond
        obtain ⟨vo, sl0, rfl, ho, _⟩ := rel_cons hs
        have hoff : vo = Op.eval .shl [5, den μ cd L env g b] := by
          rw [ho.1, den_op μ cd L env g (ctx_node hc hno) ⟨hko, hbo, trivial⟩]
          simp only [List.map, isNum_sound hc hk5]
        refine ⟨[Seg.word 0 (.is m0), Seg.word 32 (.is m1)], rfl, fun x hx j lo => ?_, fun o' n hw k h1 h2 => ?_⟩
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl <;> simp
        simp only [wrote] at hw
        cases hw
        rcases isBit_sound (cd := cd) (L := L) (env := env) hc hbit with hz | hone
        · have hvo : vo = 0 := by rw [hoff, hz]; simp [Op.eval]
          subst hvo
          exact ⟨Seg.word 0 (.is m0), by simp, ⟨h1, h2⟩⟩
        · have h32 : (1 * 2 ^ 5) % W = 32 := by decide
          have hvo : vo = 32 := by rw [hoff, hone]; simpa [Op.eval] using h32
          subst hvo
          exact ⟨Seg.word 32 (.is m1), by simp, ⟨h1, h2⟩⟩
      · cases h
    · cases h
  · cases h

theorem cway_adds {c : Ctx} {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat}
    (h : cway μ c i nxt s w = some (s', w')) : s'.mem = s.mem ∧ i.writes = false := by
  unfold cway at h
  split at h
  · split at h <;> cases h
    exact ⟨rfl, rfl⟩
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

theorem cbytes_adds [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {st : List Nat}
    (hs : Rel (TagOk μ cd L env g) s.tags st) (h : cbytes μ c i nxt s w = some (s', w')) : Adds env i s s' st := by
  obtain ⟨spc, tags, mt⟩ := s
  simp only at hs
  unfold cbytes at h
  split at h
  · rename_i p v ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i ps w1 hp
      split at h
      · cases h
        obtain ⟨a, sl0, rfl, ha, _⟩ := rel_cons hs
        refine ⟨segsAt 32 v 0 ps, rfl, segsAt_plain hp 32 v 0, fun o n hw k h1 h2 => ?_⟩
        simp only [wrote] at hw
        cases hw
        exact places_cover hc ha hp 32 v 0 k h1 h2
      · cases h
    · cases h
  · rename_i j off lo hi v ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i ps w1 hp
      split at h
      · cases h
        obtain ⟨a, sl0, rfl, ha, _⟩ := rel_cons hs
        refine ⟨segsAt 32 v 0 ps, rfl, segsAt_plain hp 32 v 0, fun o n hw k h1 h2 => ?_⟩
        simp only [wrote] at hw
        cases hw
        exact places_cover hc ha hp 32 v 0 k h1 h2
      · cases h
    · cases h
  · rename_i d v ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i ps w1 hp
      cases h
      obtain ⟨a, sl0, rfl, ha, _⟩ := rel_cons hs
      refine ⟨segsAt 1 v 31 ps, rfl, segsAt_plain hp 1 v 31, fun o n hw k h1 h2 => ?_⟩
      simp only [wrote] at hw
      cases hw
      exact places_cover hc ha hp 1 v 31 k h1 h2
    · cases h
  · rename_i d o n ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i t w1 hdt
      split at h
      · rename_i ps w2 hp
        split at h
        · cases h
          obtain ⟨a, vo, vn, sl, rfl, ha, _, hn', _⟩ := rel_cons3 hs
          have hvn : vn = n := hn'
          subst hvn
          refine ⟨segsAt vn t 0 ps, rfl, segsAt_plain hp vn t 0, fun o' n' hw k h1 h2 => ?_⟩
          simp only [wrote] at hw
          cases hw
          exact places_cover hc ha hp vn t 0 k h1 h2
        · cases h
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
          exact Adds.of_same ⟨rfl, rfl⟩
        · cases h
      · cases h
    · cases h
  · exact Adds.of_same (cway_adds h)

theorem cexec_adds {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {st : List Nat}
    (hs : Rel (TagOk μ cd L env g) s.tags st) (h : cexec μ c i nxt s w = .next s' w') : Adds env i s s' st := by
  obtain ⟨spc, tags, mt⟩ := s
  simp only at hs
  cases i
  case mstore =>
    simp only [cexec] at h
    split at h
    · split at h
      · cases h
        obtain ⟨sl, rfl, _⟩ := rel_lit hs
        refine ⟨[_], rfl, fun x hx j lo => ?_, fun o' n hw k h1 h2 => ?_⟩
        · have := List.mem_singleton.mp hx
          subst this
          simp
        simp only [wrote] at hw
        cases hw
        exact ⟨_, List.mem_singleton.mpr rfl, ⟨h1, h2⟩⟩
      · cases h
    · cases h
  case codecopy =>
    simp only [cexec] at h
    split at h
    · split at h
      · rename_i hcond
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, hs2⟩ := rel_lit hs1
        obtain ⟨sl2, rfl, _⟩ := rel_lit hs2
        obtain ⟨add, he, hpl, hcov⟩ := copyTags_adds env _ _ _ mt
        refine ⟨add, he, hpl, fun o' n hw k h1 h2 => ?_⟩
        simp only [wrote] at hw
        cases hw
        exact hcov k h1 (by have := hcond.2; omega)
      · cases h
    · cases h
  all_goals
    simp only [cexec] at h
    first
    | (cases h; exact Adds.of_same ⟨rfl, rfl⟩)
    | cases h
    | (split at h <;> first
        | (cases h; exact Adds.of_same ⟨rfl, rfl⟩)
        | cases h
        | (split at h <;> first
            | (cases h; exact Adds.of_same ⟨rfl, rfl⟩)
            | cases h
            | (split at h <;> first | (cases h; exact Adds.of_same ⟨rfl, rfl⟩) | cases h)))

/-- One accepted instruction: the writes remembered grow, and memory
    changes only where the writes added reach. -/
theorem rawStep_grew [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s s' : CState} {w w' : List Nat} {m m' : Machine}
    (hs : StateOk μ cd L env g s m) (h : rawStep μ c s w = .next s' w') (hm' : step cd c.code m = .next m') :
    Grew env s.mem s'.mem m.mem m'.mem := by
  unfold rawStep at h
  split at h
  · rename_i i len hi
    obtain ⟨hpc, hst, _⟩ := hs
    have he : execI cd c.code i (m.pc + len) m = .next m' := by
      unfold step at hm'
      rw [hpc, instr_decode hc hi] at hm'
      rw [hpc]
      exact hm'
    have hadds : Adds env i s s' m.stack := by
      split at h
      · rename_i s1 w1 hx
        cases h
        exact Adds.of_same (cslot_adds hx)
      · split at h
        · rename_i s1 w1 hx
          cases h
          exact Adds.of_same (cword_adds hx)
        · split at h
          · rename_i s1 w1 hx
            cases h
            exact Adds.of_same (ccall_adds hx)
          · split at h
            · rename_i s1 w1 hx
              cases h
              exact cstore_adds hc hst hx
            · split at h
              · rename_i s1 w1 hx
                cases h
                exact cbytes_adds hc hst hx
              · exact cexec_adds hst h
    obtain ⟨add, he', hpl, hcov⟩ := hadds
    refine ⟨add, he', hpl, fun k hk => execI_frame he k (fun o n hw => ?_)⟩
    rcases Nat.lt_or_ge k o with h1 | h1
    · exact Or.inl h1
    · rcases Nat.lt_or_ge k (o + n) with h2 | h2
      · obtain ⟨x, hx, hc'⟩ := hcov o n hw k h1 h2
        exact absurd hc' (hk x hx)
      · exact Or.inr h2
  · cases h

/-! ### A region of memory -/

/-- Stretches of memory, each an offset and a length. -/
abbrev Region := List (Nat × Nat)

def inRegion (R : Region) (k : Nat) : Prop := ∃ p, p ∈ R ∧ p.1 ≤ k ∧ k < p.1 + p.2

/-- The `len` bytes from `off` on lie in one stretch of the region. -/
def within (R : Region) (off len : Nat) : Bool :=
  R.any fun p => decide (p.1 ≤ off) && decide (off + len ≤ p.1 + p.2)

/-- Stretches of memory past a parameter: the parameter, the offset from
    it and the length. -/
abbrev Span := List (Nat × Nat × Nat)

/-- Where those stretches lie, the parameters being `env`. -/
def spanAt (env : Env) : Span → Region
  | [] => []
  | p :: P => (env p.1 + p.2.1, p.2.2) :: spanAt env P

/-- The `len` bytes from `off` past parameter `j` lie in one stretch past it. -/
def withinPast (P : Span) (j off len : Nat) : Bool :=
  P.any fun p => decide (p.1 = j) && decide (p.2.1 ≤ off) && decide (off + len ≤ p.2.1 + p.2.2)

/-- A write remembered lies in the region, wherever its place puts it:
    in `R` at a literal offset, in `P` past a parameter. -/
def segIn (R : Region) (P : Span) (w : Seg) : Bool :=
  match w.place with
  | .lit off => within R off w.len
  | .when _ _ off => within R off w.len
  | .gone off => within R off w.len
  | .past j off _ => withinPast P j off w.len
  | .region _ _ => false

/-- Check every surviving write. Length differences would miss writes
    after shadow pruning. Functions enter with empty memory. -/
def writesIn (R : Region) (P : Span) (_a b : CState) : Bool := b.mem.all (segIn R P)

/-- Memory is as it was outside the region. -/
def Kept (R : Region) (mem mem' : Nat → Nat) : Prop := ∀ k, ¬ inRegion R k → mem' k = mem k

theorem Kept.refl (R : Region) (mem : Nat → Nat) : Kept R mem mem := fun _ _ => rfl

theorem Kept.trans {R : Region} {m1 m2 m3 : Nat → Nat} (h1 : Kept R m1 m2) (h2 : Kept R m2 m3) : Kept R m1 m3 :=
  fun k hk => (h2 k hk).trans (h1 k hk)

theorem Kept.same {R : Region} {mem mem' : Nat → Nat} (h : ∀ k, mem' k = mem k) : Kept R mem mem' := fun k _ => h k

theorem within_in {R : Region} {off len k : Nat} (h : within R off len = true) (h1 : off ≤ k) (h2 : k < off + len) :
    inRegion R k := by
  simp only [within, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, hlo, hhi⟩ := h
  exact ⟨p, hp, by omega, by omega⟩

theorem inRegion_left {R R' : Region} {k : Nat} (h : inRegion R k) : inRegion (R ++ R') k := by
  obtain ⟨p, hp, h'⟩ := h
  exact ⟨p, List.mem_append.mpr (Or.inl hp), h'⟩

theorem inRegion_right {R R' : Region} {k : Nat} (h : inRegion R' k) : inRegion (R ++ R') k := by
  obtain ⟨p, hp, h'⟩ := h
  exact ⟨p, List.mem_append.mpr (Or.inr hp), h'⟩

theorem withinPast_in (env : Env) {j off len k : Nat} : ∀ (P : Span), withinPast P j off len = true →
    env j + off ≤ k → k < env j + off + len → inRegion (spanAt env P) k
  | [], h, _, _ => by simp [withinPast] at h
  | p :: P, h, h1, h2 => by
      simp only [withinPast, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hj, hlo⟩, hhi⟩ | h'
      · refine ⟨(env p.1 + p.2.1, p.2.2), List.mem_cons_self, ?_, ?_⟩
        · show env p.1 + p.2.1 ≤ k
          rw [hj]
          omega
        · show k < env p.1 + p.2.1 + p.2.2
          rw [hj]
          omega
      · obtain ⟨q, hq, h'⟩ := withinPast_in env P h' h1 h2
        exact ⟨q, List.mem_cons_of_mem _ hq, h'⟩

theorem segIn_covers {env : Env} {R : Region} {P : Span} {w : Seg} {k : Nat} (h : segIn R P w = true)
    (hc : w.covers env k) : inRegion (spanAt env P ++ R) k := by
  unfold segIn at h
  unfold Seg.covers at hc
  split at h
  · rename_i off hp
    rw [hp] at hc
    exact inRegion_right (within_in h hc.1 hc.2)
  · rename_i b v off hp
    rw [hp] at hc
    exact inRegion_right (within_in h hc.1 hc.2)
  · rename_i off hp
    rw [hp] at hc
    exact inRegion_right (within_in h hc.1 hc.2)
  · rename_i j off lo hp
    rw [hp] at hc
    exact inRegion_left (withinPast_in env P h hc.1 hc.2)
  · cases h

/-- A property inherited by smaller literal ranges holds before pruning
    if it holds afterwards. Used for both frame bounds and fresh memory. -/
theorem compact_all {Q : Seg → Prop}
    (sub : ∀ w v a b, w.place = .lit a → v.place = .lit b → a ≤ b → b + v.len ≤ a + w.len → Q w → Q v) :
    ∀ n ws, (∀ w, w ∈ compact n ws → Q w) → ∀ w, w ∈ ws → Q w
  | 0, _, h => h
  | _ + 1, [], h => h
  | n + 1, w :: ws, h => by
    have tail : ∀ v, v ∈ compact n ws → Q v := by
      intro v hv
      simp only [compact] at h
      split at h
      · rename_i a hp
        cases hs : shadowed a (a+w.len) v
        · exact h v (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hv, by simp [hs]⟩))
        · obtain ⟨b,hb,h1,h2⟩ := shadowed_lit hs
          exact sub w v a b hp hb h1 h2 (h w List.mem_cons_self)
      · exact h v (List.mem_cons_of_mem _ hv)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | ht
    · simp only [compact] at h
      split at h <;> exact h _ List.mem_cons_self
    · exact compact_all sub n ws tail v ht

theorem raw_writes {R : Region} {P : Span} {c : Ctx} {s t : CState} {w u : List Nat}
    (h : cstep μ c s w = .next t u) (hw : t.mem.all (segIn R P) = true) :
    ∃ r, rawStep μ c s w = .next r u ∧ ∀ v, v ∈ r.mem → segIn R P v = true := by
  obtain ⟨r,n,hr,rfl⟩ := cstep_raw h
  refine ⟨r,hr,compact_all ?_ n r.mem (List.all_eq_true.mp hw)⟩
  intro x y a b hx hy h1 h2 ok
  simp only [segIn, hx, hy, within, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
  obtain ⟨p,hp,lo,hi⟩ := ok
  exact ⟨p,hp,by omega,by omega⟩

end Tarn.Kernel
