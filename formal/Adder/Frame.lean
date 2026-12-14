/-
What a stretch of checked code leaves of memory.

The checker follows memory as the writes made, the latest first, and an
instruction it passes only adds to them. Here that is said of the machine
too: memory changes only where the writes added reach (`cstep_grew`). So a
stretch of code whose added writes all lie in some region of memory leaves
every byte outside that region as it was (`Kept`).

That is what a function's code is checked for: the region it may write is
part of what is said of it (`FnCode`, in `Call.lean`), and a call leaves the
caller's memory outside that region. The rules here are those of
`Sound.lean` and `Loop.lean` for a set of machines that goes back a step
only where the step keeps memory outside the region (`BackIn`).

A region is stretches at literal offsets and stretches past a parameter
(`Span`): where a function writes what it was given an address for. The
second are offsets only once the parameters are (`spanAt`).
-/
import Adder.Loop

namespace Adder.Kernel

variable {μ : Nat}

/-! ### Where an instruction writes -/

/-- Whether an instruction writes memory. -/
def _root_.Adder.Instr.writes : Instr → Bool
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
      rw [if_neg (by omega)]
    · cases h
  case staticcall =>
    simp only [execI] at h
    split at h
    · have away := hk _ _ rfl
      split at h
      · cases h
      split at h
      · split at h
        · cases h
          simp only [copyBytes]
          rw [if_neg (by omega)]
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
      rw [if_neg (by omega)]
    · cases h
  case mcopy | extcodecopy | codecopy =>
    simp only [execI] at h
    split at h
    · cases h
      have := hk _ _ rfl
      simp only [copyCode, copyMem]
      rw [if_neg (by omega)]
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
theorem cstep_grew [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s s' : CState} {w w' : List Nat} {m m' : Machine}
    (hs : StateOk μ cd L env g s m) (h : cstep μ c s w = .next s' w') (hm' : step cd c.code m = .next m') :
    Grew env s.mem s'.mem m.mem m'.mem := by
  unfold cstep at h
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

/-- The first `n` writes of a list lie in the region. -/
def addedIn (R : Region) (P : Span) : Nat → List Seg → Bool
  | 0, _ => true
  | n + 1, w :: ws => segIn R P w && addedIn R P n ws
  | _ + 1, [] => false

/-- What state `b` remembers beyond what state `a` does lies in the region. -/
def writesIn (R : Region) (P : Span) (a b : CState) : Bool := addedIn R P (b.mem.length - a.mem.length) b.mem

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

theorem addedIn_all {R : Region} {P : Span} : ∀ (add rest : List Seg), addedIn R P add.length (add ++ rest) = true →
    ∀ w, w ∈ add → segIn R P w = true
  | [], _, _, _, hw => by simp at hw
  | a :: add, rest, h, w, hw => by
      simp only [List.length_cons, List.cons_append, addedIn, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact h.1
      · exact addedIn_all add rest h.2 w hw'

theorem all_addedIn {R : Region} {P : Span} : ∀ (add rest : List Seg), (∀ w, w ∈ add → segIn R P w = true) →
    addedIn R P add.length (add ++ rest) = true
  | [], _, _ => rfl
  | a :: add, rest, h => by
      simp only [List.length_cons, List.cons_append, addedIn, Bool.and_eq_true]
      exact ⟨h a (by simp), all_addedIn add rest (fun w hw => h w (by simp [hw]))⟩

theorem added_len (add old : List Seg) : (add ++ old).length - old.length = add.length := by
  rw [List.length_append]
  omega

/-- Writes that grew within the region left memory outside it as it was. -/
theorem grew_kept {env : Env} {R : Region} {P : Span} {old new : List Seg} {mem mem' : Nat → Nat}
    (hg : Grew env old new mem mem') (hw : addedIn R P (new.length - old.length) new = true) :
    Kept (spanAt env P ++ R) mem mem' := by
  obtain ⟨add, rfl, _, hk⟩ := hg
  rw [added_len] at hw
  exact fun k hout => hk k (fun w hw' hc => hout (segIn_covers (addedIn_all add old hw w hw') hc))

/-- A set of machines that holds of a machine where it holds of the next
    one, if that step left memory outside the region as it was: what a
    function's code is proved of, so that what it is proved to leave may
    be used by whoever calls it. -/
structure BackIn (cd : Call) (code : List Nat) (R : Region) (Q : Machine → Prop) : Prop where
  next : ∀ m m', step cd code m = .next m' → Kept R m.mem m'.mem → Q m' → Q m
  through : ∀ m m', Through cd code m m' → Kept R m.mem m'.mem → Q m' → Q m

instance {cd code R Q} : CoeFun (BackIn cd code R Q)
    (fun _ => ∀ m m', step cd code m = .next m' → Kept R m.mem m'.mem → Q m' → Q m) := ⟨BackIn.next⟩

theorem Back.within {cd : Call} {code : List Nat} {Q : Machine → Prop} (h : Back cd code Q) (R : Region) :
    BackIn cd code R Q :=
  ⟨fun m m' hs _ q => h m m' hs q,
   fun m m' hs _ q => h.through m m' hs q⟩

/-- A region inside another: every stretch of the first lies in a stretch of the second. -/
def regionSub (R R' : Region) : Bool := R.all fun p => within R' p.1 p.2

theorem regionSub_in {R R' : Region} (h : regionSub R R' = true) {k : Nat} (hk : inRegion R k) : inRegion R' k := by
  obtain ⟨p, hp, h1, h2⟩ := hk
  simp only [regionSub, List.all_eq_true] at h
  exact within_in (h p hp) h1 h2

theorem Kept.sub {R R' : Region} (hsub : ∀ k, inRegion R k → inRegion R' k) {mem mem' : Nat → Nat}
    (h : Kept R mem mem') : Kept R' mem mem' :=
  fun k hk => h k (fun hin => hk (hsub k hin))

theorem Kept.mono {R R' : Region} (hsub : regionSub R R' = true) {mem mem' : Nat → Nat} (h : Kept R mem mem') :
    Kept R' mem mem' :=
  h.sub (fun _ hin => regionSub_in hsub hin)

theorem BackIn.sub {cd : Call} {code : List Nat} {R R' : Region} {Q : Machine → Prop} (h : BackIn cd code R' Q)
    (hsub : ∀ k, inRegion R k → inRegion R' k) : BackIn cd code R Q :=
  ⟨fun m m' hs hk q => h m m' hs (hk.sub hsub) q,
   fun m m' hs hk q => h.through m m' hs (hk.sub hsub) q⟩

theorem BackIn.mono {cd : Call} {code : List Nat} {R R' : Region} {Q : Machine → Prop} (h : BackIn cd code R' Q)
    (hsub : regionSub R R' = true) : BackIn cd code R Q :=
  h.sub (fun _ hin => regionSub_in hsub hin)

/-- What holds where memory outside the region is still as `mem0` goes back
    a step that keeps it so. -/
theorem BackIn.kept {cd : Call} {code : List Nat} {R : Region} {Q : Machine → Prop} (h : BackIn cd code R Q)
    (mem0 : Nat → Nat) : BackIn cd code R (fun m => Kept R mem0 m.mem → Q m) :=
  ⟨fun m m' hs hk q hkm => h m m' hs hk (q (hkm.trans hk)),
   fun m m' hs hk q hkm => h.through m m' hs hk (q (hkm.trans hk))⟩

/-! ### The rules, for a region -/

theorem crun_grew [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {b : CState} : ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .at b → ∃ add, b.mem = add ++ s.mem
  | 0, s, _, _, _, h => by
      simp only [crun] at h
      cases h
      exact ⟨[], rfl⟩
  | n + 1, s, w, m, hs, h => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hs hstep
        obtain ⟨add1, h1, _⟩ := cstep_grew hc hs hstep hm'
        obtain ⟨add2, h2⟩ := crun_grew hc n s' w' m' hs' h
        exact ⟨add2 ++ add1, by rw [h2, h1, List.append_assoc]⟩
      · cases h
      · cases h

theorem crun_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {P : Span} {Q : Machine → Prop} (hQ : BackIn cd c.code (spanAt env P ++ R) Q) {b : CState}
    (k : ∀ m', StateOk μ cd L env g b m' → Q m') :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .at b →
      addedIn R P (b.mem.length - s.mem.length) b.mem = true → Q m
  | 0, s, _, m, hs, h, _ => by
      simp only [crun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h, hw => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hs hstep
        have hg := cstep_grew hc hs hstep hm'
        obtain ⟨add1, h1, _⟩ := hg
        obtain ⟨add2, h2⟩ := crun_grew hc n s' w' m' hs' h
        have hall : ∀ x, x ∈ add2 ++ add1 → segIn R P x = true := by
          have e : b.mem = (add2 ++ add1) ++ s.mem := by rw [h2, h1, List.append_assoc]
          rw [e, added_len] at hw
          exact addedIn_all _ _ hw
        have hkept : Kept (spanAt env P ++ R) m.mem m'.mem := by
          refine grew_kept (cstep_grew hc hs hstep hm') ?_
          rw [h1, added_len]
          exact all_addedIn _ _ (fun x hx => hall x (by simp [hx]))
        refine hQ m m' hm' hkept (crun_in hc hQ k n s' w' m' hs' h ?_)
        rw [h2, added_len]
        exact all_addedIn _ _ (fun x hx => hall x (by simp [hx]))
      · cases h
      · cases h

/-- A step of an instruction that writes nothing leaves memory as it was. -/
theorem step_same {cd : Call} {g : List Node} {c : Ctx} (hc : CtxOk g c) {pc : Nat} {i : Instr} {len : Nat}
    (hi : c.instr pc = some (i, len)) (hw : i.writes = false) {m m' : Machine} (hpc : m.pc = pc)
    (hs : step cd c.code m = .next m') : ∀ k, m'.mem k = m.mem k := by
  unfold step at hs
  rw [hpc, instr_decode hc hi] at hs
  exact fun k => execI_frame hs k (fun o n hw' => by rw [wrote_none hw] at hw'; cases hw')

/-- SEGMENT, in a region with stretches past a parameter. -/
theorem seg_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {P : Span} {Q : Machine → Prop} (hQ : BackIn cd c.code (spanAt env P ++ R) Q)
    {n : Nat} {a b : CState} {w : List Nat} (h : segOk μ c n a b w = true) (hw : writesIn R P a b = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (k : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m := by
  unfold segOk at h
  split at h
  · rename_i s hrun
    have : s = b := by simpa using h
    subst this
    exact crun_in hc hQ k n a w m hm hrun hw
  · cases h

/-- SEGMENT, in a region at literal offsets. -/
theorem seg_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q)
    {n : Nat} {a b : CState} {w : List Nat} (h : segOk μ c n a b w = true) (hw : writesIn R [] a b = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (k : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m :=
  seg_at (P := []) hc hQ h hw hm k

theorem cfork_at {c : Ctx} {k : Nat} {s t f : CState} (h : cfork c k s = some (t, f)) :
    t.mem = s.mem ∧ f.mem = s.mem ∧ ∃ len, c.instr s.pc = some (.jumpi, len) := by
  unfold cfork at h
  split at h
  · rename_i len hi
    split at h
    · split at h
      · cases h
        exact ⟨rfl, rfl, len, hi⟩
      · cases h
    · cases h
  · cases h

theorem cforkVal_at {c : Ctx} {x : Nat} {s t f : CState} (h : cforkVal μ c x s = some (t, f)) :
    t.mem = s.mem ∧ f.mem = s.mem ∧ ∃ len, c.instr s.pc = some (.jumpi, len) := by
  unfold cforkVal at h
  split at h
  · rename_i len hi
    split at h
    · split at h
      · cases h
        exact ⟨rfl, rfl, len, hi⟩
      · cases h
    · cases h
  · cases h

/-- A branch on a parameter, in a region with stretches past a parameter. -/
theorem fork_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {P : Span} {Q : Machine → Prop} (hQ : BackIn cd c.code (spanAt env P ++ R) Q)
    {n k : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkOk μ c n a k taken fall w = true) (hw : writesIn R P a taken = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : env k ≠ 0 → ∀ m', StateOk μ cd L env g taken m' → Q m')
    (kF : env k = 0 → ∀ m', StateOk μ cd L env g fall m' → Q m') : Q m := by
  unfold forkOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ht, _, len, hi⟩ := cfork_at hf
      refine crun_in hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun (by rw [← ht]; exact hw)
      obtain ⟨m'', hstep, hcase⟩ := cfork_sound hc hs' hf
      have hsame := Kept.same (R := spanAt env P ++ R) (step_same hc hi rfl hs'.1 hstep)
      rcases hcase with ⟨hk, ht'⟩ | ⟨hk, hf'⟩
      · exact hQ _ _ hstep hsame (kT hk m'' ht')
      · exact hQ _ _ hstep hsame (kF hk m'' hf')
    · cases h
  · cases h

/-- A branch on a parameter, in a region at literal offsets. -/
theorem fork_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q)
    {n k : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkOk μ c n a k taken fall w = true) (hw : writesIn R [] a taken = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : env k ≠ 0 → ∀ m', StateOk μ cd L env g taken m' → Q m')
    (kF : env k = 0 → ∀ m', StateOk μ cd L env g fall m' → Q m') : Q m :=
  fork_at (P := []) hc hQ h hw hm kT kF

/-- A branch on a node, in a region with stretches past a parameter. -/
theorem forkVal_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {P : Span} {Q : Machine → Prop} (hQ : BackIn cd c.code (spanAt env P ++ R) Q)
    {n x : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkValOk μ c n a x taken fall w = true) (hw : writesIn R P a taken = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : Chosen (den μ cd L env g x) true → ∀ m', StateOk μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g x) false → ∀ m', StateOk μ cd L env g fall m' → Q m') : Q m := by
  unfold forkValOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ht, _, len, hi⟩ := cforkVal_at hf
      refine crun_in hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun (by rw [← ht]; exact hw)
      obtain ⟨m'', hstep, hcase⟩ := cforkVal_sound hc hs' hf
      have hsame := Kept.same (R := spanAt env P ++ R) (step_same hc hi rfl hs'.1 hstep)
      rcases hcase with ⟨hk, ht'⟩ | ⟨hk, hf'⟩
      · exact hQ _ _ hstep hsame (kT hk m'' ht')
      · exact hQ _ _ hstep hsame (kF hk m'' hf')
    · cases h
  · cases h

/-- A branch on a node, in a region at literal offsets. -/
theorem forkVal_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q)
    {n x : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkValOk μ c n a x taken fall w = true) (hw : writesIn R [] a taken = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : Chosen (den μ cd L env g x) true → ∀ m', StateOk μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g x) false → ∀ m', StateOk μ cd L env g fall m' → Q m') : Q m :=
  forkVal_at (P := []) hc hQ h hw hm kT kF

/-- A jump to one of several places, in a region with stretches past a
    parameter. -/
theorem ways_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {P : Span} {Q : Machine → Prop} (hQ : BackIn cd c.code (spanAt env P ++ R) Q)
    {n sel : Nat} {a at_ : CState} {states : List CState} {w : List Nat}
    (h : waysOk μ c n a at_ sel states w = true) (hw : writesIn R P a at_ = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (k : Ways (fun v st => min (den μ cd L env g sel) (states.length - 1) = v →
      ∀ m', StateOk μ cd L env g st m' → Q m') 0 states) : Q m := by
  unfold waysOk at h
  split at h
  · rename_i s hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hways⟩ := h
    refine crun_in hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun hw
    obtain ⟨m'', st, hstep, hmem, hnth, hst⟩ := cways_sound hc hs' hways
    have hk := Ways.at states 0 _ st k hnth
    rw [Nat.zero_add] at hk
    exact hQ _ _ hstep (Kept.same (fun j => by rw [hmem])) (hk rfl m'' hst)
  · cases h

/-- A jump to one of several places, in a region at literal offsets. -/
theorem ways_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q)
    {n sel : Nat} {a at_ : CState} {states : List CState} {w : List Nat}
    (h : waysOk μ c n a at_ sel states w = true) (hw : writesIn R [] a at_ = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (k : Ways (fun v st => min (den μ cd L env g sel) (states.length - 1) = v →
      ∀ m', StateOk μ cd L env g st m' → Q m') 0 states) : Q m :=
  ways_at (P := []) hc hQ h hw hm k

/-- LOOP, in a region: what a turn is proved of is given as a rule, as in
    `loop_to`. The region is at literal offsets: a turn writes nowhere
    past a parameter. -/
theorem loop_in [Modulus μ] {cd : Call} {Lb : Loops} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q)
    {next : List Nat} {size nF : Nat} {head taken exit back : CState} {wF : List Nat}
    (hfork : forkOk μ c nF head size taken exit wF = true) (hw : writesIn R [] head taken = true)
    (hbody : ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ (r + 1)) body taken m →
      (∀ m', StateOk μ cd Lb (wloopEnv size σ (r + 1)) body back m' → Q m') → Q m)
    (hstep : stepOk c next size head back = true) :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ r) body head m →
      (∀ m', StateOk μ cd Lb (wloopEnv size (wturns μ cd Lb body next size r σ) 0) body exit m' → Q m') →
      Q m
  | 0, σ, m, hm, k => by
      refine fork_in hc hQ hfork hw hm (fun hne => ?_) (fun _ m' hm' => k m' hm')
      simp [wloopEnv_apply] at hne
  | r + 1, σ, m, hm, k => by
      refine fork_in hc hQ hfork hw hm (fun _ m' hm' => ?_) (fun hz => ?_)
      · refine hbody r σ m' hm' (fun m'' hm'' => ?_)
        exact loop_in hc hQ hfork hw hbody hstep r _ m'' (step_transfer hc hstep hm'') k
      · simp [wloopEnv_apply] at hz

/-- A loop may stop before the counter reaches zero. As with loop_in,
    only writes on paths returning to the caller must be kept in R. -/
theorem loop_leaves_in [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q) {X : List Nat → Prop}
    {next : List Nat} {reqs : List (Nat × List Nat)} {stop : Option Nat} {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat}
    (hsize : next.length = size)
    (hfork : forkOk μ c nF head size taken exit wF = true) (hw : writesIn R [] head taken = true)
    (hbody : ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ (r + 1)) body taken m →
      (∀ m', Held μ cd Lb (wloopEnv size σ (r + 1)) body reqs →
        Stops μ cd Lb (wloopEnv size σ (r + 1)) body stop false →
        StateOk μ cd Lb (wloopEnv size σ (r + 1)) body back m' → Q m') →
      (∀ m', Held μ cd Lb (wloopEnv size σ (r + 1)) body reqs →
        Stops μ cd Lb (wloopEnv size σ (r + 1)) body stop true →
        StateOk μ cd Lb (wloopEnv size (wturn μ cd Lb body next size (r + 1) σ) r) body exit m' → Q m') →
      (∀ data, FailsAt μ cd Lb (wloopEnv size σ (r + 1)) body reqs data → X data) → Q m)
    (hstep : stepOk c next size head back = true) :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ r) body head m →
      (∀ σ' r' m', turns μ cd Lb (.ends body next reqs stop) r ⟨σ, []⟩ = .done ⟨σ', []⟩ →
        StateOk μ cd Lb (wloopEnv size σ' r') body exit m' → Q m') →
      (∀ data, turns μ cd Lb (.ends body next reqs stop) r ⟨σ, []⟩ = .failed data → X data) →
      Q m
  | 0, σ, m, hm, k, _ => by
      refine fork_in hc hQ hfork hw hm (fun hne => ?_) (fun _ m' hm' => k σ 0 m' rfl hm')
      simp [wloopEnv_apply] at hne
  | r + 1, σ, m, hm, k, kf => by
      subst hsize
      refine fork_in hc hQ hfork hw hm (fun _ m' hm' => ?_) (fun hz' => ?_)
      · refine hbody r σ m' hm' (fun m'' hh hs hm'' => ?_) (fun m'' hh hs hm'' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (turn_goes hh hs)
          exact loop_leaves_in hc hQ rfl hfork hw hbody hstep r _ m'' (step_transfer hc hstep hm'')
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (turn_stops hh hs)) hm''
        · exact kf data (turns_fail μ cd Lb _ r _ data (turn_fails hf))
      · simp [wloopEnv_apply] at hz'

theorem turnJump_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q)
    {n z : Nat} {a t f : CState} {w : List Nat}
    (h : turnJumpOk μ c n a z t f w = true) (ht : writesIn R [] a t = true) (hf : writesIn R [] a f = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : Chosen (den μ cd L env g z) true → ∀ m', StateOk μ cd L env g t m' → Q m')
    (kF : Chosen (den μ cd L env g z) false → ∀ m', StateOk μ cd L env g f m' → Q m') : Q m := by
  unfold turnJumpOk at h
  split at h <;> try contradiction
  rename_i s hr
  replace h := of_decide_eq_true h
  unfold turnJump at h
  split at h <;> try contradiction
  rename_i x hx
  split at h
  · rename_i u v he
    cases h
    exact forkVal_in hc hQ (n := n) (w := w) (x := x) (taken := f) (fall := t)
      (by simp [forkValOk,hr,he]) hf hm
      (fun e => kF (zeroOf_chosen hc hx e)) (fun e => kT (zeroOf_chosen hc hx e))
  cases hy : zeroOf c x with
  | none => simp [hy] at h
  | some y =>
    simp only [hy,Option.bind_some] at h
    exact forkVal_in hc hQ (n := n) (w := w) (x := y) (taken := t) (fall := f)
      (by simp [forkValOk,hr,h]) ht hm
      (fun e => kT (zeroOf_chosen hc hx (zeroOf_chosen hc hy e)))
      (fun e => kF (zeroOf_chosen hc hx (zeroOf_chosen hc hy e)))

end Adder.Kernel
