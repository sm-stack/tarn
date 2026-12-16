/-
Arrays in regions of memory: what the rules for regions (`carr`, in
`Check.lean`) promise, and that they keep it.

A region is words of memory from an address the code computes. Where it
starts and how many words it is are no nodes of the kernel: they are
`Env.base` and `Env.cap`, which no node reads, the same in every body's
view. Region j + 1 starts where region j ends. What is promised of a
region is said of the latest write to it that the checker remembers
(`regionAt`): its words are the entries of the array node its tag names,
as many as the region has (`RegsOk`).

A state with regions is `AState`: what `StateOk` says, and that. The
rules of `Sound.lean` keep it, since none of them adds a region's write
and memory changes only where the writes they add reach (`rawStep_grew`).

Not here: an access with no test of its index, an array that grows, a
region given back.
-/
import Adder.Proof.Frame

namespace Adder.Kernel

variable {μ : Nat}

/-! ### Where regions lie -/

/-- Region `j` is where the checker's `lo` says: region 0 starts at `lo`,
    past word 0; each region starts where the one before ends; and this
    one ends below 2^256. -/
structure Fit (env : Env) (j lo : Nat) : Prop where
  lo32 : 32 ≤ lo
  base0 : env.base 0 = lo
  adj : ∀ k, env.base (k + 1) = env.base k + 32 * env.cap k
  few : j < 2 ^ 64
  small : env.cap j < 2 ^ 32
  fits : env.base j + 32 * env.cap j < 2 ^ 64 * (j + 1)

theorem base_le {env : Env} (hadj : ∀ k, env.base (k + 1) = env.base k + 32 * env.cap k) :
    ∀ (d j : Nat), env.base j + 32 * env.cap j ≤ env.base (j + 1 + d)
  | 0, j => by rw [Nat.add_zero, hadj j]; exact Nat.le_refl _
  | d + 1, j => by
      have h := base_le hadj d j
      have e : j + 1 + (d + 1) = (j + 1 + d) + 1 := by omega
      rw [e, hadj]
      omega

/-- A region ends where a later one starts, or before. -/
theorem base_apart {env : Env} (hadj : ∀ k, env.base (k + 1) = env.base k + 32 * env.cap k) {j k : Nat}
    (h : j < k) : env.base j + 32 * env.cap j ≤ env.base k := by
  have h' := base_le hadj (k - j - 1) j
  have e : j + 1 + (k - j - 1) = k := by omega
  rwa [e] at h'

theorem Fit.lo_le {env : Env} {j lo : Nat} (h : Fit env j lo) : lo ≤ env.base j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Nat.le_of_eq h.base0.symm
  · have := base_apart h.adj hj
    have := h.base0
    omega

/-- A region ends below 2^256. -/
theorem Fit.fitsW {env : Env} {j lo : Nat} (h : Fit env j lo) : env.base j + 32 * env.cap j < W := by
  have h1 := h.fits
  have h2 := h.few
  have h3 : 2 ^ 64 * (j + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
  have e : (2 : Nat) ^ 64 * 2 ^ 64 < W := by decide
  omega

/-! ### What a region holds -/

/-- A region can belong to the current graph or to a suspended caller.
Only a local array is addressable by array instructions. -/
inductive Cell where
  | localArr (a : Nat)
  | saved (slot : Nat)

def cell : Tag → Option Cell
  | .arr a => some (.localArr a)
  | .kept i => some (.saved i)
  | _ => none

def Cell.read (values saved : Nat → List Nat) : Cell → List Nat
  | .localArr a => values a
  | .saved i => saved i

def Cell.slot : Cell → Nat
  | .localArr a => 2*a
  | .saved i => 2*i+1

def capture (values saved : Nat → List Nat) (n : Nat) :=
  if n % 2 = 0 then values (n/2) else saved (n/2)

theorem capture_slot (v s : Nat → List Nat) (x : Cell) :
    capture v s x.slot = x.read v s := by
  cases x with
  | localArr i => simp only [capture, Cell.slot, Cell.read, ite_eq_left (show 2*i % 2 = 0 by omega), show 2*i/2 = i by omega]
  | saved i => simp only [capture, Cell.slot, Cell.read, ite_eq_right (show (2*i+1) % 2 ≠ 0 by omega), show (2*i+1)/2 = i by omega]

inductive RegionFrame where
  | same | enter | leave

def RegionFrame.rel (f : RegionFrame) (a b : Cell) : Bool :=
  match f,a,b with
  | .same,.saved i,.saved j => decide (i = j)
  | .enter,.saved i,x => decide (i = x.slot)
  | .leave,x,.saved i => decide (i = x.slot)
  | _,_,_ => false

def RegionFrame.valid (f : RegionFrame) (v s v' s' : Nat → List Nat) : Prop :=
  match f with
  | .same => s' = s
  | .enter => s' = capture v s
  | .leave => s = capture v' s'

def relateCell (f : RegionFrame) (arrs : Nat → Nat → Bool) : Cell → Cell → Bool
  | .localArr a, .localArr b => arrs a b
  | x,y => f.rel x y

theorem relateCell_sound {f : RegionFrame} {arrs : Nat → Nat → Bool} {v s v' s' : Nat → List Nat}
    (hf : f.valid v s v' s') (h : ∀ a b, arrs a b = true → v' a = v b)
    (x y : Cell) (ok : relateCell f arrs x y = true) : x.read v' s' = y.read v s := by
  have cap (a b : Nat → List Nat) (i : Nat) := capture_slot a b (.localArr i)
  have saved (a b : Nat → List Nat) (i : Nat) := capture_slot a b (.saved i)
  cases f <;> cases x <;> cases y <;>
    simp only [RegionFrame.valid,relateCell,RegionFrame.rel,decide_eq_true_eq,Cell.read] at * <;>
    first | contradiction | exact h _ _ ok | (rw [hf,ok] <;> first | rfl | exact cap _ _ _ | exact saved _ _ _ | exact (cap _ _ _).symm | exact (saved _ _ _).symm)

/-- The words of region `j` are the entries of the array its tag names. -/
def RegionHolds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (j : Nat) (t : Tag)
    (mem : Nat → Nat) : Prop :=
  ∀ a, cell t = some a → (a.read (aden μ cd L env g) env.saved).length = env.cap j ∧
    ∀ i, i < env.cap j → loadWord mem (env.base j + 32 * i) = nth (a.read (aden μ cd L env g) env.saved) i

/-- What the writes remembered promise of regions: each region's latest
    write, where `regionAt` finds it, says what its words are; a region
    remembered lies where `Fit` says; and memory is zero from any offset
    no write remembered reaches. -/
structure RegsOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (ws : List Seg)
    (mem : Nat → Nat) : Prop where
  content : ∀ j lo t, regionAt j ws 0 = some (lo, t) → RegionHolds μ cd L env g j t mem
  fit : ∀ w j lo, w ∈ ws → w.place = .region j lo → Fit env j lo
  fresh : ∀ F, (∀ w, w ∈ ws → ∀ k, w.covers env k → k < F) → ∀ k, F ≤ k → mem k = 0

theorem RegsOk.holds {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg}
    {mem : Nat → Nat} (hr : RegsOk μ cd L env g ws mem) (j lo : Nat) (t : Tag)
    (h : regionAt j ws 0 = some (lo,t)) (a : Nat) (ht : t = .arr a) :
    (aden μ cd L env g a).length = env.cap j ∧
    ∀ i, i < env.cap j → loadWord mem (env.base j + 32*i) = nth (aden μ cd L env g a) i :=
  hr.content j lo t h (.localArr a) (by rw [ht]; rfl)

/-- A state with regions. -/
def AState (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (s : CState) (m : Machine) : Prop :=
  StateOk μ cd L env g s m ∧ RegsOk μ cd L env g s.mem m.mem

theorem regionAt_mono (j : Nat) : ∀ (ws : List Seg) (hi hi' : Nat) (r : Nat × Tag), hi' ≤ hi →
    regionAt j ws hi = some r → regionAt j ws hi' = some r
  | [], _, _, _, _, h => by simp [regionAt] at h
  | w :: ws, hi, hi', r, hle, h => by
      cases hp : w.place with
      | region k lo =>
        simp only [regionAt, hp] at h ⊢
        cases hb : Nat.beq k j
        · simp only [hb, cond] at h ⊢
          exact regionAt_mono j ws hi hi' r hle h
        · simp only [hb, cond] at h ⊢
          split at h
          · rename_i hlo
            rw [ite_eq_left (Nat.le_trans hle hlo)]
            exact h
          · cases h
      | lit off =>
        simp only [regionAt, hp] at h ⊢
        exact regionAt_mono j ws _ _ r (by omega) h
      | gone off =>
        simp only [regionAt, hp] at h ⊢
        exact regionAt_mono j ws _ _ r (by omega) h
      | past n off lo => simp [regionAt, hp] at h
      | «when» b v off => simp [regionAt, hp] at h

theorem regionAt_hi (j : Nat) : ∀ (ws : List Seg) (hi lo : Nat) (t : Tag),
    regionAt j ws hi = some (lo, t) → hi ≤ lo
  | [], _, _, _, h => by simp [regionAt] at h
  | w :: ws, hi, lo, t, h => by
      cases hp : w.place with
      | region k lo' =>
        simp only [regionAt, hp] at h
        cases hb : Nat.beq k j
        · simp only [hb, cond] at h
          exact regionAt_hi j ws hi lo t h
        · simp only [hb, cond] at h
          split at h
          · rename_i hlo
            cases h
            exact hlo
          · cases h
      | lit off =>
        simp only [regionAt, hp] at h
        have := regionAt_hi j ws _ lo t h
        omega
      | gone off =>
        simp only [regionAt, hp] at h
        have := regionAt_hi j ws _ lo t h
        omega
      | past n off lo => simp [regionAt, hp] at h
      | «when» b v off => simp [regionAt, hp] at h

/-- What `regionAt` finds is a write to that region remembered. -/
theorem regionAt_mem (j : Nat) : ∀ (ws : List Seg) (hi lo : Nat) (t : Tag),
    regionAt j ws hi = some (lo, t) → ∃ w, w ∈ ws ∧ w.place = .region j lo ∧ w.tag = t
  | [], _, _, _, h => by simp [regionAt] at h
  | w :: ws, hi, lo, t, h => by
      cases hp : w.place with
      | region k lo' =>
        simp only [regionAt, hp] at h
        cases hb : Nat.beq k j
        · simp only [hb, cond] at h
          obtain ⟨w', hw, h'⟩ := regionAt_mem j ws hi lo t h
          exact ⟨w', List.mem_cons_of_mem _ hw, h'⟩
        · simp only [hb, cond] at h
          split at h
          · cases h
            have hk : k = j := Nat.eq_of_beq_eq_true hb
            subst hk
            exact ⟨w, List.mem_cons_self, hp, rfl⟩
          · cases h
      | lit off =>
        simp only [regionAt, hp] at h
        obtain ⟨w', hw, h'⟩ := regionAt_mem j ws _ lo t h
        exact ⟨w', List.mem_cons_of_mem _ hw, h'⟩
      | gone off =>
        simp only [regionAt, hp] at h
        obtain ⟨w', hw, h'⟩ := regionAt_mem j ws _ lo t h
        exact ⟨w', List.mem_cons_of_mem _ hw, h'⟩
      | past n off lo => simp [regionAt, hp] at h
      | «when» b v off => simp [regionAt, hp] at h

/-- Found past writes that are no region's: found without them, and each
    of them is at a literal offset below the regions. -/
theorem regionAt_plain (j : Nat) : ∀ (add ws : List Seg) (hi lo : Nat) (t : Tag), (∀ w, w ∈ add → w.plain) →
    regionAt j (add ++ ws) hi = some (lo, t) →
    regionAt j ws 0 = some (lo, t) ∧
      ∀ w, w ∈ add → ∃ off, (w.place = .lit off ∨ w.place = .gone off) ∧ off + w.len ≤ lo
  | [], ws, hi, lo, t, _, h => ⟨regionAt_mono j ws hi 0 _ (Nat.zero_le _) h, fun _ hw => (by cases hw)⟩
  | x :: add, ws, hi, lo, t, hpl, h => by
      cases hp : x.place with
      | region k lo' => exact absurd hp (hpl x List.mem_cons_self k lo')
      | lit off =>
        simp only [List.cons_append, regionAt, hp] at h
        obtain ⟨h1, h2⟩ := regionAt_plain j add ws _ lo t (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) h
        have hhi := regionAt_hi j _ _ _ _ h
        refine ⟨h1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨off, Or.inl hp, by omega⟩
        · exact h2 w hw'
      | gone off =>
        simp only [List.cons_append, regionAt, hp] at h
        obtain ⟨h1, h2⟩ := regionAt_plain j add ws _ lo t (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) h
        have hhi := regionAt_hi j _ _ _ _ h
        refine ⟨h1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨off, Or.inr hp, by omega⟩
        · exact h2 w hw'
      | past n off lo => simp [regionAt, hp] at h
      | «when» b v off => simp [regionAt, hp] at h

/-- What is promised of regions is kept where the writes remembered grow
    by none of a region and memory changes only where those reach. -/
theorem regsOk_grew {cd : Call} {L : Loops} {env : Env} {g : List Node} {old new : List Seg}
    {mem mem' : Nat → Nat} (hg : Grew env old new mem mem') (h : RegsOk μ cd L env g old mem) :
    RegsOk μ cd L env g new mem' := by
  obtain ⟨add, rfl, hpl, hk⟩ := hg
  refine ⟨fun j lo t hr a ha => ?_, fun w j lo hw hp => ?_, fun F hF k hle => ?_⟩
  · obtain ⟨hr', hlits⟩ := regionAt_plain j add old 0 lo t hpl hr
    obtain ⟨hlen, hent⟩ := h.content j lo t hr' a ha
    obtain ⟨w, hw, hwp, _⟩ := regionAt_mem j old 0 lo t hr'
    have hlo := (h.fit w j lo hw hwp).lo_le
    refine ⟨hlen, fun i hi => ?_⟩
    rw [← hent i hi]
    apply loadWord_congr
    intro b _
    apply hk
    intro x hx hcov
    obtain ⟨off, hxp, hxl⟩ := hlits x hx
    rcases hxp with hxp | hxp
    · simp only [Seg.covers, hxp] at hcov
      omega
    · simp only [Seg.covers, hxp] at hcov
      omega
  · rcases List.mem_append.mp hw with h1 | h1
    · exact absurd hp (hpl w h1 j lo)
    · exact h.fit w j lo h1 hp
  · rw [hk k (fun x hx hcov => by
      have := hF x (List.mem_append.mpr (Or.inl hx)) k hcov
      omega)]
    exact h.fresh F (fun w hw => hF w (List.mem_append.mpr (Or.inr hw))) k hle

/-- A removed literal cannot raise the high-water mark, since its
    covering write was visited first. -/
theorem regionAt_filter (j a b : Nat) (ws : List Seg) : ∀ hi, b ≤ hi →
    regionAt j (ws.filter fun v => !shadowed a b v) hi = regionAt j ws hi := by
  induction ws with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    intro hi h
    cases hs : shadowed a b w
    · simp only [List.filter_cons, hs, Bool.not_false, ↓reduceIte]
      cases hp : w.place <;> simp only [regionAt, hp, ih hi h, ih _ (Nat.le_trans h (Nat.le_max_left hi _))]
    · obtain ⟨d,hp,_,hd⟩ := shadowed_lit hs
      simp only [List.filter_cons, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, regionAt, hp,
        Nat.max_eq_left (Nat.le_trans hd h), ih hi h]

theorem regionAt_compact (j : Nat) : ∀ n ws hi, regionAt j (compact n ws) hi = regionAt j ws hi
  | 0, _, _ | _ + 1, [], _ => rfl
  | n + 1, w :: ws, hi => by
    cases hp : w.place
    case lit a =>
      simp only [compact, hp, regionAt]
      rw [regionAt_filter _ _ _ _ _ (Nat.le_max_right _ _), regionAt_compact j n]
    all_goals simp only [compact, hp, regionAt, regionAt_compact j n ws]

theorem compact_subset : ∀ n ws, compact n ws ⊆ ws
  | 0, _ | _ + 1, [] => List.Subset.refl _
  | n + 1, w :: ws => by
    simp only [compact]
    split
    · exact List.cons_subset_cons _ (fun _ hv => compact_subset n ws (List.mem_filter.mp hv).1)
    · exact List.cons_subset_cons _ (compact_subset n ws)

theorem RegsOk.compacted {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg}
    {mem : Nat → Nat} (h : RegsOk μ cd L env g ws mem) (n : Nat) : RegsOk μ cd L env g (compact n ws) mem := by
  refine ⟨fun j lo t hr => h.content j lo t (by rwa [regionAt_compact] at hr),
    fun w j lo hw => h.fit w j lo (compact_subset n ws hw), fun F hf => h.fresh F (compact_all ?_ n ws hf)⟩
  intro w v a b hw hv h1 h2 bound k cov
  apply bound k
  simp only [Seg.covers, hw, hv] at cov ⊢
  exact ⟨by omega, by omega⟩

/-- A step by the rules of `Sound.lean` keeps a state with regions. -/
theorem astate_old [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s s' : CState} {w w' : List Nat} {m : Machine} (hs : AState μ cd L env g s m)
    (h : cstep μ c s w = .next s' w') : ∃ m', step cd c.code m = .next m' ∧ AState μ cd L env g s' m' := by
  obtain ⟨m', hm', hs'⟩ := cstep_next hc hs.1 h
  obtain ⟨r,n,hr,rfl⟩ := cstep_raw h
  exact ⟨m', hm', hs', (regsOk_grew (rawStep_grew hc hs.1 hr hm') hs.2).compacted n⟩

/-! ### Lengths, starts and tests -/

theorem aroot_len {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) :
    ∀ (fuel a : Nat), (aden μ cd L env g (aroot c fuel a)).length = (aden μ cd L env g a).length
  | 0, _ => rfl
  | fuel + 1, a => by
      simp only [aroot]
      split
      · rename_i b i v hn
        split
        · rename_i hlt
          rw [aroot_len hc fuel b, aden_aset μ cd L env g (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2, setAt_length]
        · rfl
      · rename_i t x y hn
        split
        · rename_i hlt
          rw [aden_aite μ cd L env g (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2.1]
          split
          · rename_i zero
            rcases hlt.2.2.2 with h | h
            · rw [isNum_sound hc h] at zero; contradiction
            · rw [h, aroot_len hc fuel y]
          · rw [aroot_len hc fuel x]
        · rfl
      · rename_i b off hn
        split
        · rename_i hlt
          rw [aroot_len hc fuel b, aden_acopy μ cd L env g (ctx_node hc hn) hlt.1 hlt.2, List.length_map,
            List.length_range]
        · rfl
      · rfl

theorem sameLen_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {a b : Nat}
    (h : sameLen c a b = true) : (aden μ cd L env g a).length = (aden μ cd L env g b).length := by
  unfold sameLen at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [← aroot_len hc (a+1) a, ← aroot_len hc (b+1) b, Nat.eq_of_beq_eq_true h]
  simp only [commonSize] at h
  split at h
  · rename_i n z m w ha hb
    obtain ⟨rfl,h1,h2,h3,h4⟩ := of_decide_eq_true h
    rw [← aroot_len hc (a+1) a, ← aroot_len hc (b+1) b,
      aden_anew μ cd L env g (ctx_node hc ha) h1 h2,
      aden_anew μ cd L env g (ctx_node hc hb) h3 h4, List.length_replicate, List.length_replicate]
  · cases h

theorem lenIs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {t : Tag} {v a : Nat} (ht : TagOk μ cd L env g t v) (h : lenIs μ c t a = true) :
    v = (aden μ cd L env g a).length ∧ v < W := by
  unfold lenIs at h
  split at h
  · rename_i b
    rcases (Bool.or_eq_true _ _).mp h with h1 | h1
    · rw [sameLen_sound hc h1]
      exact ht
    · split at h1
      · rename_i n z hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨hlt, h2⟩ := h1
        split at h2
        · rename_i b' hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          have h3 := aroot_len (μ := μ) (cd := cd) (L := L) (env := env) hc (a + 1) a
          rw [aden_anew μ cd L env g (ctx_node hc hn) hlt.1 hlt.2, List.length_replicate,
            den_alen μ cd L env g (ctx_node hc hb) h2.1, sameLen_sound hc h2.2] at h3
          have hv : v = (aden μ cd L env g b).length := ht.1
          have hw : v < W := ht.2
          rw [← hv, Nat.mod_eq_of_lt hw] at h3
          exact ⟨h3, hw⟩
        · cases h2
      · cases h1
  · split at h
    · rename_i n z hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlt, hex⟩ := h
      have hv := exactIs_sound hc ht hex
      have h1 := aroot_len (μ := μ) (cd := cd) (L := L) (env := env) hc (a + 1) a
      rw [aden_anew μ cd L env g (ctx_node hc hn) hlt.1 hlt.2, List.length_replicate] at h1
      rw [← h1]
      exact hv
    · cases h

theorem lenNode_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {n a : Nat}
    (hW : (aden μ cd L env g a).length < W) (h : lenNode c n a = true) :
    den μ cd L env g n = (aden μ cd L env g a).length := by
  unfold lenNode at h
  rcases (Bool.or_eq_true _ _).mp h with h1 | h1
  · split at h1
    · rename_i b hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [den_alen μ cd L env g (ctx_node hc hn) h1.1, ← sameLen_sound hc h1.2, Nat.mod_eq_of_lt hW]
    · cases h1
  · split at h1
    · rename_i n' z hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hlt, hb⟩ := h1
      have hb' : n' = n := Nat.eq_of_beq_eq_true hb
      subst hb'
      have h2 := aroot_len (μ := μ) (cd := cd) (L := L) (env := env) hc (a + 1) a
      rw [aden_anew μ cd L env g (ctx_node hc hn) hlt.1 hlt.2, List.length_replicate] at h2
      exact h2
    · cases h1

theorem baseOf_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg} {mem : Nat → Nat}
    (hr : RegsOk μ cd L env g ws mem) {t : Tag} {v j : Nat} (ht : TagOk μ cd L env g t v)
    (h : baseOf ws t = some j) : v = env.base j := by
  unfold baseOf at h
  split at h
  · cases h
    exact ht.1
  · split at h
    · rename_i lo t' hra
      split at h
      · rename_i hlo
        cases h
        obtain ⟨w, hw, hwp, _⟩ := regionAt_mem 0 ws 0 lo t' hra
        rw [(hr.fit w 0 lo hw hwp).base0, hlo]
        exact ht
      · cases h
    · cases h
  · cases h

/-- A region that holds an array as long as array `a` has as many words
    as that has entries. -/
theorem holdsLen_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {ws : List Seg} {mem : Nat → Nat} (hr : RegsOk μ cd L env g ws mem) {j a : Nat}
    (h : holdsLen c ws j a = true) : (aden μ cd L env g a).length = env.cap j ∧ ∃ lo, Fit env j lo := by
  unfold holdsLen at h
  split at h
  · rename_i lo a' hra
    obtain ⟨w, hw, hwp, _⟩ := regionAt_mem j ws 0 lo _ hra
    exact ⟨(sameLen_sound hc h).trans (hr.holds j lo _ hra a' rfl).1, lo, hr.fit w j lo hw hwp⟩
  · cases h

theorem passes_lt {cd : Call} {L : Loops} {env : Env} {g : List Node} {x a : Nat} {t : Option Nat}
    (h : passes μ cd L env g x a t = true) : den μ cd L env g x < (aden μ cd L env g a).length := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem passes_len {cd : Call} {L : Loops} {env : Env} {g : List Node} {x a b : Nat} {t : Option Nat}
    (h : (aden μ cd L env g a).length = (aden μ cd L env g b).length) :
    passes μ cd L env g x a t = passes μ cd L env g x b t := by
  simp only [passes, h]

/-- The array a store leaves: the entry set where the test passes. -/
theorem setIs_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {r a x y : Nat} {t : Option Nat} (h : setIs c r t a x y = true) :
    aden μ cd L env g r =
      if passes μ cd L env g x a t = true then
        setAt (aden μ cd L env g a) (den μ cd L env g x) (den μ cd L env g y)
      else aden μ cd L env g a := by
  unfold setIs at h
  split at h
  · rename_i a' x' y' hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have e1 : a' = a := Nat.eq_of_beq_eq_true h1
    have e2 : x' = x := Nat.eq_of_beq_eq_true h2
    have e3 : y' = y := Nat.eq_of_beq_eq_true h3
    subst e1 e2 e3
    rw [aden_aset μ cd L env g (ctx_node hc hn) h4.1 h4.2.1 h4.2.2]
    by_cases hlt : den μ cd L env g x' < (aden μ cd L env g a').length
    · rw [ite_eq_left (by simp [passes, hlt])]
    · rw [ite_eq_right (by simp [passes, hlt]), setAt_past _ _ _ (by omega)]
  · rename_i tt t' s e hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs, h5⟩, h6⟩, h7⟩ := h
    have e5 : t' = tt := Nat.eq_of_beq_eq_true h5
    have e6 : e = a := Nat.eq_of_beq_eq_true h6
    subst e5 e6
    split at hs
    · rename_i a' x' y' hns
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
      have e1 : a' = e := Nat.eq_of_beq_eq_true h1
      have e2 : x' = x := Nat.eq_of_beq_eq_true h2
      have e3 : y' = y := Nat.eq_of_beq_eq_true h3
      subst e1 e2 e3
      rw [aden_aite μ cd L env g (ctx_node hc hn) h7.1 h7.2.1 h7.2.2,
        aden_aset μ cd L env g (ctx_node hc hns) h4.1 h4.2.1 h4.2.2]
      by_cases hz : den μ cd L env g t' = 0
      · rw [ite_eq_left hz, ite_eq_right (by simp [passes, hz])]
      · rw [ite_eq_right hz]
        by_cases hlt : den μ cd L env g x' < (aden μ cd L env g a').length
        · rw [ite_eq_left (by simp [passes, hz, hlt])]
        · rw [ite_eq_right (by simp [passes, hlt]), setAt_past _ _ _ (by omega)]
    · cases hs
  · cases h

theorem land01 : ∀ a b : Bool, Nat.land (if a then 1 else 0) (if b then 1 else 0) = if (a && b) then 1 else 0 := by
  decide

theorem zero_bytes : ∀ k, k < 32 → (bytesOf 32 0).getD k 0 = 0 := by decide

/-- The words of a stretch of memory, where each is known. -/
theorem readWords_eq (mem : Nat → Nat) : ∀ (l : List Nat) (o : Nat),
    (∀ i, i < l.length → loadWord mem (o + 32 * i) = nth l i) → readWords mem o l.length = l
  | [], _, _ => rfl
  | a :: l, o, h => by
      have h0 := h 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, nth] at h0
      simp only [List.length_cons, readWords]
      rw [h0, readWords_eq mem l (o + 32) (fun i hi => by
        have := h (i + 1) (by simpa using hi)
        rw [show o + 32 + 32 * i = o + 32 * (i + 1) by omega]
        exact this)]

/-- A write of a region remembered: what was found below the regions
    still is, where memory there is the same byte for byte. -/
theorem memOk_region {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg} {mem mem' : Nat → Nat}
    {j lo : Nat} {t : Tag} (h : MemOk μ cd L env g ws mem) (hk : ∀ k, k < lo → mem' k % 256 = mem k % 256) :
    MemOk μ cd L env g (⟨.region j lo, 0, t, 0⟩ :: ws) mem' := by
  intro asm hasm
  obtain ⟨h1, h2⟩ := h asm hasm
  refine ⟨fun o t' hw => ?_, fun k t' i hb => ?_⟩
  · simp only [wordTag, Place.reach] at hw
    split at hw
    · rename_i hlo
      have e : loadWord mem' o = loadWord mem o := by
        unfold loadWord
        rw [bytesAt_congr 32 o o (fun i hi => hk (o + i) (by omega))]
      rw [e]
      exact h1 o t' hw
    · cases hw
  · simp only [byteTag, Place.reach] at hb
    split at hb
    · rename_i hlo
      obtain ⟨v, hv, hmv⟩ := h2 k t' i hb
      exact ⟨v, hv, by rw [hk k hlo]; exact hmv⟩
    · cases hb

/-! ### The rules for regions -/

theorem shl5 (v : Nat) : (if 5 < 256 then (v * 2 ^ 5) % W else 0) = 32 * v % W := by
  rw [ite_eq_left (by decide), Nat.mul_comm]

theorem ctest_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {nxt : Nat} {s s' : CState} {w w' : List Nat} {x a tt : Nat} {t : List Tag} {vt vi : Nat} {sl : List Nat}
    {mem : Nat → Nat} (hb : TagOk μ cd L env g (.is tt) vt) (hi : TagOk μ cd L env g (.inside x a none) vi)
    (ht : Rel (TagOk μ cd L env g) t sl) (hm : MemOk μ cd L env g s.mem mem)
    (hr : RegsOk μ cd L env g s.mem mem) (h : ctest c nxt s w x a tt t = some (s', w')) :
    AState μ cd L env g s' ⟨nxt, Nat.land vt vi :: sl, mem⟩ := by
  unfold ctest at h
  split at h
  · rename_i hbit
    cases h
    refine ⟨⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
    have hv : vt = den μ cd L env g tt := hb.1
    have hi' : vi = if passes μ cd L env g x a none = true then 1 else 0 := hi
    have hbit' : den μ cd L env g tt = if (den μ cd L env g tt != 0) = true then 1 else 0 := by
      rcases isBit_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hbit with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    show Nat.land vt vi = if passes μ cd L env g x a (some tt) = true then 1 else 0
    rw [hv, hi', hbit']
    simp only [passes, Bool.true_and]
    exact land01 _ _
  · cases h

theorem cplus_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {nxt : Nat} {s s' : CState} {w w' : List Nat} {tb o : Tag} {t : List Tag} {vb vo : Nat} {sl : List Nat}
    {mem : Nat → Nat} (hb : TagOk μ cd L env g tb vb) (ho : TagOk μ cd L env g o vo)
    (ht : Rel (TagOk μ cd L env g) t sl) (hm : MemOk μ cd L env g s.mem mem)
    (hr : RegsOk μ cd L env g s.mem mem) (h : cplus c nxt s w tb o t = some (s', w')) :
    AState μ cd L env g s' ⟨nxt, (vb + vo) % W :: sl, mem⟩ := by
  unfold cplus at h
  split at h
  · rename_i j x hbase
    cases h
    refine ⟨⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
    have hvo : vo = 32 * den μ cd L env g x % W := ho
    show (vb + vo) % W = (env.base j + 32 * den μ cd L env g x) % W
    rw [baseOf_sound hr hb hbase, hvo, Nat.add_mod_mod]
  · rename_i j a hbase
    split at h
    · rename_i hh
      cases h
      obtain ⟨hlen, lo, hfit⟩ := holdsLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hr hh
      refine ⟨⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
      have hvo : vo = 32 * (aden μ cd L env g a).length % W := ho
      have hfits := hfit.fitsW
      have e : (vb + vo) % W = env.base (j + 1) := by
        rw [baseOf_sound hr hb hbase, hvo, hlen, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfits),
          Nat.mod_eq_of_lt hfits, hfit.adj j]
      show (vb + vo) % W = env.base (j + 1) ∧ (vb + vo) % W < W
      exact ⟨e, Nat.mod_lt _ (by decide)⟩
    · cases h
  · cases h

theorem cguard_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {nxt : Nat} {s s' : CState} {w w' : List Nat} {x a j x' : Nat} {tt : Option Nat} {t : List Tag}
    {vi ve : Nat} {sl : List Nat} {mem : Nat → Nat} (hi : TagOk μ cd L env g (.inside x a tt) vi)
    (he : TagOk μ cd L env g (.entry j x') ve) (ht : Rel (TagOk μ cd L env g) t sl)
    (hm : MemOk μ cd L env g s.mem mem) (hr : RegsOk μ cd L env g s.mem mem)
    (h : cguard c nxt s w x a tt j x' t = some (s', w')) :
    AState μ cd L env g s' ⟨nxt, (vi * ve) % W :: sl, mem⟩ := by
  unfold cguard at h
  split at h
  · rename_i hh
    cases h
    obtain ⟨hx, hl⟩ := hh
    subst hx
    obtain ⟨hlen, lo, hfit⟩ := holdsLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hr hl
    refine ⟨⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
    have hi' : vi = if passes μ cd L env g x' a tt = true then 1 else 0 := hi
    have he' : ve = (env.base j + 32 * den μ cd L env g x') % W := he
    have hfits := hfit.fitsW
    show (vi * ve) % W = (if passes μ cd L env g x' a tt = true then env.base j + 32 * den μ cd L env g x' else 0) ∧
      (vi * ve) % W < W
    refine ⟨?_, Nat.mod_lt _ (by decide)⟩
    by_cases hp : passes μ cd L env g x' a tt = true
    · have hlt := passes_lt hp
      rw [hi', he', ite_eq_left hp, ite_eq_left hp, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [hi', ite_eq_right hp, ite_eq_right hp, Nat.zero_mul]
      rfl
  · cases h

theorem cmask_ok [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {nxt : Nat} {s s' : CState} {w w' : List Nat} {x a : Nat} {tt : Option Nat} {ty : Tag} {t : List Tag}
    {vi vy : Nat} {sl : List Nat} {mem : Nat → Nat} (hi : TagOk μ cd L env g (.inside x a tt) vi)
    (hy : TagOk μ cd L env g ty vy) (ht : Rel (TagOk μ cd L env g) t sl)
    (hm : MemOk μ cd L env g s.mem mem) (hr : RegsOk μ cd L env g s.mem mem)
    (h : cmask μ c nxt s w x a tt ty t = some (s', w')) :
    AState μ cd L env g s' ⟨nxt, (vi * vy) % W :: sl, mem⟩ := by
  unfold cmask at h
  split at h
  · rename_i y w1
    split at h
    · rename_i hex
      cases h
      obtain ⟨hvy, hyW⟩ := exactIs_sound hc hy hex
      refine ⟨⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
      have hi' : vi = if passes μ cd L env g x a tt = true then 1 else 0 := hi
      show (vi * vy) % W = (if passes μ cd L env g x a tt = true then den μ cd L env g y else 0) ∧ (vi * vy) % W < W
      refine ⟨?_, Nat.mod_lt _ (by decide)⟩
      by_cases hp : passes μ cd L env g x a tt = true
      · rw [hi', ite_eq_left hp, ite_eq_left hp, Nat.one_mul, Nat.mod_eq_of_lt hyW, hvy]
      · rw [hi', ite_eq_right hp, ite_eq_right hp, Nat.zero_mul]
        rfl
    · cases h
  · cases h

/-- A region written: where the write leaves what lies below the regions
    and the other regions as they were, and the region the words of array
    `r`, the state that remembers it describes memory. -/
theorem region_stored {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg} {mem mem' : Nat → Nat}
    (hm : MemOk μ cd L env g ws mem) (hr : RegsOk μ cd L env g ws mem) {j lo r : Nat} (hfit : Fit env j lo)
    (hA : ∀ k, k < lo → mem' k % 256 = mem k % 256)
    (hB : ∀ k, 32 ≤ k → (k < env.base j ∨ env.base j + 32 * env.cap j ≤ k) → mem' k = mem k)
    (hC1 : (aden μ cd L env g r).length = env.cap j)
    (hC2 : ∀ i, i < env.cap j → loadWord mem' (env.base j + 32 * i) = nth (aden μ cd L env g r) i) :
    MemOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws) mem' ∧
      RegsOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws) mem' := by
  have hlo := hfit.lo_le
  have hlo32 := hfit.lo32
  refine ⟨memOk_region hm hA, ⟨fun k lo' t hrk => ?_, fun w k lo' hw hp => ?_, fun F hF k hle => ?_⟩⟩
  · simp only [regionAt] at hrk
    by_cases hjk : j = k
    · subst hjk
      simp only [Nat.beq_refl, cond, Nat.zero_le, ite_true] at hrk
      cases hrk
      intro b hb
      cases hb
      exact ⟨hC1, hC2⟩
    · have hb : Nat.beq j k = false := by
        cases hbb : Nat.beq j k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbb) hjk
      simp only [hb, cond] at hrk
      obtain ⟨wk, hwk, hwkp, _⟩ := regionAt_mem k ws 0 lo' t hrk
      have hfk := hr.fit wk k lo' hwk hwkp
      have hlok := hfk.lo_le
      have hk32 := hfk.lo32
      intro b hb
      obtain ⟨hl, he⟩ := hr.content k lo' t hrk b hb
      refine ⟨hl, fun i hi => ?_⟩
      rw [← he i hi]
      apply loadWord_congr
      intro q hq
      apply hB
      · omega
      · rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
        · have := base_apart hfit.adj hlt
          omega
        · have := base_apart hfit.adj hgt
          omega
  · rcases List.mem_cons.mp hw with rfl | hw'
    · cases hp
      exact hfit
    · exact hr.fit w k lo' hw' hp
  · have hcov : ∀ q, (q < 32 ∨ (env.base j ≤ q ∧ q < env.base j + 32 * env.cap j)) → q < F :=
      fun q hq => hF _ List.mem_cons_self q hq
    have h31 := hcov 31 (Or.inl (by omega))
    rw [hB k (by omega) (by
      rcases Nat.eq_zero_or_pos (env.cap j) with hz0 | hpos
      · omega
      · have := hcov (env.base j + 32 * env.cap j - 1) (Or.inr ⟨by omega, by omega⟩)
        omega)]
    exact hr.fresh F (fun w hw => hF w (List.mem_cons_of_mem _ hw)) k hle

/-- A store with its test: the region holds the array the witness names,
    and what the other writes remembered say still holds. -/
theorem store_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {ws : List Seg} {mem : Nat → Nat} (hm : MemOk μ cd L env g ws mem) (hr : RegsOk μ cd L env g ws mem)
    {j lo a a' x y r : Nat} {tt : Option Nat} (hra : regionAt j ws 0 = some (lo, .arr a'))
    (h0 : lookupWord ws 0 = some (.lit 0)) (hsl : sameLen c a a' = true) (hset : setIs c r tt a' x y = true)
    {vo vv : Nat} (ho : TagOk μ cd L env g (.guarded j x a tt) vo) (hv : TagOk μ cd L env g (.masked x a tt y) vv) :
    MemOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws) (storeWord mem vo vv) ∧
      RegsOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws) (storeWord mem vo vv) := by
  obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem j ws 0 lo _ hra
  have hfit := hr.fit w0 j lo hw0 hw0p
  have hlo := hfit.lo_le
  have hlo32 := hfit.lo32
  obtain ⟨hcap, hent⟩ := hr.holds j lo _ hra a' rfl
  have hlen : (aden μ cd L env g a).length = (aden μ cd L env g a').length := sameLen_sound hc hsl
  have hz : loadWord mem 0 = 0 := mem_lookup _ _ 0 _ hm h0
  have hset' := setIs_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hset
  rw [← passes_len hlen] at hset'
  obtain ⟨hov, _⟩ := ho
  obtain ⟨hvv, hvW⟩ := hv
  have hABC : (∀ k, k < lo → storeWord mem vo vv k % 256 = mem k % 256) ∧
      (∀ k, 32 ≤ k → (k < env.base j ∨ env.base j + 32 * env.cap j ≤ k) → storeWord mem vo vv k = mem k) ∧
      (aden μ cd L env g r).length = env.cap j ∧
      ∀ i, i < env.cap j → loadWord (storeWord mem vo vv) (env.base j + 32 * i) = nth (aden μ cd L env g r) i := by
    by_cases hp : passes μ cd L env g x a tt = true
    · rw [ite_eq_left hp] at hov hvv hset'
      have hx := passes_lt hp
      subst hov hvv
      refine ⟨fun k hk => by rw [storeWord_out _ _ _ (Or.inl (by omega))],
        fun k _ hk => storeWord_out _ _ _ (by omega), ?_, fun i hi => ?_⟩
      · rw [hset', setAt_length]
        exact hcap
      · rw [hset']
        by_cases hix : i = den μ cd L env g x
        · subst hix
          rw [loadWord_store_same, Nat.mod_eq_of_lt hvW, nth_setAt_same _ _ _ (by omega)]
        · rw [nth_setAt_other _ _ _ _ hix, ← hent i hi]
          exact loadWord_congr (fun b hb => storeWord_out _ _ _ (by omega))
    · rw [ite_eq_right hp] at hov hvv hset'
      subst hov hvv
      refine ⟨fun k hk => ?_, fun k hk _ => storeWord_out _ _ _ (by omega), ?_, fun i hi => ?_⟩
      · by_cases hk32 : k < 32
        · rw [storeWord_in _ _ _ (Nat.zero_le k) (by omega), zero_bytes _ (by omega)]
          have := getD_loadWord mem 0 hk32
          rw [hz, zero_bytes k hk32, Nat.zero_add] at this
          rw [← this]
        · rw [storeWord_out _ _ _ (Or.inr (by omega))]
      · rw [hset']
        exact hcap
      · rw [hset', ← hent i hi]
        exact loadWord_congr (fun b hb => storeWord_out _ _ _ (Or.inr (by omega)))
  obtain ⟨hA, hB, hC1, hC2⟩ := hABC
  exact region_stored hm hr hfit hA hB hC1 hC2

/-- A copy of the call's data over all of a region: the region holds the
    array the witness names, and what the other writes remembered say
    still holds. -/
theorem ccopy_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {ws : List Seg} {mem : Nat → Nat} (hm : MemOk μ cd L env g ws mem) (hr : RegsOk μ cd L env g ws mem)
    {j lo a on o n r : Nat} (hra : regionAt j ws 0 = some (lo, .arr a)) (hn : c.node r = some (.acopy a on))
    (ha : a < r) (hon : on < r) (ho : o < 2 ^ 32) (hnum : isNum c on o = true)
    (hlen : (aden μ cd L env g a).length < W → n = (aden μ cd L env g a).length) :
    MemOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws)
        (copyData cd.data o (env.base j) (32 * n % W) mem) ∧
      RegsOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws)
        (copyData cd.data o (env.base j) (32 * n % W) mem) := by
  obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem j ws 0 lo _ hra
  have hfit := hr.fit w0 j lo hw0 hw0p
  have hlo := hfit.lo_le
  have hfits := hfit.fits
  have hfew := hfit.few
  have h3 : 2 ^ 64 * (j + 1) ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
  have hW : (2 : Nat) ^ 64 * 2 ^ 64 + 2 ^ 32 < W := by decide
  obtain ⟨hcap, _⟩ := hr.holds j lo _ hra a rfl
  have hx : n = env.cap j := by
    rw [hlen (by omega), hcap]
  have h32 : 32 * env.cap j % W = 32 * env.cap j := Nat.mod_eq_of_lt (by omega)
  rw [hx, h32]
  have hC1 : (aden μ cd L env g r).length = env.cap j := by
    rw [aden_acopy μ cd L env g (ctx_node hc hn) ha hon, List.length_map, List.length_range, hcap]
  refine region_stored hm hr hfit (fun k hk => ?_) (fun k _ hk => ?_) hC1 (fun i hi => ?_)
  · show (if _ ∧ _ then _ else mem k) % 256 = mem k % 256
    rw [ite_eq_right (fun h => by omega)]
  · show (if _ ∧ _ then _ else mem k) = mem k
    rw [ite_eq_right (fun h => by omega)]
  · rw [aden_acopy μ cd L env g (ctx_node hc hn) ha hon, hcap, nth_map_range _ _ _ hi, isNum_sound hc hnum,
      Nat.mod_eq_of_lt (a := 32 * i) (by omega), Nat.mod_eq_of_lt (by omega)]
    show loadWord _ _ = loadWord cd.data (o + 32 * i)
    unfold loadWord
    rw [bytesAt_congr 32 (env.base j + 32 * i) (o + 32 * i) (fun q hq => by
      show (if env.base j ≤ env.base j + 32 * i + q ∧ env.base j + 32 * i + q < env.base j + 32 * env.cap j then
        cd.data (o + (env.base j + 32 * i + q - env.base j)) % 256 else mem (env.base j + 32 * i + q)) % 256 = _
      have e : o + (env.base j + 32 * i + q - env.base j) = o + 32 * i + q := by omega
      rw [ite_eq_left ⟨by omega, by omega⟩, Nat.mod_mod, e])]

/-- One instruction on a region: the machine takes the same step, and the
    state with regions still describes it. -/
theorem carr_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (hr : RegsOk μ cd L env g s.mem m.mem) (h : carr μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ AState μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm hr
  cases i with
  | lt =>
    simp only [carr] at h
    split at h
    · split at h
      · rename_i hh
        cases h
        obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
        obtain ⟨hx, _⟩ := exactIs_sound hc ha hh.1
        have hl := (lenIs_sound hc hb hh.2).1
        refine ⟨_, rfl, ⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
        simp only [TagOk, passes, Bool.true_and]
        rw [hx, hl]
        simp
      · cases h
    · cases h
  | gt =>
    simp only [carr] at h
    split at h
    · split at h
      · rename_i hh
        cases h
        obtain ⟨va, vb, sl, rfl, hb, ha, ht⟩ := rel_cons2 hs
        obtain ⟨hx, _⟩ := exactIs_sound hc ha hh.1
        have hl := (lenIs_sound hc hb hh.2).1
        refine ⟨_, rfl, ⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
        simp only [TagOk, passes, Bool.true_and]
        rw [hx, hl]
        simp
      · cases h
    · cases h
  | and =>
    simp only [carr] at h
    split at h
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      exact ⟨_, rfl, ctest_ok hc ha hb ht hm hr h⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      have e : Nat.land va vb = Nat.land vb va := Nat.and_comm va vb
      have := ctest_ok hc hb ha ht hm hr h
      rw [← e] at this
      exact ⟨_, rfl, this⟩
    · cases h
  | shl =>
    simp only [carr] at h
    split at h
    · split at h
      · rename_i hsh
        subst hsh
        obtain ⟨sl0, rfl, hs'⟩ := rel_lit hs
        obtain ⟨va, sl, rfl, ha, ht⟩ := rel_cons hs'
        split at h
        · cases h
        · split at h
          · rename_i hsl
            cases h
            refine ⟨_, rfl, ⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
            simp only [TagOk]
            rw [shl5, ha.1, sameLen_sound hc hsl]
          · cases h
        · split at h
          · rename_i hl
            cases h
            refine ⟨_, rfl, ⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
            simp only [TagOk]
            rw [shl5, (lenIs_sound hc ha hl).1]
          · split at h
            · rename_i hex
              cases h
              refine ⟨_, rfl, ⟨rfl, ⟨?_, ht⟩, hm⟩, hr⟩
              simp only [TagOk]
              rw [shl5, (exactIs_sound hc ha hex).1]
            · cases h
      · cases h
    · cases h
  | add =>
    simp only [carr] at h
    split at h
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      have := cplus_ok hc hb ha ht hm hr h
      rw [Nat.add_comm vb va] at this
      exact ⟨_, rfl, this⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      have := cplus_ok hc hb ha ht hm hr h
      rw [Nat.add_comm vb va] at this
      exact ⟨_, rfl, this⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      exact ⟨_, rfl, cplus_ok hc ha hb ht hm hr h⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      exact ⟨_, rfl, cplus_ok hc ha hb ht hm hr h⟩
    · cases h
  | mul =>
    simp only [carr] at h
    split at h
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      exact ⟨_, rfl, cguard_ok hc ha hb ht hm hr h⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      have := cguard_ok hc hb ha ht hm hr h
      rw [Nat.mul_comm vb va] at this
      exact ⟨_, rfl, this⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      exact ⟨_, rfl, cmask_ok hc ha hb ht hm hr h⟩
    · obtain ⟨va, vb, sl, rfl, ha, hb, ht⟩ := rel_cons2 hs
      have := cmask_ok hc hb ha ht hm hr h
      rw [Nat.mul_comm vb va] at this
      exact ⟨_, rfl, this⟩
    · cases h
  | mload =>
    simp only [carr] at h
    split at h
    · rename_i j x a t r w1
      split at h
      · rename_i lo a1 a2 x2 hra hn h0
        split at h
        · rename_i hh
          cases h
          obtain ⟨vo, sl, rfl, ho, ht⟩ := rel_cons hs
          obtain ⟨ha2, hx2, hlt1, hlt2, hsl⟩ := hh
          subst ha2 hx2
          obtain ⟨hcap, hent⟩ := hr.holds _ _ _ hra _ rfl
          have hlen := sameLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hsl
          have hz : loadWord mem 0 = 0 := mem_lookup _ _ 0 _ hm h0
          refine ⟨_, rfl, ⟨rfl, ⟨⟨?_, loadWord_lt _ _⟩, ht⟩, hm⟩, hr⟩
          rw [den_aget μ cd L env g (ctx_node hc hn) hlt1 hlt2, ho.1]
          by_cases hp : passes μ cd L env g x2 a none = true
          · rw [ite_eq_left hp]
            exact hent _ (by have := passes_lt hp; omega)
          · rw [ite_eq_right hp, hz, nth_past _ _ (by simp [passes] at hp; omega)]
        · cases h
      · cases h
    · cases h
  | mstore =>
    simp only [carr] at h
    split at h
    · split at h
      · rename_i hra h0
        split at h
        · rename_i hh
          cases h
          obtain ⟨vo, vv, sl, rfl, ho, hv, ht⟩ := rel_cons2 hs
          obtain ⟨e1, e2, e3, hsl, hset⟩ := hh
          subst e1 e2 e3
          obtain ⟨hm', hr'⟩ := store_ok hc hm hr hra h0 hsl hset ho hv
          exact ⟨_, rfl, ⟨rfl, ht, hm'⟩, hr'⟩
        · cases h
      · cases h
    · cases h
  | keccak =>
    simp only [carr] at h
    split at h
    · split at h
      · rename_i hbase hn
        split at h
        · rename_i hra
          split at h
          · rename_i hh
            cases h
            obtain ⟨vo, vl, sl, rfl, ho, hl, ht⟩ := rel_cons2 hs
            obtain ⟨e1, e2, hlt1, hlt2, hlt3, hsl, hst, hcnt⟩ := hh
            subst e1 e2
            have hbv := baseOf_sound hr ho hbase
            obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem _ _ 0 _ _ hra
            have hfit := hr.fit w0 _ _ hw0 hw0p
            have hfits := hfit.fitsW
            obtain ⟨hcap, hent⟩ := hr.holds _ _ _ hra _ rfl
            have hlen := sameLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hsl
            have hl' : vl = 32 * (aden μ cd L env g _).length % W := hl
            have hrw := readWords_eq mem (aden μ cd L env g _) (env.base _)
              (fun i hi => hent i (by omega))
            have hfits' := hfits
            rw [← hcap] at hfits'
            have hW32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfits'
            refine ⟨_, rfl, ⟨rfl, ⟨⟨?_, Nat.mod_lt _ (by decide)⟩, ht⟩, hm⟩, hr⟩
            rw [den_hashArr μ cd L env g (ctx_node hc hn) hlt1 hlt2 hlt3, isNum_sound hc hst,
              lenNode_sound hc (by omega) hcnt, List.drop_zero, List.take_length, flatMap_wordBytes, hbv, hl',
              hlen, Nat.mod_eq_of_lt hW32, bytesAt_words, hrw]
          · cases h
        · cases h
      · cases h
    · cases h
  | cdcopy =>
    simp only [carr] at h
    split at h
    · split at h
      · rename_i hbase hn
        split at h
        · rename_i hra
          split at h
          · rename_i hh
            cases h
            obtain ⟨vd, vo, sl', rfl, hd, ho, ht'⟩ := rel_cons2 hs
            obtain ⟨vl, sl, rfl, hl, ht⟩ := rel_cons ht'
            obtain ⟨e1, hlt1, hlt2, ho32, hnum, hlen⟩ := hh
            subst e1
            have hbv := baseOf_sound hr hd hbase
            have ho' : vo = _ := ho
            have hl' : vl = _ := hl
            subst hbv ho' hl'
            obtain ⟨hm', hr'⟩ := ccopy_ok hc hm hr hra hn hlt1 hlt2 ho32 hnum (fun hW => lenNode_sound hc hW hlen)
            exact ⟨_, rfl, ⟨rfl, ht, hm'⟩, hr'⟩
          · cases h
        · cases h
      · cases h
    · split at h
      · rename_i hbase hn
        split at h
        · rename_i hra
          split at h
          · rename_i hh
            cases h
            obtain ⟨vd, vo, sl', rfl, hd, ho, ht'⟩ := rel_cons2 hs
            obtain ⟨vl, sl, rfl, hl, ht⟩ := rel_cons ht'
            obtain ⟨e1, hlt1, hlt2, ho32, hnum, hlen⟩ := hh
            subst e1
            have hbv := baseOf_sound hr hd hbase
            have ho' : vo = _ := ho
            have hl' : vl = _ := hl
            subst hbv ho' hl'
            obtain ⟨hm', hr'⟩ := ccopy_ok hc hm hr hra hn hlt1 hlt2 ho32 hnum (fun _ => sameLen_sound hc hlen)
            exact ⟨_, rfl, ⟨rfl, ht, hm'⟩, hr'⟩
          · cases h
        · cases h
      · cases h
    · split at h
      · rename_i hbase hn
        split at h
        · rename_i hra
          split at h
          · rename_i hh
            cases h
            obtain ⟨vd, vo, sl', rfl, hd, ho, ht'⟩ := rel_cons2 hs
            obtain ⟨vl, sl, rfl, hl, ht⟩ := rel_cons ht'
            obtain ⟨e1, hlt1, hlt2, ho32, hnum, heq, hlen⟩ := hh
            subst e1
            have hbv := baseOf_sound hr hd hbase
            have ho' : vo = _ := ho
            have hl' : vl = _ := hl
            subst hbv ho' hl'
            rw [heq]
            have ht0 (n : Nat) : TagOk μ cd L env g (.lit n) n := rfl
            obtain ⟨hm', hr'⟩ := ccopy_ok hc hm hr hra hn hlt1 hlt2 ho32 hnum
              (fun _ => (lenIs_sound hc (ht0 _) hlen).1)
            exact ⟨_, rfl, ⟨rfl, ht, hm'⟩, hr'⟩
          · cases h
        · cases h
      · cases h
    · cases h
  | _ => simp [carr] at h

/-- A step by the rules with regions keeps a state with regions. -/
theorem astep_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s s' : CState} {w w' : List Nat} {m : Machine} (hs : AState μ cd L env g s m)
    (h : astep μ c s w = .next s' w') : ∃ m', step cd c.code m = .next m' ∧ AState μ cd L env g s' m' := by
  cases hcs : cstep μ c s w with
  | next s1 w1 =>
    simp only [astep, hcs] at h
    obtain ⟨rfl, rfl⟩ := CStep.next.inj h
    exact astate_old hc hs hcs
  | done => simp [astep, hcs] at h
  | fail =>
    simp only [astep, hcs] at h
    split at h
    · rename_i i len hi
      split at h
      · rename_i s1 w1 hcarr
        cases h
        obtain ⟨m', hm', hok⟩ := carr_next hc hs.1.2.1 hs.1.2.2 hs.2 hcarr
        refine ⟨m', ?_, hok⟩
        unfold step
        rw [hs.1.1, instr_decode hc hi]
        exact hm'
      · cases h
    · cases h

theorem astep_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s : CState} {w : List Nat} {m : Machine} (hs : AState μ cd L env g s m) (h : astep μ c s w = .done) :
    step cd c.code m = .done (.returns (c.outs.map (den μ cd L env g))) := by
  cases hcs : cstep μ c s w with
  | next s1 w1 => simp [astep, hcs] at h
  | done => exact cstep_done hc hs.1 hcs
  | fail =>
    simp only [astep, hcs] at h
    split at h
    · split at h
      · cases h
      · cases h
    · cases h

/-- Checked steps with regions that stop at a state. -/
theorem arun_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {b : CState} {out : Outcome}
    (k : ∀ m', AState μ cd L env g b m' → Reaches cd c.code m' out) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      AState μ cd L env g s m → arun μ c n s w = .at b → Reaches cd c.code m out
  | 0, s, _, m, hs, h => by
      simp only [arun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h => by
      simp only [arun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := astep_next hc hs hstep
        exact reaches_next hm' (arun_at hc k n s' w' m' hs' h)
      · cases h
      · cases h

theorem arun_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      AState μ cd L env g s m → arun μ c n s w = .done →
        Reaches cd c.code m (.returns (c.outs.map (den μ cd L env g)))
  | 0, _, _, _, _, h => by simp [arun] at h
  | n + 1, s, w, m, hs, h => by
      simp only [arun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := astep_next hc hs hstep
        exact reaches_next hm' (arun_done hc n s' w' m' hs' h)
      · rename_i hstep
        exact reaches_done (astep_done hc hs hstep)
      · cases h

/-! ### A state read in another view

A loop's head, the state before a loop and after it, and a function's
view of its arguments name different nodes for the same memory. What one
view remembers, `back`, gives what another may, `head`: a word justified
by a tag relation at the same literal offset, a stretch no longer known, and a region that `back`
finds too, holding an array that is the same in both views (`arrs`).
Nothing `back` reaches is left out of what `head` reaches, so memory past
both is still zero. -/

def literalView : Tag → Tag → Bool
  | .lit x, .lit y => x == y
  | _, _ => false

theorem literalView_sound {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    (f a : Tag) (v : Nat) (h : literalView f a = true) (hv : TagOk μ cd L env g a v) :
    TagOk μ' cd L' env' g' f v := by
  unfold literalView at h
  split at h
  · rw [beq_iff_eq.mp h]; exact hv
  · contradiction

/-- A write of `head` against the writes `back`. -/
def segView (frame : RegionFrame) (rel : Nat → Tag → Tag → Bool) (arrs : Nat → Nat → Bool) (back : List Seg) (w : Seg) : Bool :=
  match w.place with
  | .lit off =>
    decide (w.len = 32 ∧ w.start = 0) &&
      (match lookupWord back off with
        | some a => rel off w.tag a
        | none => false)
  | .gone _ => true
  | .region j lo =>
    (match regionAt j back 0 with
      | some (lo', tb) =>
        decide (lo' = lo) &&
          (match cell w.tag with
            | some a => match cell tb with
              | some b => relateCell frame arrs a b
              | none => false
            | none => true)
      | none => false)
  | _ => false

/-- Write `h` reaches every offset of `len` bytes from `off` on. -/
def reachOk (off len : Nat) (h : Seg) : Bool :=
  match h.place with
  | .lit o => decide (o ≤ off ∧ off + len ≤ o + h.len)
  | .gone o => decide (o ≤ off ∧ off + len ≤ o + h.len)
  | _ => false

/-- What write `w` reaches, a write of `head` reaches. -/
def coverOk (head : List Seg) (w : Seg) : Bool :=
  match w.place with
  | .lit off => head.any (reachOk off w.len)
  | .gone off => head.any (reachOk off w.len)
  | .region j _ =>
    head.any fun h =>
      match h.place with
      | .region j' _ => Nat.beq j' j
      -- A dirty interval covering all word addresses also accounts
      -- for the writes of a dead payload, including masked stores.
      | .gone 0 => decide (W ≤ h.len)
      | _ => false
  | _ => false

def viewOk (arrs : Nat → Nat → Bool) (head back : List Seg) (frame : RegionFrame := .same)
    (rel : Nat → Tag → Tag → Bool := fun _ => literalView) : Bool :=
  head.all (segView frame rel arrs back) && back.all (coverOk head)

/-- A write at a literal offset, one no longer known, or a region's:
    where it lies is the same whatever is given. -/
def Seg.Flat (w : Seg) : Prop :=
  match w.place with
  | .lit _ => True
  | .gone _ => True
  | .region _ _ => True
  | _ => False

theorem tags_flat (asm : Option Given) : ∀ (ws : List Seg), (∀ w, w ∈ ws → w.Flat) →
    (∀ o, wordTag asm ws o = wordTag none ws o) ∧ ∀ k, byteTag asm ws k = byteTag none ws k
  | [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | w :: ws, h => by
      obtain ⟨ih1, ih2⟩ := tags_flat asm ws (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hw := h w List.mem_cons_self
      cases hp : w.place with
      | lit off =>
        exact ⟨fun o => by simp only [wordTag, hp, Place.reach, ih1],
          fun k => by simp only [byteTag, hp, Place.reach, ih2]⟩
      | gone off =>
        exact ⟨fun o => by simp only [wordTag, hp, Place.reach, ih1],
          fun k => by simp only [byteTag, hp, Place.reach, ih2]⟩
      | region j lo =>
        exact ⟨fun o => by simp only [wordTag, hp, Place.reach, ih1],
          fun k => by simp only [byteTag, hp, Place.reach, ih2]⟩
      | past n off lo => simp [Seg.Flat, hp] at hw
      | «when» b v off => simp [Seg.Flat, hp] at hw

/-- The byte a lookup finds is of a write at a literal offset, and which. -/
theorem byteTag_at : ∀ (ws : List Seg) (k : Nat) (t : Tag) (i : Nat), byteTag none ws k = some (t, i) →
    ∃ w, w ∈ ws ∧ ∃ off, w.place = .lit off ∧ off ≤ k ∧ k < off + w.len ∧ t = w.tag ∧ i = w.start + (k - off)
  | [], _, _, _, h => by simp [byteTag] at h
  | w :: ws, k, t, i, h => by
      have next : byteTag none ws k = some (t, i) →
          ∃ w', w' ∈ w :: ws ∧ ∃ off, w'.place = .lit off ∧ off ≤ k ∧ k < off + w'.len ∧ t = w'.tag ∧
            i = w'.start + (k - off) := fun h' => by
        obtain ⟨w', hw, hrest⟩ := byteTag_at ws k t i h'
        exact ⟨w', List.mem_cons_of_mem _ hw, hrest⟩
      cases hp : w.place with
      | lit off =>
        simp only [byteTag, hp, Place.reach] at h
        split at h
        · rename_i hc
          cases h
          exact ⟨w, List.mem_cons_self, off, hp, hc.1, hc.2, rfl, rfl⟩
        · exact next h
      | past n off lo =>
        simp only [byteTag, hp, Place.reach] at h
        split at h <;> first | exact next h | cases h
      | «when» b v off =>
        simp only [byteTag, hp, Place.reach] at h
        split at h <;> first | exact next h | cases h
      | gone off =>
        simp only [byteTag, hp, Place.reach] at h
        split at h <;> first | exact next h | cases h
      | region j lo =>
        simp only [byteTag, hp, Place.reach] at h
        split at h <;> first | exact next h | cases h

theorem segView_flat {frame : RegionFrame} {arrs : Nat → Nat → Bool} {back : List Seg} {w : Seg} {rel : Nat → Tag → Tag → Bool} (h : segView frame rel arrs back w = true) :
    w.Flat := by
  unfold segView at h
  unfold Seg.Flat
  cases hp : w.place <;> simp only [hp] at h ⊢ <;> cases h

theorem segView_lit {frame : RegionFrame} {arrs : Nat → Nat → Bool} {back : List Seg} {w : Seg} {rel : Nat → Tag → Tag → Bool} (h : segView frame rel arrs back w = true)
    {off : Nat} (hp : w.place = .lit off) :
    ∃ a, rel off w.tag a = true ∧ w.len = 32 ∧ w.start = 0 ∧ lookupWord back off = some a := by
  simp only [segView, hp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hs⟩, hv⟩ := h
  split at hv
  · exact ⟨_, hv, hl, hs, by assumption⟩
  · contradiction

theorem segView_region {frame : RegionFrame} {arrs : Nat → Nat → Bool} {back : List Seg} {w : Seg} {rel : Nat → Tag → Tag → Bool} (h : segView frame rel arrs back w = true)
    {j lo : Nat} (hp : w.place = .region j lo) :
    ∃ tb, regionAt j back 0 = some (lo, tb) ∧ ∀ a, cell w.tag = some a → ∃ b, cell tb = some b ∧ relateCell frame arrs a b = true := by
  unfold segView at h
  simp only [hp] at h
  split at h
  · rename_i lo' tb hra
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, htag⟩ := h
    refine ⟨tb, hra, fun a ha => ?_⟩
    simp only [ha] at htag
    split at htag
    · rename_i b hb
      exact ⟨b, hb, htag⟩
    · cases htag
  · cases h

theorem cover_sub {env env' : Env} (hb : env'.base = env.base) (hcp : env'.cap = env.cap) {head : List Seg}
    {w : Seg} (fit : ∀ j lo, w.place = .region j lo → Fit env j lo) (h : coverOk head w = true) {k : Nat} (hk : w.covers env k) :
    ∃ w', w' ∈ head ∧ w'.covers env' k := by
  have lits : ∀ off, head.any (reachOk off w.len) = true → off ≤ k ∧ k < off + w.len →
      ∃ w', w' ∈ head ∧ w'.covers env' k := fun off hany hin => by
    obtain ⟨x, hx, hrx⟩ := List.any_eq_true.mp hany
    refine ⟨x, hx, ?_⟩
    unfold reachOk at hrx
    obtain ⟨hin1, hin2⟩ := hin
    cases hxp : x.place with
    | lit o =>
      simp only [hxp, decide_eq_true_eq] at hrx
      obtain ⟨hr1, hr2⟩ := hrx
      simp only [Seg.covers, hxp]
      exact ⟨by omega, by omega⟩
    | gone o =>
      simp only [hxp, decide_eq_true_eq] at hrx
      obtain ⟨hr1, hr2⟩ := hrx
      simp only [Seg.covers, hxp]
      exact ⟨by omega, by omega⟩
    | past n o l => simp [hxp] at hrx
    | «when» b v o => simp [hxp] at hrx
    | region j l => simp [hxp] at hrx
  unfold coverOk at h
  cases hp : w.place with
  | lit off =>
    simp only [hp] at h
    simp only [Seg.covers, hp] at hk
    exact lits off h hk
  | gone off =>
    simp only [hp] at h
    simp only [Seg.covers, hp] at hk
    exact lits off h hk
  | region j lo =>
    simp only [hp] at h
    simp only [Seg.covers, hp] at hk
    obtain ⟨x, hx, hrx⟩ := List.any_eq_true.mp h
    refine ⟨x, hx, ?_⟩
    cases hxp : x.place with
    | region i l =>
      simp only [hxp] at hrx
      have e := Nat.eq_of_beq_eq_true hrx
      subst e
      simp only [Seg.covers, hxp, hb, hcp]
      exact hk
    | gone off =>
      cases off with
      | zero =>
        simp only [hxp,decide_eq_true_eq] at hrx
        simp only [Seg.covers, hxp, Nat.zero_add]
        refine ⟨Nat.zero_le _, Nat.lt_of_lt_of_le ?_ hrx⟩
        exact hk.elim (fun lt => Nat.lt_trans lt (by decide : 32 < W))
          (fun h => Nat.lt_trans h.2 (fit j lo hp).fitsW)
      | succ => simp [hxp] at hrx
    | _ => simp [hxp] at hrx
  | past n off lo => simp [hp] at h
  | «when» b v off => simp [hp] at h

theorem Fit.view {env env' : Env} (hb : env'.base = env.base) (hcp : env'.cap = env.cap) {j lo : Nat}
    (h : Fit env j lo) : Fit env' j lo :=
  ⟨h.lo32, by rw [hb]; exact h.base0, by rw [hb, hcp]; exact h.adj, h.few, by rw [hcp]; exact h.small, by rw [hb, hcp]; exact h.fits⟩

/-- VIEW. What `back` promises of memory in one view, `head` promises in
    another with the same regions. -/
theorem view_ok {frame : RegionFrame} {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {arrs : Nat → Nat → Bool} {head back : List Seg} {mem : Nat → Nat}
    (hb : env'.base = env.base) (hcp : env'.cap = env.cap)
    (harr : ∀ a b, arrs a b = true → aden μ' cd L' env' g' a = aden μ cd L env g b)
    (hf : frame.valid (aden μ cd L env g) env.saved (aden μ' cd L' env' g') env'.saved)
    {rel : Nat → Tag → Tag → Bool}
    (h : viewOk arrs head back frame rel = true)
    (hword : ∀ off f a, rel off f a = true → TagOk μ cd L env g a (loadWord mem off) →
      TagOk μ' cd L' env' g' f (loadWord mem off))
    (hm : MemOk μ cd L env g back mem)
    (hr : RegsOk μ cd L env g back mem) :
    MemOk μ' cd L' env' g' head mem ∧ RegsOk μ' cd L' env' g' head mem := by
  simp only [viewOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hh, hbk⟩ := h
  obtain ⟨hW, hB⟩ := hm none trivial
  refine ⟨fun asm _ => ?_, fun j lo t hra a ha => ?_, fun w j lo hw hp => ?_, fun F hF k hle => ?_⟩
  · obtain ⟨ew, eb⟩ := tags_flat asm head (fun w hw => segView_flat (hh w hw))
    refine ⟨fun o t ht => ?_, fun k t i hbt => ?_⟩
    · rw [ew] at ht
      obtain ⟨w, hw, hp, htag⟩ := wordTag_mem head o t ht
      obtain ⟨c, hc, _, _, hlk⟩ := segView_lit (hh w hw) hp
      rw [← htag]
      exact hword _ _ _ hc (hW o _ hlk)
    · rw [eb] at hbt
      obtain ⟨w, hw, off, hp, h1, h2, htag, hi⟩ := byteTag_at head k t i hbt
      obtain ⟨c, hc, hlen, hstart, hlk⟩ := segView_lit (hh w hw) hp
      refine ⟨loadWord mem off, by rw [htag]; exact hword _ _ _ hc (hW off _ hlk), ?_⟩
      have := getD_loadWord mem off (j := k - off) (by omega)
      rw [show off + (k - off) = k by omega] at this
      rw [hi, hstart, Nat.zero_add, this]
  · obtain ⟨w, hw, hp, htag⟩ := regionAt_mem j head 0 lo t hra
    obtain ⟨tb, hrb, hrel⟩ := segView_region (hh w hw) hp
    obtain ⟨b, hbcell, hab⟩ := hrel a (by rw [htag, ha])
    obtain ⟨hlen, hent⟩ := hr.content j lo _ hrb b hbcell
    rw [relateCell_sound hf harr a b hab, hb, hcp]
    exact ⟨hlen, hent⟩
  · obtain ⟨tb, hrb, _⟩ := segView_region (hh w hw) hp
    obtain ⟨wb, hwb, hwbp, _⟩ := regionAt_mem j back 0 lo tb hrb
    exact (hr.fit wb j lo hwb hwbp).view hb hcp
  · refine hr.fresh F (fun w hw q hq => ?_) k hle
    obtain ⟨w', hw', hq'⟩ := cover_sub hb hcp (fun i l => hr.fit w i l hw) (hbk w hw) hq
    exact hF w' hw' q hq'

/-! ### The rules that join pieces, for a state with regions -/

theorem arun_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {b : CState}
    (k : ∀ m', AState μ cd L env g b m' → Q m') :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      AState μ cd L env g s m → arun μ c n s w = .at b → Q m
  | 0, s, _, m, hs, h => by
      simp only [arun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h => by
      simp only [arun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := astep_next hc hs hstep
        exact hQ m m' hm' (arun_to hc hQ k n s' w' m' hs' h)
      · cases h
      · cases h

/-- SEGMENT, with regions. -/
theorem aseg_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n : Nat} {a b : CState} {w : List Nat} (h : asegOk μ c n a b w = true)
    {m : Machine} (hm : AState μ cd L env g a m)
    (k : ∀ m', AState μ cd L env g b m' → Q m') : Q m := by
  unfold asegOk at h
  split at h
  · rename_i s hrun
    have : s = b := by simpa using h
    subst this
    exact arun_to hc hQ k n a w m hm hrun
  · cases h

/-- A branch on a parameter, with regions. -/
theorem afork_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n k : Nat} {a taken fall : CState} {w : List Nat}
    (h : aforkOk μ c n a k taken fall w = true)
    {m : Machine} (hm : AState μ cd L env g a m)
    (kT : env k ≠ 0 → ∀ m', AState μ cd L env g taken m' → Q m')
    (kF : env k = 0 → ∀ m', AState μ cd L env g fall m' → Q m') : Q m := by
  unfold aforkOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ht, hfm, len, hi⟩ := cfork_at hf
      refine arun_to hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cfork_sound hc hs'.1 hf
      have e : m''.mem = m'.mem := funext (step_same hc hi rfl hs'.1.1 hstep)
      rcases hcase with ⟨hk, ht'⟩ | ⟨hk, hf'⟩
      · exact hQ _ _ hstep (kT hk m'' ⟨ht', by rw [ht, e]; exact hs'.2⟩)
      · exact hQ _ _ hstep (kF hk m'' ⟨hf', by rw [hfm, e]; exact hs'.2⟩)
    · cases h
  · cases h

/-- A branch on a node, with regions. -/
theorem aforkVal_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n x : Nat} {a taken fall : CState} {w : List Nat}
    (h : aforkValOk μ c n a x taken fall w = true)
    {m : Machine} (hm : AState μ cd L env g a m)
    (kT : Chosen (den μ cd L env g x) true → ∀ m', AState μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g x) false → ∀ m', AState μ cd L env g fall m' → Q m') : Q m := by
  unfold aforkValOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ht, hfm, len, hi⟩ := cforkVal_at hf
      refine arun_to hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cforkVal_sound hc hs'.1 hf
      have e : m''.mem = m'.mem := funext (step_same hc hi rfl hs'.1.1 hstep)
      rcases hcase with ⟨hk, ht'⟩ | ⟨hk, hf'⟩
      · exact hQ _ _ hstep (kT hk m'' ⟨ht', by rw [ht, e]; exact hs'.2⟩)
      · exact hQ _ _ hstep (kF hk m'' ⟨hf', by rw [hfm, e]; exact hs'.2⟩)
    · cases h
  · cases h

/-- LAST, with regions. -/
theorem alast_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w : List Nat} (h : alastOk μ c n a w = true)
    {m : Machine} (hm : AState μ cd L env g a m) :
    Reaches cd c.code m (.returns (c.outs.map (den μ cd L env g))) := by
  unfold alastOk at h
  split at h
  · rename_i hrun
    exact arun_done hc n a w m hm hrun
  · cases h

theorem alast_asked [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w : List Nat} (h : alastOk μ c n a w = true)
    {m : Machine} (hm : AState μ cd L env g a m) {reqs : List Req} (hr : Asked μ cd L env g reqs) :
    Reaches cd c.code m (outcomeOf μ cd L env g c.outs reqs) := by
  rw [outcomeOf_asked hr]
  exact alast_sound hc h hm

/-- A REVERT, with regions. -/
theorem arevert_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w data : List Nat} (h : arevertOk μ c n a w data = true)
    {m : Machine} (hm : AState μ cd L env g a m) : Reaches cd c.code m (.reverts data) := by
  unfold arevertOk at h
  split at h
  · rename_i s hrun
    have hdata : crevert c s = some data := by simpa using h
    exact arun_at hc (b := s) (fun m' hs' => reaches_done (crevert_sound hc hs'.1 hdata)) n a w m hm hrun
  · cases h

/-- A right-aligned selector in slot zero followed by full ABI words. -/
def crevertArgs (μ : Nat) (c : Ctx) (s : CState) (data args : List Nat) : Bool :=
  match c.instr s.pc with
  | some (.revert, _) =>
    match s.tags with
    | .lit o :: .lit len :: _ =>
      match lookupWord s.mem 0 with
      | some (.lit sel) =>
        decide (o = 28 ∧ len = 4 + 32 * args.length ∧ (bytesOf 32 sel).drop 28 = data) &&
          checkOuts μ c s.mem 32 args
      | _ => false
    | _ => false
  | _ => false

theorem crevertArgs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node}
    {c : Ctx} (hc : CtxOk g c) {s : CState} {m : Machine} {data args : List Nat}
    (hs : StateOk μ cd L env g s m) (h : crevertArgs μ c s data args = true) :
    step cd c.code m = .done (.reverts (data ++ args.flatMap fun a => wordBytes (den μ cd L env g a))) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold crevertArgs at h
  simp only at h
  split at h <;> try contradiction
  rename_i _ hi
  split at h <;> try contradiction
  rename_i o len t
  obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
  obtain ⟨sl1, rfl, _⟩ := rel_lit hs1
  split at h <;> try contradiction
  rename_i sel hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, ho⟩ := h
  have hv : loadWord mem 0 = sel := mem_lookup mt mem 0 _ hmem hl
  have head : (bytesOf 32 sel).drop 28 = bytesAt mem 28 4 := by
    rw [← hv, ← bytesAt_word, show 32 = 28 + 4 from rfl, bytesAt_add]
    simp [bytesAt_length]
  simp only [step, instr_decode hc hi, execI, bytesAt_add mem 4, head]
  rw [show 28 + 4 = 32 from rfl, bytesAt_words, checkOuts_sound hc hmem args 32 ho,
    ← flatMap_wordBytes, List.flatMap_map]

def arevertArgsOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (data args : List Nat) : Bool :=
  match arun μ c n a [] with
  | .at s => crevertArgs μ c s data args
  | _ => false

theorem arevertArgs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node}
    {c : Ctx} (hc : CtxOk g c) {n : Nat} {a : CState} {data args : List Nat}
    (h : arevertArgsOk μ c n a data args = true) {m : Machine} (hm : AState μ cd L env g a m) :
    Reaches cd c.code m (.reverts (data ++ args.flatMap fun i => wordBytes (den μ cd L env g i))) := by
  unfold arevertArgsOk at h
  split at h
  · rename_i s hrun
    exact arun_at hc (b := s) (fun _ hs => reaches_done (crevertArgs_sound hc hs.1 h)) n a [] m hm hrun
  · cases h

theorem Refused.hereArgs {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat}
    {data args : List Nat} {reqs : List Req} (hr : Chosen (den μ cd L env g r) false) :
    Refused μ cd L env g (.nonzero r data args :: reqs)
      (data ++ args.flatMap fun a => wordBytes (den μ cd L env g a)) := Or.inl ⟨hr, rfl⟩

/-! ### Word 0 and a new region -/

/-- Reinterpret a folded literal at a segment boundary. The instruction
    checker evaluates a shift of two literals before it sees a region. -/
def literalOffOk (c : Ctx) (x : Nat) (a b : CState) : Bool :=
  match a.tags, c.node x with
  | .lit d :: t, some (.num i) =>
    decide (d = 32 * i % W ∧ b = ⟨a.pc, .off x :: t, a.mem⟩)
  | _, _ => false

theorem literalOff_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {a b : CState} {m : Machine} {x : Nat}
    (h : literalOffOk c x a b = true) (hm : AState μ cd L env g a m) :
    AState μ cd L env g b m := by
  unfold literalOffOk at h
  split at h
  · rename_i d t i ht hn
    obtain ⟨hd,rfl⟩ := of_decide_eq_true h
    obtain ⟨⟨pc,hs,mem⟩,hr⟩ := hm
    rw [ht] at hs
    obtain ⟨v,sl,he,hv,rest⟩ := rel_cons hs
    refine ⟨⟨pc,?_,mem⟩,hr⟩
    rw [he]
    exact ⟨(show v = d from hv).trans (hd.trans (by rw [den_num _ _ _ _ _ (ctx_node hc hn)])),rest⟩
  · cases h

/-- A direct address needs a separate proof of the physical base.
    The following read or write still checks the region and index bound. -/
def litEntryOk (c : Ctx) (j base x : Nat) (a b : CState) : Bool :=
  match a.tags, c.node x with
  | .lit d :: t, some (.num i) =>
    decide (d = base + 32 * i ∧ d < W ∧ b = ⟨a.pc, .entry j x :: t, a.mem⟩)
  | _, _ => false

theorem litEntry_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {a b : CState} {m : Machine} {j base x : Nat}
    (h : litEntryOk c j base x a b = true) (hm : AState μ cd L env g a m)
    (hb : env.base j = base) : AState μ cd L env g b m := by
  unfold litEntryOk at h
  split at h
  · rename_i d t i ht hn
    obtain ⟨hd,hw,rfl⟩ := of_decide_eq_true h
    obtain ⟨⟨pc,hs,mem⟩,hr⟩ := hm
    rw [ht] at hs
    obtain ⟨v,sl,he,hv,rest⟩ := rel_cons hs
    refine ⟨⟨pc,?_,mem⟩,hr⟩
    rw [he]
    refine ⟨?_,rest⟩
    show v = (env.base j + 32 * den μ cd L env g x) % W
    rw [hb, den_num _ _ _ _ _ (ctx_node hc hn), ← hd, Nat.mod_eq_of_lt hw]
    exact hv
  · cases h

def literalSizeOk (μ : Nat) (c : Ctx) (x : Nat) (a b : CState) : Bool :=
  match a.tags with
  | .lit d :: t =>
    lenIs μ c (.lit (d / 32)) x &&
      decide (d = 32 * (d / 32) % W ∧ b = ⟨a.pc, .size x :: t, a.mem⟩)
  | _ => false

theorem literalSize_ok [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {a b : CState} {m : Machine} {x : Nat}
    (h : literalSizeOk μ c x a b = true) (hm : AState μ cd L env g a m) :
    AState μ cd L env g b m := by
  unfold literalSizeOk at h
  split at h
  · rename_i d t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl,hd,rfl⟩ := h
    obtain ⟨⟨pc,hs,mem⟩,hr⟩ := hm
    rw [ht] at hs
    obtain ⟨v,sl,he,hv,rest⟩ := rel_cons hs
    refine ⟨⟨pc,?_,mem⟩,hr⟩
    rw [he]
    have h0 : TagOk μ cd L env g (.lit (d / 32)) (d / 32) := rfl
    exact ⟨(show v = d from hv).trans (hd.trans (by rw [(lenIs_sound hc h0 hl).1])),rest⟩
  · cases h

/-- A state that remembers no write, read as one that remembers the
    literal 0 at offset 0. -/
def zeroOk (a b : CState) : Bool :=
  decide (a.mem = []) && decide (b = ⟨a.pc, a.tags, [Seg.word 0 (.lit 0)]⟩)

theorem loadWord_zero {mem : Nat → Nat} {o : Nat} (h : ∀ q, q < 32 → mem (o + q) = 0) : loadWord mem o = 0 := by
  have e : loadWord mem o = loadWord (fun _ => 0) 0 := by
    unfold loadWord
    exact congrArg (fun l => beNat l 0)
      (bytesAt_congr (f := mem) (g := fun _ => 0) 32 o 0 (fun i hi => by rw [h i hi]))
  rw [e]
  decide

/-- ZERO. Memory that nothing was written to holds 0 at offset 0. -/
theorem zero_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {a b : CState} {m : Machine}
    (h : zeroOk a b = true) (hm : AState μ cd L env g a m) : AState μ cd L env g b m := by
  simp only [zeroOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnil, rfl⟩ := h
  obtain ⟨⟨hpc, hst, _⟩, hr⟩ := hm
  have hz : ∀ k, m.mem k = 0 := fun k =>
    hr.fresh 0 (fun w hw => by rw [hnil] at hw; cases hw) k (Nat.zero_le k)
  refine ⟨⟨hpc, hst, fun asm _ => ⟨fun o t hw => ?_, fun k t i hb => ?_⟩⟩,
    ⟨fun j lo t hra => ?_, fun w j lo hw hp => ?_, fun F _ k _ => hz k⟩⟩
  · simp only [wordTag, Place.reach] at hw
    split at hw
    · rename_i ho
      cases hw
      rw [← ho.1]
      exact loadWord_zero (fun q _ => hz _)
    · split at hw <;> cases hw
  · simp only [byteTag, Place.reach] at hb
    split at hb
    · rename_i hk
      cases hb
      exact ⟨0, rfl, by rw [hz k, zero_bytes _ (by omega)]⟩
    · cases hb
  · simp [regionAt] at hra
  · rcases List.mem_singleton.mp hw with rfl
    cases hp

/-- No write reaches region `j` or past it: each is at a literal offset
    below `lo`, or of a region before `j`, the regions starting at `lo`. -/
def below (j lo : Nat) : List Seg → Bool
  | [] => true
  | w :: ws =>
    (match w.place with
      | .lit off => decide (off + w.len ≤ lo)
      | .gone off => decide (off + w.len ≤ lo)
      | .region k lo' => decide (k < j ∧ lo' = lo)
      | _ => false) && below j lo ws

def hasRegion (j : Nat) (ws : List Seg) : Bool :=
  ws.any fun w =>
    match w.place with
    | .region k _ => Nat.beq k j
    | _ => false

/-- State `b` is state `a` with region `j`, new, holding node `r`: an
    array of zeros with as many entries as node `n` says. Region 0 starts
    at `lo`, and region `j` after the one before it. -/
def newOk (c : Ctx) (j lo r n : Nat) (a b : CState) : Bool :=
  (match c.node r with
    | some (.anew n' z) => decide (n' = n) && decide (n < r ∧ z < r) && isNum c z 0
    | _ => false) &&
  below j lo a.mem && decide (32 ≤ lo ∧ lo < 2 ^ 32 ∧ j < 2 ^ 32) &&
  (Nat.beq j 0 || hasRegion (j - 1) a.mem) &&
  decide (b = ⟨a.pc, a.tags, ⟨.region j lo, 0, .arr r, 0⟩ :: a.mem⟩)

theorem below_region {j lo : Nat} : ∀ (ws : List Seg), below j lo ws = true →
    ∀ w, w ∈ ws → ∀ q lo', w.place = .region q lo' → q < j
  | [], _, _, hw, _, _, _ => by cases hw
  | x :: ws, h, w, hw, q, lo', hp => by
      simp only [below, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | hw'
      · have h1 := h.1
        simp only [hp, decide_eq_true_eq] at h1
        exact h1.1
      · exact below_region ws h.2 w hw' q lo' hp

theorem below_covers {env : Env} {j lo : Nat} (hlo : lo ≤ env.base j) (h32 : 32 ≤ lo)
    (hadj : ∀ k, env.base (k + 1) = env.base k + 32 * env.cap k) :
    ∀ (ws : List Seg), below j lo ws = true → ∀ w, w ∈ ws → ∀ k, w.covers env k → k < env.base j
  | [], _, _, hw, _, _ => by cases hw
  | x :: ws, h, w, hw, k, hk => by
      simp only [below, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | hw'
      · have h1 := h.1
        cases hp : w.place with
        | lit off =>
          simp only [hp, decide_eq_true_eq] at h1
          simp only [Seg.covers, hp] at hk
          omega
        | gone off =>
          simp only [hp, decide_eq_true_eq] at h1
          simp only [Seg.covers, hp] at hk
          omega
        | region q lo' =>
          simp only [hp, decide_eq_true_eq] at h1
          simp only [Seg.covers, hp] at hk
          have := base_apart hadj h1.1
          omega
        | past n off lo' => simp [hp] at h1
        | «when» b v off => simp [hp] at h1
      · exact below_covers hlo h32 hadj ws h.2 w hw' k hk

/-- NEW. A region past every write remembered holds zeros. `n` is known
    to be below 2^32, and the regions lie as `env` says from `lo` on. -/
theorem new_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {j lo r n : Nat} {a b : CState} {m : Machine} (h : newOk c j lo r n a b = true)
    (hbase : env.base 0 = lo) (hadj : ∀ k, env.base (k + 1) = env.base k + 32 * env.cap k)
    (hcap : env.cap j = den μ cd L env g n) (hn : den μ cd L env g n < 2 ^ 32)
    (hm : AState μ cd L env g a m) : AState μ cd L env g b m := by
  simp only [newOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hnode, hbelow⟩, hlo32, hlo, hj⟩, hprev⟩, rfl⟩ := h
  obtain ⟨⟨hpc, hst, hmem⟩, hr⟩ := hm
  have hfit : Fit env j lo := by
    refine ⟨hlo32, hbase, hadj, by omega, by rwa [hcap], ?_⟩
    rcases hprev with h0 | hp
    · have e : j = 0 := Nat.eq_of_beq_eq_true h0
      subst e
      omega
    · obtain ⟨x, hx, hrx⟩ := List.any_eq_true.mp hp
      cases hxp : x.place <;> simp only [hxp] at hrx <;> first | cases hrx | skip
      rename_i q lo'
      have e : q = j - 1 := Nat.eq_of_beq_eq_true hrx
      subst e
      have hf := (hr.fit x _ lo' hx hxp).fits
      have hj0 := below_region a.mem hbelow x hx _ _ hxp
      have e2 : j - 1 + 1 = j := by omega
      have h3 := hadj (j - 1)
      rw [e2] at h3 hf
      omega
  have hlob := hfit.lo_le
  have hcov := below_covers hlob hlo32 hadj a.mem hbelow
  have hzero : ∀ k, env.base j ≤ k → m.mem k = 0 := hr.fresh (env.base j) hcov
  refine ⟨⟨hpc, hst, memOk_region hmem (fun _ _ => rfl)⟩,
    ⟨fun k lo' t hrk => ?_, fun w k lo' hw hp => ?_, fun F hF k hle => ?_⟩⟩
  · simp only [regionAt] at hrk
    by_cases hjk : j = k
    · subst hjk
      simp only [Nat.beq_refl, cond, Nat.zero_le, ite_true] at hrk
      cases hrk
      intro x hx
      cases hx
      simp only [Cell.read]
      split at hnode
      · rename_i n' z hnd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
        obtain ⟨⟨rfl, hlt⟩, hz⟩ := hnode
        rw [aden_anew μ cd L env g (ctx_node hc hnd) hlt.1 hlt.2, isNum_sound hc hz, List.length_replicate, hcap]
        refine ⟨rfl, fun i hi => ?_⟩
        rw [nth_replicate _ _ _ hi]
        exact loadWord_zero (fun q _ => hzero _ (by omega))
      · cases hnode
    · have hb : Nat.beq j k = false := by
        cases hbb : Nat.beq j k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hbb) hjk
      simp only [hb, cond] at hrk
      exact hr.content k lo' t hrk
  · rcases List.mem_cons.mp hw with rfl | hw'
    · cases hp
      exact hfit
    · exact hr.fit w k lo' hw' hp
  · exact hr.fresh F (fun w hw => hF w (List.mem_cons_of_mem _ hw)) k hle

/-- The machine starts as the first state says, with no region. -/
theorem astart_ok (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) :
    AState μ cd L env g ⟨0, [], []⟩ ⟨0, [], fun _ => 0⟩ :=
  ⟨start_ok μ cd L env g,
    ⟨fun j lo t h => (by simp [regionAt] at h), fun w j lo hw => (by cases hw), fun _ _ _ _ => rfl⟩⟩

end Adder.Kernel

/-- info: 'Adder.Kernel.ccopy_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.ccopy_ok
