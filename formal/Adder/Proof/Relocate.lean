/-
An array crossing a back edge may have a new length or alias another
result. Save the complete list of results above the heap, then copy
that packed image down over the dead turn. Every copy includes a header,
even for an empty payload. Only the live prefix survives the turn.
-/
import Adder.Surface.WordCopy

namespace Adder.Kernel.WordCopy

abbrev Memory := Nat → Nat

def width (a : List Nat) := 32 * (a.length + 1)

def size : List (List Nat) → Nat
  | [] => 0
  | a :: xs => width a + size xs

def pointers (base : Nat) : List (List Nat) → List Nat
  | [] => []
  | a :: xs => base :: pointers (base + width a) xs

/-- A complete header and payload at each address. -/
def Holds (m : Memory) : List Nat → List (List Nat) → Prop
  | [], [] => True
  | p :: ps, a :: xs => readWords m p (a.length+1) = a.length :: a ∧ Holds m ps xs
  | _, _ => False

/-- The frame and contents delivered by one call. The low slots can also
    change in the caller, which keeps its cursors and return address there. -/
structure Transfer (floor : Nat) (m m' : Memory) (src dst n : Nat) : Prop where
  words : readWords m' dst (n+1) = readWords m src (n+1)
  frame : ∀ i, floor ≤ i → (i < dst ∨ dst + 32*(n+1) ≤ i) → m' i = m i

/-- Discharge one transfer with the actual shared EVM subroutine. -/
theorem transfer_call {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}
    (hc : CtxOk g c) (hq : Back cd c.code Q) {pc ret : Nat}
    (ok : routine c pc = true) (hr : c.dest ret = true)
    (n src dst : Nat) (s : List Nat) (m : Memory)
    (hs : src + 32*(n+1) < W) (hd : dst + 32*(n+1) < W)
    (scratch : 544 ≤ src) (direction : dst ≤ src ∨ src + 32*(n+1) ≤ dst)
    {floor : Nat} (reserved : 544 ≤ floor)
    (k : ∀ m', Transfer floor m m' src dst n → Q ⟨ret,s,m'⟩) :
    Q ⟨pc,ret::dst::src::32*(n+1)::s,m⟩ :=
  call hc hq ok hr n src dst s m hs hd scratch direction fun m' h f =>
    k m' ⟨h, fun i hi => f i (.inr (Nat.le_trans reserved hi))⟩

inductive Moves (floor : Nat) : Memory → Memory → Nat → List Nat → List (List Nat) → Prop where
  | nil (m : Memory) (dst : Nat) : Moves floor m m dst [] []
  | cons {m m' m'' : Memory} {p dst : Nat} {ps : List Nat} {a : List Nat} {xs : List (List Nat)}
      (one : Transfer floor m m' p dst a.length)
      (rest : Moves floor m' m'' (dst + width a) ps xs) :
      Moves floor m m'' dst (p :: ps) (a :: xs)

variable {m m' m'' : Memory} {dst lo src floor : Nat} {ps : List Nat} {xs : List (List Nat)}

theorem Moves.prefix (h : Moves floor m m' dst ps xs) (i : Nat) (hi : floor ≤ i) (lt : i < dst) :
    m' i = m i := by
  induction h with
  | nil => rfl
  | cons one _ ih => exact (ih (by omega)).trans (one.frame i hi (.inl lt))

/-- Every source ends below the staging area. No pairwise disjointness
    among the sources is needed. -/
def Below (floor top : Nat) : List Nat → List (List Nat) → Prop
  | [], [] => True
  | p :: qs, a :: ys => (floor ≤ p ∧ p + width a ≤ top) ∧ Below floor top qs ys
  | _, _ => False

private theorem preserve (h : Holds m ps xs) (safe : Below floor dst ps xs)
    (f : ∀ i, floor ≤ i → i < dst → m' i = m i) (le : dst ≤ lo) :
    Holds m' ps xs ∧ Below floor lo ps xs := by
  induction xs generalizing ps with
  | nil => cases ps <;> simp_all [Holds, Below]
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [Below, Holds, width] at h safe ⊢
      obtain ⟨h', b'⟩ := ih h.2 safe.2
      exact ⟨⟨(unchanged _ _ (fun i hi hj => f i (by omega) (by omega))).trans h.1, h'⟩,
        ⟨safe.1.1, Nat.le_trans safe.1.2 le⟩, b'⟩

theorem Moves.save (h : Moves floor m m' dst ps xs) (data : Holds m ps xs)
    (safe : Below floor dst ps xs) (base : floor ≤ dst) : Holds m' (pointers dst xs) xs := by
  induction h with
  | nil => trivial
  | @cons m t u p d qs a ys one rest ih =>
    obtain ⟨tail, next⟩ := preserve (lo := d + width a) data.2 safe.2
      (fun i hi lt => one.frame i hi (.inl lt)) (by omega)
    refine ⟨?_, ih tail next (by omega)⟩
    exact (unchanged _ _ (fun i hi hj => rest.prefix i (by omega) hj)).trans (one.words.trans data.1)

theorem Moves.restore (h : Moves floor m m' dst ps xs) (hp : ps = pointers src xs)
    (data : Holds m ps xs) (base : floor ≤ dst) (down : dst ≤ src) :
    Holds m' (pointers dst xs) xs := by
  induction h generalizing src with
  | nil => trivial
  | @cons m t u p d qs a ys one rest ih =>
    simp only [pointers, List.cons.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    have next : ∀ (ys : List (List Nat)) (b : Nat), d + width a ≤ b →
        Holds m (pointers b ys) ys → Holds t (pointers b ys) ys := by
      intro zs
      induction zs with
      | nil => exact fun _ _ h => h
      | cons z zs sub =>
        intro b hb hh
        refine ⟨?_, sub _ (by omega) hh.2⟩
        exact (unchanged _ _ (fun i hi _ => one.frame i (by omega) (.inr (by unfold width at hb; omega)))).trans hh.1
    refine ⟨?_, ih rfl (next ys _ (by omega) data.2) (by omega) (by omega)⟩
    exact (unchanged _ _ (fun i hi hj => rest.prefix i (by omega) hj)).trans (one.words.trans data.1)

/-- The restored heap ends at dst + size xs independently of the peak
    of this turn. Old payloads may overlap the new packed image. -/
theorem reclaim (data : Holds m ps xs) (safe : Below floor src ps xs)
    (base : floor ≤ dst) (down : dst ≤ src)
    (stage : Moves floor m m' src ps xs) (pack : Moves floor m' m'' dst (pointers src xs) xs) :
    Holds m'' (pointers dst xs) xs ∧
    (∀ i, floor ≤ i → i < dst → m'' i = m i) := by
  exact ⟨pack.restore rfl (stage.save data safe (by omega)) base down,
    fun i hi lt => (pack.prefix i hi lt).trans (stage.prefix i hi (by omega))⟩

/-- The address and direction obligations for every call in a batch. -/
def Safe (dst : Nat) : List Nat → List (List Nat) → Prop
  | [], [] => True
  | p :: qs, a :: ys =>
      (544 ≤ p ∧ p + width a < W ∧ dst + width a < W ∧
        (dst ≤ p ∨ p + width a ≤ dst)) ∧ Safe (dst + width a) qs ys
  | _, _ => False

theorem plan (safe : Below floor src ps xs) (reserved : 544 ≤ floor)
    (base : floor ≤ dst) (down : dst ≤ src) (fits : src + size xs < W) :
    Safe src ps xs ∧ Safe dst (pointers src xs) xs := by
  induction xs generalizing ps src dst with
  | nil => cases ps <;> simp_all [Below, pointers, Safe]
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [size] at fits
      have enlarge : ∀ (qs : List Nat) (ys : List (List Nat)),
          Below floor src qs ys → Below floor (src + width a) qs ys := by
        intro qs ys
        induction ys generalizing qs with
        | nil => cases qs <;> simp [Below]
        | cons y ys inv =>
          cases qs with
          | nil => simp [Below]
          | cons q qs =>
            intro h
            exact ⟨⟨h.1.1, Nat.le_trans h.1.2 (Nat.le_add_right _ _)⟩, inv qs h.2⟩
      obtain ⟨left,right⟩ := ih (dst := dst + width a) (enlarge ps xs safe.2)
        (by omega) (by omega) (by omega)
      have hp : floor ≤ p ∧ p + width a ≤ src := safe.1
      exact ⟨⟨⟨by omega, by omega, by omega, .inr hp.2⟩,left⟩,
        ⟨⟨by omega, by omega, by omega, .inl down⟩,right⟩⟩

/-- Concrete witness using the same scratch stores and copies as the
    subroutine. No assumed relation between initial and final memories. -/
theorem execute (safe : Safe dst ps xs) (reserved : 544 ≤ floor) (m : Memory) :
    ∃ t, Moves floor m t dst ps xs := by
  induction xs generalizing ps dst m with
  | nil =>
    cases ps with
    | nil => exact ⟨_, .nil m dst⟩
    | cons => contradiction
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      let n := a.length+1
      let z := saved m p dst (32*n)
      have keep : ∀ i, 544 ≤ i → z i = m i := by
        intro i hi
        unfold z saved
        rw [storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega)]
      have hp : 544 ≤ p := safe.1.1
      obtain ⟨t, ht⟩ := ih safe.2 (move n p dst z)
      exact ⟨t, .cons ⟨(copied _ _ _ _ safe.1.2.2.2).trans
        (unchanged _ _ (fun i hi _ => keep i (by omega))),
        fun i hi ho => (outside _ _ _ _ ho).trans (keep i (by omega))⟩ ht⟩

/-- The two batches exist and restore the complete array state for
    arbitrary payloads with a single bound on peak memory. -/
theorem compact (data : Holds m ps xs) (safe : Below floor src ps xs) (reserved : 544 ≤ floor)
    (base : floor ≤ dst) (down : dst ≤ src) (fits : src + size xs < W) :
    ∃ t u, Moves floor m t src ps xs ∧ Moves floor t u dst (pointers src xs) xs ∧
      Holds u (pointers dst xs) xs ∧ (∀ i, floor ≤ i → i < dst → u i = m i) := by
  obtain ⟨a,b⟩ := plan safe reserved base down fits
  obtain ⟨t,stage⟩ := execute a reserved m
  obtain ⟨u,pack⟩ := execute b reserved t
  exact ⟨t,u,stage,pack,reclaim data safe base down stage pack⟩


/-- Each header is already at, or above, its packed destination. The
    sources need not be consecutive. The test advances by the actual
    payload length, including a word for a zero-length array. -/
def downward (dst : Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | p :: ps, a :: xs => decide (dst ≤ p ∧ p + width a < W) && downward (dst + width a) ps xs
  | _, _ => false

/-- A buffer already in place contributes no instructions or scratch
    writes. Its header and payload are still checked by the caller. -/
theorem Moves.stay {a : List Nat} (rest : Moves floor m m' (dst + width a) ps xs) :
    Moves floor m m' dst (dst :: ps) (a :: xs) :=
  .cons ⟨rfl, fun _ _ _ => rfl⟩ rest

theorem downward_safe (ok : downward dst ps xs = true) (base : 544 ≤ dst) (fit : dst < W) :
    Safe dst ps xs ∧ dst + size xs < W := by
  induction xs generalizing dst ps with
  | nil => cases ps <;> simp_all [downward,Safe,size]
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [downward,Bool.and_eq_true,decide_eq_true_eq] at ok
      have h := ok.1
      have tail := ih ok.2 (by omega) (by omega)
      rw [size]
      exact ⟨⟨⟨by omega, h.2, by omega, .inl h.1⟩, tail.1⟩,by omega⟩

/-- Earlier transfers cannot clobber a later source. In particular, a
    stable prefix followed by newly allocated buffers needs just one
    pass over the new buffers, with no staging area. -/
theorem Moves.downward_ok (h : Moves floor m m' dst ps xs)
    (ok : downward dst ps xs = true) (base : floor ≤ dst) (data : Holds m ps xs) :
    Holds m' (pointers dst xs) xs := by
  induction h with
  | nil => trivial
  | @cons m t u p d qs a ys one rest ih =>
    simp only [downward, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨(unchanged _ _ (fun i hi hj => rest.prefix i (by omega) hj)).trans
      (one.words.trans data.1), ih ok.2 (by omega) ?_⟩
    suffices ∀ (zs : List (List Nat)) (rs : List Nat) (b : Nat), d + width a ≤ b →
        downward b rs zs = true → Holds m rs zs → Holds t rs zs from
      this ys qs _ (Nat.le_refl _) ok.2 data.2
    intro zs
    induction zs with
    | nil => intro rs; cases rs <;> simp [Holds]
    | cons z zs sub =>
      intro rs
      cases rs with
      | nil => simp [downward]
      | cons r rs =>
        intro b hb good old
        simp only [downward, Bool.and_eq_true, decide_eq_true_eq] at good
        refine ⟨?_, sub rs _ (by omega) good.2 old.2⟩
        exact (unchanged _ _ (fun i hi _ => one.frame i (by omega)
          (.inr (by unfold width at hb; omega)))).trans old.1

/-- A live array carries its logical length in a descriptor. The header
    moves with the payload but need not contain a readable length. -/
def Payloads (m : Memory) : List Nat → List (List Nat) → Prop
  | [], [] => True
  | p :: ps, a :: xs => readWords m (p+32) a.length = a ∧ Payloads m ps xs
  | _, _ => False

theorem Holds.payloads (data : Holds m ps xs) : Payloads m ps xs := by
  induction xs generalizing ps with
  | nil => cases ps <;> first | contradiction | trivial
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps => exact ⟨(List.cons.inj data.1).2, ih data.2⟩

private theorem Payloads.above (data : Payloads m ps xs) (ok : downward dst ps xs = true)
    (same : ∀ i, dst ≤ i → m' i = m i) : Payloads m' ps xs := by
  induction xs generalizing dst ps with
  | nil => cases ps <;> first | contradiction | trivial
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [downward,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨(unchanged _ _ (fun i hi _ => same i (by omega))).trans data.1,
        ih data.2 ok.2 (fun i hi => same i (by omega))⟩

/-- The current turn may only expose payload reads through RegsOk.
    Include the header in the copy length and discard its value. -/
theorem Moves.payloads (h : Moves floor m m' dst ps xs)
    (ok : downward dst ps xs = true) (base : floor ≤ dst) (data : Payloads m ps xs) :
    Payloads m' (pointers dst xs) xs := by
  induction h with
  | nil => trivial
  | @cons m t u p d qs a ys one rest ih =>
    simp only [downward,Bool.and_eq_true,decide_eq_true_eq] at ok
    have moved : readWords t (d+32) a.length = readWords m (p+32) a.length :=
      (List.cons.inj one.words).2
    refine ⟨(unchanged _ _ (fun i hi hj => rest.prefix i (by omega)
      (by unfold width; omega))).trans (moved.trans data.1), ih ok.2 (by omega) ?_⟩
    exact Payloads.above data.2 ok.2 fun i hi =>
      one.frame i (by omega) (.inr hi)

end Adder.Kernel.WordCopy
