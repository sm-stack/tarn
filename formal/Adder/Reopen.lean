/-
Reopen a packed heap as ordinary array regions. Each pair of regions
represents one header and one payload. Only the payload is readable
as an array. Forget all low scratch, including the copy cursors, and
reserve the tail so a later allocation cannot assume it is clear.
-/
import Adder.ArrLoop
import Adder.Relocate
import Adder.Slice

namespace Adder.Kernel.WordCopy

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node}
  {lo j floor src : Nat} {ps : List Nat} {m t u : Memory}

/-- Capacities, in words, of the regions starting at index j. -/
def Shape (env : Env) : Nat → List (List Nat) → Prop
  | _, [] => True
  | j, a :: xs => env.cap j = 1 ∧ env.cap (j+1) = a.length ∧ Shape env (j+2) xs

def caps : List (List Nat) → List Nat
  | [] => []
  | a :: xs => 1 :: a.length :: caps xs

/-- Recompute the physical layout from the current logical arrays. -/
def layout (lo : Nat) (xs : List (List Nat)) (e : Env) :=
  withRegs (laid lo (nth (caps xs))) e

theorem shape (xs : List (List Nat)) (e : Env) : Shape (layout lo xs e) 0 xs := by
  suffices ∀ ys j, (∀ i, (layout lo xs e).cap (j+i) = nth (caps ys) i) →
      Shape (layout lo xs e) j ys from this xs 0 (by intro i; rw [Nat.zero_add]; rfl)
  intro ys
  induction ys with
  | nil => exact fun _ _ => trivial
  | cons a ys ih =>
    intro j h
    exact ⟨h 0,h 1,ih (j+2) (fun i => by rw [Nat.add_assoc, Nat.add_comm 2, h]; rfl)⟩

def segments (lo : Nat) : Nat → List Nat → List Seg
  | _, [] => [Slice.reserve]
  | j, a :: ids => ⟨.region (j+1) lo,0,.arr a,0⟩ :: segments lo (j+2) ids

private theorem words (m : Memory) (xs : List Nat) (p : Nat)
    (h : readWords m p xs.length = xs) :
    ∀ i, i < xs.length → loadWord m (p+32*i) = nth xs i := by
  induction xs generalizing p with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, readWords, List.cons.injEq] at h
    intro i hi
    cases i with
    | zero => simpa [nth] using h.1
    | succ i =>
      rw [show p + 32*(i+1) = p+32+32*i by omega]
      exact ih _ h.2 i (by simpa using hi)

/-- The next head uses these exact array node IDs. Its bases are
    supplied by the layout, never inferred from unchecked pointers. -/
theorem reopen {ids : List Nat} {xs : List (List Nat)}
    (base : env.base 0 = lo) (low : 32 ≤ lo)
    (adj : ∀ i, env.base (i+1) = env.base i + 32 * env.cap i)
    (few : j + 2 * ids.length < 2^64)
    (fits : env.base j < 2^64 * (j+1))
    (bounded : ∀ a ∈ xs, a.length < 2^32)
    (sizes : Shape env j xs)
    (values : ids.map (aden μ cd L env g) = xs)
    (data : Holds m (pointers (env.base j) xs) xs)
    (tail : ∀ k, 2*W ≤ k → m k = 0) :
    MemOk μ cd L env g (segments lo j ids) m ∧ RegsOk μ cd L env g (segments lo j ids) m := by
  induction ids generalizing j xs with
  | nil =>
    refine ⟨fun asm _ => ⟨?_,?_⟩, ⟨?_,?_,?_⟩⟩
    · simp [segments, Slice.reserve, wordTag, Place.reach]
    · simp [segments, Slice.reserve, byteTag, Place.reach]
    · simp [segments, Slice.reserve, regionAt]
    · simp [segments, Slice.reserve]
      rintro w i l rfl h; cases h
    · intro F hF k hk
      apply tail
      apply Nat.le_of_not_lt
      intro lt
      exact Nat.not_lt_of_ge hk (hF Slice.reserve (by simp [segments]) k ⟨Nat.zero_le _, lt⟩)
  | cons a ids ih =>
    cases xs with
    | nil => cases values
    | cons x xs =>
      simp only [List.map, List.cons.injEq] at values
      simp only [List.length_cons] at few
      obtain ⟨header, len, more⟩ := sizes
      have bound := bounded x (by simp)
      have here : env.base (j+1) = env.base j + 32 := by rw [adj,header,Nat.mul_one]
      have next : env.base (j+2) = env.base j + width x := by
        rw [adj (j+1),here,len,width]; omega
      have fit : Fit env (j+1) lo := by
        refine ⟨low,base,adj,by omega,by omega,?_⟩
        rw [here,len,Nat.mul_add _ (j+1) 1]; omega
      have later : env.base (j+2) < 2^64 * (j+2+1) := by
        rw [adj (j+1),Nat.mul_add _ (j+2) 1]
        have := fit.fits
        omega
      have rest : Holds m (pointers (env.base (j+2)) xs) xs := by rw [next]; exact data.2
      obtain ⟨mem,regs⟩ := ih (j := j+2) (by omega) later
        (fun b h => bounded b (.tail _ h)) more values.2 rest
      refine ⟨memOk_region mem (fun _ _ => rfl),⟨?_,?_,?_⟩⟩
      · intro k l tag found
        simp only [segments,regionAt] at found
        cases eq : Nat.beq (j+1) k with
        | false =>
          rw [eq] at found
          exact regs.content _ _ _ found
        | true =>
          simp only [eq,cond,Nat.zero_le,if_true] at found
          cases found
          rw [← Nat.eq_of_beq_eq_true eq]
          intro cell hc
          cases hc
          have body : readWords m (env.base j + 32) x.length = x :=
            (List.cons.inj data.1).2
          simp only [Cell.read,values.1,len,here]
          exact ⟨trivial,words m _ _ body⟩
      · intro w k l h p
        rcases List.mem_cons.mp h with rfl | hw
        · cases p; exact fit
        · exact regs.fit _ _ _ hw p
      · exact fun F hF => regs.fresh F (fun w hw => hF w (.tail _ hw))

theorem Moves.suffix {dst : Nat} {xs : List (List Nat)}
    (h : Moves floor m t dst ps xs) (i : Nat) (hi : floor ≤ i) (ge : dst + size xs ≤ i) :
    t i = m i := by
  induction h with
  | nil => rfl
  | cons one rest ih =>
    rw [size] at ge
    exact (ih (by omega)).trans (one.frame i hi (.inr (by unfold width at ge; omega)))

/-- Re-establish the region checker at a loop head after both transfers.
    The stack must already describe the new layout. No stale memory
    above the packed prefix is assumed to be zero below the word limit. -/
theorem reclaim_state {ids stack : List Nat} {tags : List Tag} {pc : Nat}
    {xs : List (List Nat)}
    (data : Holds m ps xs) (safe : Below floor src ps xs)
    (reserved : 544 ≤ floor) (base : floor ≤ lo) (down : lo ≤ src)
    (fits : src + size xs < W) (small : lo < 2^64)
    (stage : Moves floor m t src ps xs) (pack : Moves floor t u lo (pointers src xs) xs)
    (few : 2 * ids.length < 2^64)
    (bounded : ∀ a ∈ xs, a.length < 2^32)
    (values : ids.map (aden μ cd L env g) = xs)
    (tail : ∀ k, 2*W ≤ k → m k = 0)
    (live : Rel (TagOk μ cd L (layout lo xs env) g) tags stack) :
    AState μ cd L (layout lo xs env) g ⟨pc,tags,segments lo 0 ids⟩ ⟨pc,stack,u⟩ := by
  have newValues : ids.map (aden μ cd L (layout lo xs env) g) = xs := by
    refine Eq.trans (List.map_congr_left ?_) values
    exact fun i _ => aden_regs μ cd L _ env g i
  have fresh : ∀ k, 2*W ≤ k → u k = 0 := by
    intro k hk
    rw [pack.suffix k (by omega) (by omega),stage.suffix k (by omega) (by omega),tail k hk]
  have saved := (reclaim data safe base down stage pack).1
  obtain ⟨mem,regs⟩ := reopen (env := layout lo xs env) (lo := lo) (j := 0)
    rfl (by omega) (fun _ => rfl) (by omega) (by change lo < _; omega)
    bounded (shape xs env) newValues saved fresh
  exact ⟨⟨rfl,live,mem⟩,regs⟩

/-- The machine keeps pairs of payload addresses and logical lengths
    above the scalar stack. Headers are not array elements. -/
def descriptors (stack : List Nat) : Nat → List (List Nat) → List Nat
  | _, [] => stack
  | p, a :: xs => (p+32) :: a.length :: descriptors stack (p+width a) xs

def fields (tags : List Tag) : Nat → List Nat → List Tag
  | _, [] => tags
  | j, a :: ids => .addr (j+1) :: .len a :: fields tags (j+2) ids

theorem descriptors_ok {stack ids : List Nat} {tags : List Tag} {xs : List (List Nat)}
    (adj : ∀ i, env.base (i+1) = env.base i + 32 * env.cap i)
    (fits : env.base j + size xs < W)
    (sizes : Shape env j xs)
    (values : ids.map (aden μ cd L env g) = xs)
    (live : Rel (TagOk μ cd L env g) tags stack) :
    Rel (TagOk μ cd L env g) (fields tags j ids) (descriptors stack (env.base j) xs) := by
  induction ids generalizing j xs with
  | nil =>
    simp only [List.map] at values
    subst xs
    exact live
  | cons a ids ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map, List.cons.injEq] at values
      obtain ⟨header,len,rest⟩ := sizes
      have here : env.base (j+1) = env.base j + 32 := by rw [adj, header, Nat.mul_one]
      have next : env.base (j+2) = env.base j + width x := by
        rw [adj (j+1),here,len,width]; omega
      simp only [size,width] at fits
      refine ⟨⟨here.symm,by omega⟩,⟨values.1.symm ▸ rfl,by omega⟩,?_⟩
      rw [← next]
      exact ih (j := j+2) (by rw [next,width]; omega) rest values.2

/-- Check the identities of the next turn's array parameters against the
    body outputs. The order can change, and an output can occur twice. -/
def bindArrays (c : Ctx) (outs : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => arrTurn c outs a b && bindArrays c outs as bs
  | _, _ => false

def handoff (c : Ctx) (outs : List Nat) (ids : List Nat) : Bool :=
  bindArrays c outs ids outs

theorem bindArrays_ok {B : Body} {c : Ctx} {ids outs : List Nat} {n r : Nat} {σ : St}
    (hc : CtxOk B.nodes c) (h : bindArrays c B.anext ids outs = true) :
    let next := aturn μ cd L B n (r+1) σ
    ids.map (aden μ cd L (loopEnv n next r) B.nodes) =
      outs.map (aden μ cd L (loopEnv n σ (r+1)) B.nodes) := by
  intro next
  induction ids generalizing outs with
  | nil =>
    cases outs with
    | nil => rfl
    | cons => cases h
  | cons a as ih =>
    cases outs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨pair,rest⟩ := Bool.and_eq_true_iff.mp h
      have eq := arrTurn_sound (μ := μ) (cd := cd) (Lb := L) (size := n) (r := r)
        (σ := σ) (E := noEnv) hc a b pair
      simp only [aenv,aden_regs] at eq
      simp only [List.map, List.cons.injEq]
      exact ⟨eq, ih rest⟩

theorem handoff_ok {B : Body} {c : Ctx} {ids : List Nat} {n r : Nat} {σ : St}
    (hc : CtxOk B.nodes c) (h : handoff c B.anext ids = true) :
    let next := aturn μ cd L B n (r+1) σ
    ids.map (aden μ cd L (loopEnv n next r) B.nodes) = next.arrs :=
  bindArrays_ok hc h

/-- After the transfers checked by the copy routine, restore a head in
    the layout indexed by the next logical state. Only the scalar tail
    is supplied by the caller. -/
private theorem packed_turn {B : Body} {ids stack : List Nat} {tags : List Tag}
    {pc n r : Nat} {σ : St} {xs : List (List Nat)}
    (low : 32 ≤ lo)
    (small : lo < 2^64) (few : 2 * ids.length < 2^64)
    (tail : ∀ k, 2*W ≤ k → u k = 0) :
    let next := aturn μ cd L B n (r+1) σ
    let E := aenv (laid lo (nth (caps xs))) n next r
    ids.map (aden μ cd L (loopEnv n next r) B.nodes) = xs →
    Holds u (pointers lo xs) xs →
    lo + size xs < W →
    (∀ a ∈ xs, a.length < 2^32) →
    Rel (TagOk μ cd L E B.nodes) tags stack →
    AState μ cd L E B.nodes ⟨pc,fields tags 0 ids,segments lo 0 ids⟩
      ⟨pc,descriptors stack lo xs,u⟩ := by
  intro next E values saved fits bounded live
  have vals : ids.map (aden μ cd L E B.nodes) = xs := by
    refine Eq.trans (List.map_congr_left ?_) values
    exact fun i _ => aden_regs μ cd L _ _ _ i
  obtain ⟨mem,regs⟩ := reopen (env := E) (lo := lo) (j := 0)
    rfl low (fun _ => rfl) (by omega) small bounded (shape _ _) vals saved tail
  exact ⟨⟨rfl,descriptors_ok (j := 0) (env := E) (fun _ => rfl)
    fits (shape _ _) vals live,mem⟩,regs⟩

/-- The inline and stack-return routines do not reserve the low
    scratch words of the older memory-return convention. Their transfers
    establish this bound even with a small heap floor. -/
theorem downward_fit {dst : Nat} {xs : List (List Nat)}
    (ok : downward dst ps xs = true) (fit : dst < W) : dst + size xs < W := by
  induction xs generalizing dst ps with
  | nil => simpa [size] using fit
  | cons a xs ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [downward, Bool.and_eq_true, decide_eq_true_eq] at ok
      rw [size, ← Nat.add_assoc]
      exact ih ok.2 (Nat.lt_of_le_of_lt (Nat.add_le_add_right ok.1.1 _) ok.1.2)

/-- Two passes permit arbitrary permutations and repeated sources. -/
theorem reclaim_turn {B : Body} {c : Ctx} {ids stack : List Nat} {tags : List Tag}
    {pc n r : Nat} {σ : St} (hc : CtxOk B.nodes c) (bind : handoff c B.anext ids = true)
    (reserved : 32 ≤ lo) (base : floor ≤ lo) (down : lo ≤ src)
    (small : lo < 2^64) (few : 2 * ids.length < 2^64)
    (tail : ∀ k, 2*W ≤ k → m k = 0) :
    let next := aturn μ cd L B n (r+1) σ
    let E := aenv (laid lo (nth (caps next.arrs))) n next r
    Holds m ps next.arrs → Below floor src ps next.arrs →
    src + size next.arrs < W →
    Moves floor m t src ps next.arrs →
    Moves floor t u lo (pointers src next.arrs) next.arrs →
    (∀ a ∈ next.arrs, a.length < 2^32) →
    Rel (TagOk μ cd L E B.nodes) tags stack →
    AState μ cd L E B.nodes ⟨pc,fields tags 0 ids,segments lo 0 ids⟩
      ⟨pc,descriptors stack lo next.arrs,u⟩ := by
  intro next E data safe fits stage pack bounded live
  have fresh : ∀ k, 2*W ≤ k → u k = 0 := by
    intro k hk
    rw [pack.suffix k (by omega) (by omega),stage.suffix k (by omega) (by omega),tail k hk]
  exact packed_turn (B := B) (n := n) (r := r) (σ := σ)
    reserved
    small few fresh (handoff_ok hc bind) (reclaim data safe base down stage pack).1
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right down _) fits) bounded live

/-- One pass suffices when none of the payloads moves upwards.
    Physical order is independent of parameter order. Put stable
    buffers first, even when the first logical result changes length.
    Only the parameter IDs actually checked here enter the new state. -/
theorem slide_turn {B : Body} {c : Ctx} {ids outs stack : List Nat} {tags : List Tag}
    {pc n r : Nat} {σ : St} (hc : CtxOk B.nodes c) (bind : bindArrays c B.anext ids outs = true)
    (reserved : 32 ≤ lo) (base : floor ≤ lo)
    (small : lo < 2^64) (few : 2 * ids.length < 2^64)
    (tail : ∀ k, 2*W ≤ k → m k = 0) :
    let next := aturn μ cd L B n (r+1) σ
    let xs := ids.map (aden μ cd L (loopEnv n next r) B.nodes)
    let E := aenv (laid lo (nth (caps xs))) n next r
    let results := outs.map (aden μ cd L (loopEnv n σ (r+1)) B.nodes)
    Holds m ps results → downward lo ps results = true →
    Moves floor m u lo ps results →
    (∀ a ∈ results, a.length < 2^32) →
    Rel (TagOk μ cd L E B.nodes) tags stack →
    AState μ cd L E B.nodes ⟨pc,fields tags 0 ids,segments lo 0 ids⟩
      ⟨pc,descriptors stack lo xs,u⟩ := by
  intro next xs E results data ok move bounded live
  have values : xs = results := bindArrays_ok hc bind
  have fits := downward_fit ok (Nat.lt_trans small (by decide))
  have saved := move.downward_ok ok base data
  have fresh : ∀ k, 2*W ≤ k → u k = 0 := by
    intro k hk
    rw [move.suffix k (by omega) (by omega),tail k hk]
  exact packed_turn (B := B) (n := n) (r := r) (σ := σ) (xs := xs)
    reserved
    small few fresh rfl (values.symm ▸ saved) (values.symm ▸ fits) (values.symm ▸ bounded) live

end Adder.Kernel.WordCopy
