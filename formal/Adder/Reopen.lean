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

end Adder.Kernel.WordCopy
