/-
Bounds between a kernel's nodes, and the accesses with no test they pay
for.

A segment checked by `fsegOk` (`Check.lean`) is given pairs of an index
node and an array node, and reads or writes the entry with no test of
the index. `fseg_to` is its rule, and asks that each index is below its
array's length (`Within`).

That is owed from bounds. A bound is `l ≤ r`, each side a sum of
quantities with coefficients and a constant, a quantity being a node, a
literal, an array's length or a value the view around a body fixes
(`ghost`); or it says of a node that it is zero or not. Bounds come from
what holds where the segment starts (`hyps`), from the tests the path
passed (`K`), from the counter of the turn (`ctr`) and from what a node
is (`Why`): a number, a difference or a sum that does not wrap, a
product by a number, a shift right, an AND with a literal, a choice whose test a bound settles,
the length of a literal array or one made with a node or as long as another. The
optimizer (`src/bounds.rs`) names them one by one, and a
bound owed is then shown as a sum of bounds known, each times a number
(`follows`): nothing is searched for.

Not here: bounds through a loop or a function (`ArrLoop.lean`); a
capacity above an array's length, so a write is owed the same bound as
a read; a bound of a node that is a choice whose test is not known; a
lower bound on a product with unknown factors or on a shift.
-/
import Adder.Proof.Region
import Adder.Proof.Loop

namespace Adder.Kernel

variable {μ : Nat}

/-! ### A segment given indexes inside their arrays -/

/-- Each index given is below the length of its array. -/
def Within (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (F : List (Nat × Nat)) : Prop :=
  ∀ x a, (x, a) ∈ F → den μ cd L env g x < (aden μ cd L env g a).length

theorem within_nil {cd : Call} {L : Loops} {env : Env} {g : List Node} : Within μ cd L env g [] :=
  fun _ _ h => by cases h

theorem givenIn_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) :
    ∀ (F : List (Nat × Nat)) {x a : Nat}, Within μ cd L env g F → givenIn c F x a = true →
      den μ cd L env g x < (aden μ cd L env g a).length
  | [], _, _, _, h => by simp [givenIn] at h
  | (x', a') :: F, x, a, hF, h => by
      simp only [givenIn, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨h1, h2⟩ | h
      · have e : x' = x := Nat.eq_of_beq_eq_true h1
        subst e
        rw [← sameLen_sound hc h2]
        exact hF x' a' List.mem_cons_self
      · exact givenIn_sound hc F (fun y b hm => hF y b (List.mem_cons_of_mem _ hm)) h

/-- A store at an entry's address, its index inside: the region holds the
    array the witness names, and what the other writes remembered say
    still holds. -/
theorem store_at {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {ws : List Seg} {mem : Nat → Nat} (hm : MemOk μ cd L env g ws mem) (hr : RegsOk μ cd L env g ws mem)
    {j lo a' x y r : Nat} (hra : regionAt j ws 0 = some (lo, .arr a')) (hset : setIs c r none a' x y = true)
    (hx : den μ cd L env g x < (aden μ cd L env g a').length)
    {vo vv : Nat} (ho : TagOk μ cd L env g (.entry j x) vo) (hvv : vv = den μ cd L env g y) (hvW : vv < W) :
    MemOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws) (storeWord mem vo vv) ∧
      RegsOk μ cd L env g (⟨.region j lo, 0, .arr r, 0⟩ :: ws) (storeWord mem vo vv) := by
  obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem j ws 0 lo _ hra
  have hfit := hr.fit w0 j lo hw0 hw0p
  have hlo := hfit.lo_le
  have hlo32 := hfit.lo32
  have hfits := hfit.fitsW
  obtain ⟨hcap, hent⟩ := hr.holds j lo _ hra a' rfl
  have hset' := setIs_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hset
  rw [ite_eq_left (by simp [passes, hx])] at hset'
  have hov : vo = env.base j + 32 * den μ cd L env g x := by
    have h1 : vo = (env.base j + 32 * den μ cd L env g x) % W := ho
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  subst hov
  refine region_stored hm hr hfit (fun k hk => by rw [storeWord_out _ _ _ (Or.inl (by omega))])
    (fun k _ hk => storeWord_out _ _ _ (by omega)) ?_ (fun i hi => ?_)
  · rw [hset', setAt_length]
    exact hcap
  · rw [hset']
    by_cases hix : i = den μ cd L env g x
    · subst hix
      rw [loadWord_store_same, Nat.mod_eq_of_lt hvW, nth_setAt_same _ _ _ hx, hvv]
    · rw [nth_setAt_other _ _ _ _ hix, ← hent i hi]
      exact loadWord_congr (fun b hb => storeWord_out _ _ _ (by omega))

/-- A read or a write with no test: the machine takes the same step, and
    the state with regions still describes it. -/
theorem farr_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {F : List (Nat × Nat)} (hF : Within μ cd L env g F)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (hr : RegsOk μ cd L env g s.mem m.mem) (h : farr μ c F i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ AState μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm hr
  cases i with
  | mload =>
    simp only [farr] at h
    split at h
    · rename_i j x t r w1
      split at h
      · rename_i lo a1 a2 x2 hra hn
        split at h
        · rename_i hh
          cases h
          obtain ⟨vo, sl, rfl, ho, ht⟩ := rel_cons hs
          obtain ⟨ha2, hx2, hlt1, hlt2, hgiv⟩ := hh
          subst ha2 hx2
          obtain ⟨w0, hw0, hw0p, _⟩ := regionAt_mem j mt 0 lo _ hra
          have hfits := (hr.fit w0 j lo hw0 hw0p).fitsW
          obtain ⟨hcap, hent⟩ := hr.holds _ _ _ hra _ rfl
          have hx := givenIn_sound hc F hF hgiv
          refine ⟨_, rfl, ⟨rfl, ⟨⟨?_, loadWord_lt _ _⟩, ht⟩, hm⟩, hr⟩
          have h1 : vo = (env.base j + 32 * den μ cd L env g x2) % W := ho
          rw [den_aget μ cd L env g (ctx_node hc hn) hlt1 hlt2, h1, Nat.mod_eq_of_lt (by omega)]
          exact hent _ (by omega)
        · cases h
      · cases h
    · cases h
  | mstore =>
    simp only [farr] at h
    split at h
    · split at h
      · rename_i hra
        split at h
        · rename_i hh
          cases h
          obtain ⟨vo, vv, sl, rfl, ho, hv, ht⟩ := rel_cons2 hs
          obtain ⟨hex, hset, hgiv⟩ := hh
          obtain ⟨hvv, hvW⟩ := exactIs_sound hc hv hex
          obtain ⟨hm', hr'⟩ := store_at hc hm hr hra hset (givenIn_sound hc F hF hgiv) ho hvv hvW
          exact ⟨_, rfl, ⟨rfl, ht, hm'⟩, hr'⟩
        · cases h
      · cases h
    · cases h
  | _ => simp [farr] at h

theorem fstep_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {F : List (Nat × Nat)} (hF : Within μ cd L env g F)
    {s s' : CState} {w w' : List Nat} {m : Machine} (hs : AState μ cd L env g s m)
    (h : fstep μ c F s w = .next s' w') : ∃ m', step cd c.code m = .next m' ∧ AState μ cd L env g s' m' := by
  cases has : astep μ c s w with
  | next s1 w1 =>
    simp only [fstep, has] at h
    obtain ⟨rfl, rfl⟩ := CStep.next.inj h
    exact astep_next hc hs has
  | done => simp [fstep, has] at h
  | fail =>
    simp only [fstep, has] at h
    split at h
    · rename_i i len hi
      split at h
      · rename_i s1 w1 hfarr
        cases h
        obtain ⟨m', hm', hok⟩ := farr_next hc hF hs.1.2.1 hs.1.2.2 hs.2 hfarr
        refine ⟨m', ?_, hok⟩
        unfold step
        rw [hs.1.1, instr_decode hc hi]
        exact hm'
      · cases h
    · cases h

theorem frun_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {F : List (Nat × Nat)} (hF : Within μ cd L env g F)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {b : CState}
    (k : ∀ m', AState μ cd L env g b m' → Q m') :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      AState μ cd L env g s m → frun μ c F n s w = .at b → Q m
  | 0, s, _, m, hs, h => by
      simp only [frun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h => by
      simp only [frun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := fstep_next hc hF hs hstep
        exact hQ m m' hm' (frun_to hc hF hQ k n s' w' m' hs' h)
      · cases h
      · cases h

/-- SEGMENT, given indexes inside their arrays. -/
theorem fseg_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {F : List (Nat × Nat)}
    {n : Nat} {a b : CState} {w : List Nat} (h : fsegOk μ c F n a b w = true)
    (hF : Within μ cd L env g F) {m : Machine} (hm : AState μ cd L env g a m)
    (k : ∀ m', AState μ cd L env g b m' → Q m') : Q m := by
  unfold fsegOk at h
  split at h
  · rename_i s hrun
    have : s = b := by simpa using h
    subst this
    exact frun_to hc hF hQ k n a w m hm hrun
  · cases h

/-! ### Sums of quantities -/

/-- What a bound is about: a node's word, a number, how many entries an
    array node has, or a value the view around a body fixes. -/
inductive Qty where
  | node (x : Nat)
  | lit (k : Nat)
  | len (a : Nat)
  | ghost (i : Nat)

def Qty.same : Qty → Qty → Bool
  | .node x, .node y => Nat.beq x y
  | .lit x, .lit y => Nat.beq x y
  | .len x, .len y => Nat.beq x y
  | .ghost x, .ghost y => Nat.beq x y
  | _, _ => false

theorem Qty.same_eq : ∀ {p q : Qty}, p.same q = true → p = q
  | .node _, .node _, h => congrArg Qty.node (Nat.eq_of_beq_eq_true h)
  | .lit _, .lit _, h => congrArg Qty.lit (Nat.eq_of_beq_eq_true h)
  | .len _, .len _, h => congrArg Qty.len (Nat.eq_of_beq_eq_true h)
  | .ghost _, .ghost _, h => congrArg Qty.ghost (Nat.eq_of_beq_eq_true h)
  | .node _, .lit _, h | .node _, .len _, h | .node _, .ghost _, h
  | .lit _, .node _, h | .lit _, .len _, h | .lit _, .ghost _, h
  | .len _, .node _, h | .len _, .lit _, h | .len _, .ghost _, h
  | .ghost _, .node _, h | .ghost _, .lit _, h | .ghost _, .len _, h => by cases h

/-- Quantities, each times a number, added. -/
def sumVal (v : Qty → Nat) : List (Qty × Nat) → Nat
  | [] => 0
  | (q, a) :: ts => a * v q + sumVal v ts

theorem sumVal_append (v : Qty → Nat) : ∀ (s t : List (Qty × Nat)),
    sumVal v (s ++ t) = sumVal v s + sumVal v t
  | [], t => by simp [sumVal]
  | (q, a) :: s, t => by
      simp only [List.cons_append, sumVal, sumVal_append v s t]
      omega

def scaleTs (n : Nat) : List (Qty × Nat) → List (Qty × Nat)
  | [] => []
  | (q, a) :: ts => (q, n * a) :: scaleTs n ts

theorem sumVal_scale (v : Qty → Nat) (n : Nat) : ∀ (ts : List (Qty × Nat)),
    sumVal v (scaleTs n ts) = n * sumVal v ts
  | [] => by simp [scaleTs, sumVal]
  | (q, a) :: ts => by
      simp only [scaleTs, sumVal, sumVal_scale v n ts, Nat.mul_add, Nat.mul_assoc]

/-- `a` of quantity `q` taken out of a sum that has as much of it. -/
def takeQ (q : Qty) : List (Qty × Nat) → Nat → Option (List (Qty × Nat))
  | [], a => cond (Nat.beq a 0) (some []) none
  | (p, b) :: ts, a =>
    cond (p.same q)
      (cond (Nat.ble a b) (some ((p, b - a) :: ts)) (takeQ q ts (a - b)))
      (match takeQ q ts a with
        | some ts' => some ((p, b) :: ts')
        | none => none)

theorem takeQ_val (v : Qty → Nat) (q : Qty) : ∀ (ts : List (Qty × Nat)) (a : Nat) (ts' : List (Qty × Nat)),
    takeQ q ts a = some ts' → sumVal v ts = a * v q + sumVal v ts'
  | [], a, ts', h => by
      simp only [takeQ] at h
      cases ha : Nat.beq a 0 with
      | true =>
        rw [ha] at h
        cases h
        have : a = 0 := Nat.eq_of_beq_eq_true ha
        subst this
        simp [sumVal]
      | false => rw [ha] at h; cases h
  | (p, b) :: ts, a, ts', h => by
      simp only [takeQ] at h
      cases hs : p.same q with
      | true =>
        rw [hs] at h
        have e : p = q := Qty.same_eq hs
        subst e
        cases hle : Nat.ble a b with
        | true =>
          rw [hle] at h
          cases h
          have hab : a ≤ b := Nat.le_of_ble_eq_true hle
          have e : b * v p = a * v p + (b - a) * v p := by
            rw [← Nat.add_mul]
            congr 1
            omega
          simp only [sumVal]
          omega
        | false =>
          rw [hle] at h
          have hab : ¬ a ≤ b := fun hh => by
            rw [Nat.ble_eq_true_of_le hh] at hle
            cases hle
          have ih := takeQ_val v p ts (a - b) ts' h
          have e : a * v p = b * v p + (a - b) * v p := by
            rw [← Nat.add_mul]
            congr 1
            omega
          simp only [sumVal]
          omega
      | false =>
        rw [hs] at h
        cases ht : takeQ q ts a with
        | none => rw [ht] at h; cases h
        | some t1 =>
          rw [ht] at h
          cases h
          have ih := takeQ_val v q ts a t1 ht
          simp only [sumVal]
          omega

/-- Sum `l` is at most sum `r`, quantity by quantity. -/
def coversTs : List (Qty × Nat) → List (Qty × Nat) → Bool
  | [], _ => true
  | (q, a) :: l, r =>
    match takeQ q r a with
    | some r' => coversTs l r'
    | none => false

theorem coversTs_le (v : Qty → Nat) : ∀ (l r : List (Qty × Nat)), coversTs l r = true →
    sumVal v l ≤ sumVal v r
  | [], _, _ => by simp [sumVal]
  | (q, a) :: l, r, h => by
      simp only [coversTs] at h
      cases ht : takeQ q r a with
      | none => rw [ht] at h; cases h
      | some r' =>
        rw [ht] at h
        have h1 := takeQ_val v q r a r' ht
        have h2 := coversTs_le v l r' h
        simp only [sumVal]
        omega

/-- A sum of quantities and a number. -/
structure Side where
  ts : List (Qty × Nat)
  k : Nat

def Side.val (v : Qty → Nat) (f : Side) : Nat := sumVal v f.ts + f.k

/-- A quantity alone. -/
abbrev Side.one (q : Qty) : Side := ⟨[(q, 1)], 0⟩

/-- A number alone. -/
abbrev Side.num (k : Nat) : Side := ⟨[], k⟩

theorem Side.one_val (v : Qty → Nat) (q : Qty) : (Side.one q).val v = v q := by
  simp [Side.val, sumVal]

theorem Side.num_val (v : Qty → Nat) (k : Nat) : (Side.num k).val v = k := by
  simp [Side.val, sumVal]

/-- What is known: one sum at most another, or a node zero or not. -/
inductive Bound where
  | le (l r : Side)
  | sign (x : Nat) (nz : Bool)

/-- To `l` the right sides of the bounds `uses` names, each times its
    number, and to `r` their left sides. -/
def addUses (known : List Bound) : List (Nat × Nat) → Side → Side → Option (Side × Side)
  | [], l, r => some (l, r)
  | (i, n) :: us, l, r =>
    match nth? known i with
    | some (.le hl hr) =>
      addUses known us ⟨scaleTs n hr.ts ++ l.ts, n * hr.k + l.k⟩ ⟨scaleTs n hl.ts ++ r.ts, n * hl.k + r.k⟩
    | _ => none

/-- `l ≤ r` is the bounds `uses` names added, each times its number, and
    something that is at most 0. -/
def follows (known : List Bound) (uses : List (Nat × Nat)) (l r : Side) : Bool :=
  match addUses known uses l r with
  | some (l', r') => coversTs l'.ts r'.ts && Nat.ble l'.k r'.k
  | none => false

theorem nth?_in {α : Type} : ∀ (l : List α) (i : Nat) (a : α), nth? l i = some a → a ∈ l
  | [], _, _, h => by simp [nth?] at h
  | b :: _, 0, a, h => by
      have : b = a := by simpa [nth?] using h
      subst this
      exact List.mem_cons_self
  | _ :: l, i + 1, a, h => by
      have h' : nth? l i = some a := by simpa [nth?] using h
      exact List.mem_cons_of_mem _ (nth?_in l i a h')

theorem addUses_val (v : Qty → Nat) (known : List Bound)
    (hk : ∀ l r, Bound.le l r ∈ known → l.val v ≤ r.val v) :
    ∀ (uses : List (Nat × Nat)) (l r l' r' : Side), addUses known uses l r = some (l', r') →
      ∃ S, l'.val v = l.val v + S ∧ r'.val v ≤ r.val v + S
  | [], l, r, l', r', h => by
      simp only [addUses] at h
      cases h
      exact ⟨0, rfl, Nat.le_refl _⟩
  | (i, n) :: us, l, r, l', r', h => by
      simp only [addUses] at h
      split at h
      · rename_i hl hr hn
        obtain ⟨S, h1, h2⟩ := addUses_val v known hk us _ _ l' r' h
        have hle := hk hl hr (nth?_in known i _ hn)
        have hmul := Nat.mul_le_mul_left n hle
        simp only [Side.val, sumVal_append, sumVal_scale] at h1 h2 hle hmul ⊢
        rw [Nat.mul_add] at hmul
        rw [Nat.mul_add] at hmul
        exact ⟨n * sumVal v hr.ts + n * hr.k + S, by omega, by omega⟩
      · cases h

theorem follows_le (v : Qty → Nat) (known : List Bound)
    (hk : ∀ l r, Bound.le l r ∈ known → l.val v ≤ r.val v) {uses : List (Nat × Nat)} {l r : Side}
    (h : follows known uses l r = true) : l.val v ≤ r.val v := by
  unfold follows at h
  split at h
  · rename_i l' r' ha
    simp only [Bool.and_eq_true] at h
    obtain ⟨S, h1, h2⟩ := addUses_val v known hk uses l r l' r' ha
    have h3 := coversTs_le v _ _ h.1
    have h4 : l'.k ≤ r'.k := Nat.le_of_ble_eq_true h.2
    simp only [Side.val] at h1 h2 ⊢
    omega
  · cases h

/-! ### What a bound says, and where bounds come from -/

/-- What a quantity is in a view; `ρ` gives the values fixed around it. -/
def Qty.val (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (ρ : Nat → Nat) : Qty → Nat
  | .node x => den μ cd L env g x
  | .lit k => k
  | .len a => (aden μ cd L env g a).length
  | .ghost i => ρ i

def Bound.Holds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (ρ : Nat → Nat) : Bound → Prop
  | .le l r => l.val (Qty.val μ cd L env g ρ) ≤ r.val (Qty.val μ cd L env g ρ)
  | .sign x nz => Chosen (den μ cd L env g x) nz

/-- Every bound of a list holds. -/
def BoundsHold (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (ρ : Nat → Nat) (bs : List Bound) : Prop :=
  ∀ b, b ∈ bs → b.Holds μ cd L env g ρ

theorem bounds_nil {cd : Call} {L : Loops} {env : Env} {g : List Node} {ρ : Nat → Nat} : BoundsHold μ cd L env g ρ [] :=
  fun _ h => by cases h

theorem bounds_append {cd : Call} {L : Loops} {env : Env} {g : List Node} {ρ : Nat → Nat} {as bs : List Bound}
    (ha : BoundsHold μ cd L env g ρ as) (hb : BoundsHold μ cd L env g ρ bs) : BoundsHold μ cd L env g ρ (as ++ bs) :=
  fun b h => (List.mem_append.mp h).elim (ha b) (hb b)

theorem BoundsHold.le {cd : Call} {L : Loops} {env : Env} {g : List Node} {ρ : Nat → Nat} {bs : List Bound}
    (h : BoundsHold μ cd L env g ρ bs) :
    ∀ l r, Bound.le l r ∈ bs → l.val (Qty.val μ cd L env g ρ) ≤ r.val (Qty.val μ cd L env g ρ) :=
  fun l r hm => h (.le l r) hm

/-- Where a bound comes from. A number after `known` is the place of a
    bound already there; `uses` are places of bounds with the number
    each is taken times (`follows`). -/
def fixedValue (c : Ctx) : Nat → Nat → Option Nat
  | 0, _ => none
  | d+1, x =>
    match c.node x with
    | some (.num k) => some k
    | some (.alen a) =>
      match c.node (aroot c (a+1) a) with
      | some (.anew n z) =>
        if a < x ∧ n < aroot c (a+1) a ∧ z < aroot c (a+1) a then
          (fixedValue c d n).map (· % W)
        else none
      | _ => none
    | some (.op .mul [a,b]) =>
      if a < x ∧ b < x then
        (fixedValue c d a).bind fun u => (fixedValue c d b).map fun v => u * v % W
      else none
    | _ => none

theorem fixedValue_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) (d x : Nat) {k : Nat} (h : fixedValue c d x = some k) :
    den μ cd L env g x = k := by
  induction d generalizing x k with
  | zero => cases h
  | succ d ih =>
    rw [fixedValue] at h
    split at h
    · rename_i n hn
      cases h
      exact den_num μ cd L env g (ctx_node hc hn)
    · rename_i a ha
      split at h
      · rename_i n z hn
        split at h
        · rename_i hh
          obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
          have e := aroot_len (μ := μ) (cd := cd) (L := L) (env := env) hc (a+1) a
          rw [aden_anew μ cd L env g (ctx_node hc hn) hh.2.1 hh.2.2, List.length_replicate, ih n hv] at e
          rw [den_alen μ cd L env g (ctx_node hc ha) hh.1, e]
        · cases h
      · cases h
    · rename_i a b hn
      split at h
      · rename_i hh
        obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
        rw [den_op μ cd L env g (ctx_node hc hn) (⟨hh.1,hh.2,trivial⟩ : allBelow x [a,b])]
        simp only [List.map, Op.eval, ih a hu, ih b hv]
      · cases h
    · cases h

inductive Why where
  /-- A node the path's tests settle (`signOf`, with its fuel). -/
  | known (x fuel : Nat)
  /-- The node an ISZERO is of, the other way. -/
  | flip (i : Nat)
  /-- A side of an OR that is zero: zero. -/
  | neither (i : Nat) (first : Bool)
  /-- An LT: `a + 1 ≤ b` where it is not zero, `b ≤ a` where it is. -/
  | below (i : Nat)
  /-- A size reduced to a word never exceeds the true length. -/
  | size (x : Nat)
  /-- ALen is a word even when no static length is known. -/
  | sizeWord (x : Nat)
  /-- Recover the other inequality only with evidence that the size fits. -/
  | sizeDown (x : Nat) (word : List (Nat × Nat))
  | fixed (x : Nat) (up : Bool)
  /-- The two directions of a successful EQ. -/
  | same (i : Nat) (forward : Bool)
  /-- A failed EQ strengthens a previously proved weak inequality. -/
  | strict (i : Nat) (uses : List (Nat × Nat))
  /-- A number: at most it, or at least. -/
  | num (x : Nat) (up : Bool)
  /-- The turns left, in a turn: at least 1. -/
  | turns (x : Nat)
  /-- `a - b` where `b ≤ a`: with `b`, at most `a`. -/
  | subUp (x : Nat) (uses : List (Nat × Nat))
  /-- The same where `a` is a word: with `b`, at least `a`. -/
  | subDown (x : Nat) (uses word : List (Nat × Nat))
  /-- `a + b`, at most the two added. -/
  | addUp (x : Nat)
  /-- The same where the two added are a word: at least them. -/
  | addDown (x : Nat) (word : List (Nat × Nat))
  /-- A number times `b`, at most that. -/
  | shlUp (x : Nat)
  /-- A variable left shift with an independently proved ceiling. -/
  | shlBound (x k : Nat) (uses : List (Nat × Nat))
  | mulUp (x : Nat)
  /-- A right-hand literal bounds MUL above even when the product wraps. -/
  | mulRight (x : Nat)
  /-- A literal product proved to fit in a word also bounds MUL below. -/
  | mulDown (x : Nat) (word : List (Nat × Nat))
  /-- `a` shifted right by a number `k`: times `2^k`, at most `a`. -/
  | shrUp (x : Nat)
  /-- Clearing the low bits only decreases a word. -/
  | shrShlLe (x s y a : Nat)
  /-- The next aligned boundary can equal the exclusive upper bound. -/
  | alignedStepUp (x s y a d one k : Nat) (shift input : List (Nat × Nat))
  /-- A positive right shift removes at least one bit. -/
  | shrBound (x s a k : Nat) (shift input : List (Nat × Nat))
  /-- The number of entries present in a literal array. -/
  | literal (a : Nat)
  /-- Either constant operand bounds the result of AND. -/
  | mask (x m : Nat)
  /-- Either operand bounds AND, even when both vary. -/
  | maskVar (x m : Nat)
  /-- Unsigned division never increases the dividend, even at zero. -/
  | divUp (x : Nat)
  /-- An array made with node `n` entries: its length at most `n`, or at
      least. -/
  | made (a : Nat) (up : Bool)
  /-- An array as long as another. -/
  | long (a b : Nat)
  /-- A choice whose test is settled, bound `i`: at most the side it
      is, or at least. -/
  | pick (i x : Nat) (up : Bool)

/-- The bound `y` gives, from the bounds `known`. -/
def derive (c : Ctx) (K : List (Nat × Bool)) (ctr : Option Nat) (known : List Bound) : Why → Option Bound
  | .known x fuel =>
    (match signOf c K fuel x with
      | some b => some (.sign x b)
      | none => none)
  | .flip i =>
    (match nth? known i with
      | some (.sign n b) =>
        (match c.node n with
          | some (.op .iszero [m]) => if m < n then some (.sign m (!b)) else none
          | _ => none)
      | _ => none)
  | .neither i first =>
    (match nth? known i with
      | some (.sign n false) =>
        (match c.node n with
          | some (.op .or [a, b]) => if a < n ∧ b < n then some (.sign (cond first a b) false) else none
          | _ => none)
      | _ => none)
  | .below i =>
    (match nth? known i with
      | some (.sign n nz) =>
        (match c.node n with
          | some (.op .lt [a, b]) =>
            if a < n ∧ b < n then
              some (cond nz (.le ⟨[(.node a, 1)], 1⟩ (.one (.node b))) (.le (.one (.node b)) (.one (.node a))))
            else none
          | _ => none)
      | _ => none)
  | .fixed x up =>
    (fixedValue c 4 x).map fun k => cond up (.le (.one (.node x)) (.num k)) (.le (.num k) (.one (.node x)))
  | .size x =>
    (match c.node x with
      | some (.alen a) => if a < x then some (.le (.one (.node x)) (.one (.len a))) else none
      | _ => none)
  | .sizeDown x word =>
    (match c.node x with
      | some (.alen a) =>
        if a < x ∧ follows known word ⟨[(.len a, 1)], 1⟩ (.num W) = true then
          some (.le (.one (.len a)) (.one (.node x)))
        else none
      | _ => none)
  | .sizeWord x =>
    (match c.node x with
      | some (.alen a) => if a < x then some (.le ⟨[(.node x, 1)], 1⟩ (.num W)) else none
      | _ => none)
  | .same i forward =>
    (match nth? known i with
      | some (.sign n true) =>
        (match c.node n with
          | some (.op .eq [a,b]) =>
            if a < n ∧ b < n then
              some (cond forward (.le (.one (.node a)) (.one (.node b))) (.le (.one (.node b)) (.one (.node a))))
            else none
          | _ => none)
      | _ => none)
  | .strict i uses =>
    (match nth? known i with
      | some (.sign n false) =>
        (match c.node n with
          | some (.op .eq [a,b]) =>
            if a < n ∧ b < n ∧ follows known uses (.one (.node a)) (.one (.node b)) = true then
              some (.le ⟨[(.node a, 1)], 1⟩ (.one (.node b)))
            else none
          | _ => none)
      | _ => none)
  | .num x up =>
    (match c.node x with
      | some (.num k) => some (cond up (.le (.one (.node x)) (.num k)) (.le (.num k) (.one (.node x))))
      | _ => none)
  | .turns x =>
    (match ctr, c.node x with
      | some sz, some (.wvar j) => if j = sz then some (.le (.num 1) (.one (.node x))) else none
      | _, _ => none)
  | .subUp x uses =>
    (match c.node x with
      | some (.op .sub [a, b]) =>
        if a < x ∧ b < x ∧ follows known uses (.one (.node b)) (.one (.node a)) = true then
          some (.le ⟨[(.node x, 1), (.node b, 1)], 0⟩ (.one (.node a)))
        else none
      | _ => none)
  | .subDown x uses word =>
    (match c.node x with
      | some (.op .sub [a, b]) =>
        if a < x ∧ b < x ∧ follows known uses (.one (.node b)) (.one (.node a)) = true ∧
            follows known word ⟨[(.node a, 1)], 1⟩ (.num W) = true then
          some (.le (.one (.node a)) ⟨[(.node x, 1), (.node b, 1)], 0⟩)
        else none
      | _ => none)
  | .addUp x =>
    (match c.node x with
      | some (.op .add [a, b]) =>
        if a < x ∧ b < x then some (.le (.one (.node x)) ⟨[(.node a, 1), (.node b, 1)], 0⟩) else none
      | _ => none)
  | .addDown x word =>
    (match c.node x with
      | some (.op .add [a, b]) =>
        if a < x ∧ b < x ∧ follows known word ⟨[(.node a, 1), (.node b, 1)], 1⟩ (.num W) = true then
          some (.le ⟨[(.node a, 1), (.node b, 1)], 0⟩ (.one (.node x)))
        else none
      | _ => none)
  | .shlBound x k uses =>
    match c.node x with
    | some (.op .shl [s, a]) =>
      if s < x ∧ a < x ∧ k < 60 ∧ follows known uses (.one (.node s)) (.num k) = true then
        some (.le (.one (.node x)) ⟨[(.node a, 2^k)], 0⟩)
      else none
    | _ => none
  | .shlUp x =>
    match c.node x with
    | some (.op .shl [s, a]) =>
      match c.node s with
      | some (.num k) =>
        if s < x ∧ a < x ∧ k < 60 then some (.le (.one (.node x)) ⟨[(.node a, 2^k)], 0⟩) else none
      | _ => none
    | _ => none
  | .mulUp x =>
    (match c.node x with
      | some (.op .mul [a, b]) =>
        (match c.node a with
          | some (.num k) => if a < x ∧ b < x then some (.le (.one (.node x)) ⟨[(.node b, k)], 0⟩) else none
          | _ => none)
      | _ => none)
  | .mulRight x =>
    (match c.node x with
      | some (.op .mul [a, b]) =>
        (match c.node b with
          | some (.num k) => if a < x ∧ b < x then some (.le (.one (.node x)) ⟨[(.node a, k)], 0⟩) else none
          | _ => none)
      | _ => none)
  | .mulDown x word =>
    match c.node x with
    | some (.op .mul [a, b]) =>
      match c.node a with
      | some (.num k) =>
        if a < x ∧ b < x ∧ follows known word ⟨[(.node b, k)], 1⟩ (.num W) = true then
          some (.le ⟨[(.node b, k)], 0⟩ (.one (.node x)))
        else none
      | _ => none
    | _ => none
  | .shrShlLe x s y a =>
    if c.node x = some (.op .shl [s,y]) ∧ c.node y = some (.op .shr [s,a]) ∧
        y < x ∧ s < y ∧ a < y then
      some (.le (.one (.node x)) (.one (.node a)))
    else none
  | .alignedStepUp x s y a d one k shift input =>
    if c.node x = some (.op .shl [s,y]) ∧ c.node y = some (.op .shr [s,a]) ∧
        c.node d = some (.op .shl [s,one]) ∧ c.node one = some (.num 1) ∧
        y < x ∧ s < y ∧ a < y ∧ s < d ∧ one < d ∧ k < 60 ∧
        follows known shift (.one (.node s)) (.num k) = true ∧
        follows known input ⟨[(.node a,1)],1⟩ (.num (2^k)) = true then
      some (.le ⟨[(.node x,1),(.node d,1)],0⟩ (.num (2^k)))
    else none
  | .shrBound x s a k shift input =>
    if c.node x = some (.op .shr [s,a]) ∧ s < x ∧ a < x ∧ k < 60 ∧
        follows known shift (.num 1) (.one (.node s)) = true ∧
        follows known input ⟨[(.node a,1)],1⟩ (.num (2^(k+1))) = true then
      some (.le (.one (.node x)) (.num (2^k - 1)))
    else none
  | .shrUp x =>
    (match c.node x with
      | some (.op .shr [s, a]) =>
        (match c.node s with
          | some (.num k) =>
            if s < x ∧ a < x ∧ k < 256 then some (.le ⟨[(.node x, 2 ^ k)], 0⟩ (.one (.node a))) else none
          | _ => none)
      | _ => none)
  | .literal a =>
    match c.node a with
    | some (.alit xs) => some (.le (.num xs.length) (.one (.len a)))
    | _ => none
  | .maskVar x m =>
    match c.node x with
    | some (.op .and [a,b]) =>
      if a < x ∧ b < x ∧ (m = a ∨ m = b) then some (.le (.one (.node x)) (.one (.node m))) else none
    | _ => none
  | .divUp x =>
    match c.node x with
    | some (.op .div [a,b]) =>
      if a < x ∧ b < x then some (.le (.one (.node x)) (.one (.node a))) else none
    | _ => none
  | .mask x m =>
    match c.node x, c.node m with
    | some (.op .and [a,b]), some (.num k) =>
      if a < x ∧ b < x ∧ (m = a ∨ m = b) then some (.le (.one (.node x)) (.num k)) else none
    | _, _ => none
  | .made a up =>
    (match c.node (aroot c (a + 1) a) with
      | some (.anew n v) =>
        if n < aroot c (a + 1) a ∧ v < aroot c (a + 1) a then
          some (cond up (.le (.one (.len a)) (.one (.node n))) (.le (.one (.node n)) (.one (.len a))))
        else none
      | _ => none)
  | .long a b => if sameLen c a b = true then some (.le (.one (.len a)) (.one (.len b))) else none
  | .pick i x up =>
    (match nth? known i, c.node x with
      | some (.sign t nz), some (.ite t' a b) =>
        if t' = t ∧ t < x ∧ a < x ∧ b < x then
          some (cond up (.le (.one (.node x)) (.one (.node (cond nz a b))))
            (.le (.one (.node (cond nz a b))) (.one (.node x))))
        else none
      | _, _ => none)

/-- The bounds `hyps` and those `whys` give, one after another. -/
def owes (c : Ctx) (K : List (Nat × Bool)) (ctr : Option Nat) : List Bound → List Why → Option (List Bound)
  | known, [] => some known
  | known, y :: ys =>
    match derive c K ctr known y with
    | some b => owes c K ctr (known ++ [b]) ys
    | none => none

local macro "bsimp" : tactic =>
  `(tactic| simp only [Bound.Holds, Side.val, sumVal, Qty.val, Nat.one_mul, Nat.add_zero, Nat.zero_add])

local macro "bsimp_at" h:ident : tactic =>
  `(tactic| simp only [Side.val, sumVal, Qty.val, Nat.one_mul, Nat.add_zero, Nat.zero_add] at $h:ident)

theorem alignedStepUp {a s k : Nat} (hs : s ≤ k) (ha : a < 2^k) :
    (a / 2^s * 2^s) % W + (2^s) % W ≤ 2^k := by
  have eq : 2^(k-s) * 2^s = 2^k := by rw [← Nat.pow_add, Nat.sub_add_cancel hs]
  have lt : a / 2^s < 2^(k-s) := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by rw [eq]; exact ha)
  have h := Nat.mul_le_mul_right (2^s) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul, eq] at h
  exact Nat.le_trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)) h

/-- A bound `derive` gives holds where those it is given hold, the path's
    tests are as it says and the counter, if there is one, is not 0. -/
theorem derive_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {K : List (Nat × Bool)} {ctr : Option Nat} {ρ : Nat → Nat} (hK : Known μ cd L env g K)
    (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz) {known : List Bound} (hH : BoundsHold μ cd L env g ρ known)
    {y : Why} {b : Bound} (h : derive c K ctr known y = some b) : b.Holds μ cd L env g ρ := by
  have hle := BoundsHold.le hH
  cases y with
  | known x fuel =>
    simp only [derive] at h
    split at h
    · rename_i b' hk
      cases h
      exact signOf_sound hc hK fuel x hk
    · cases h
  | flip i =>
    simp only [derive] at h
    split at h
    · rename_i n b' hn
      have hs : Chosen (den μ cd L env g n) b' := hH _ (nth?_in known i _ hn)
      split at h
      · rename_i m hnode
        split at h
        · rename_i hlt
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hlt, trivial⟩ : allBelow n [m])
          simp only [List.map, Op.eval] at e
          cases b' with
          | true =>
            have h1 : den μ cd L env g n ≠ 0 := hs
            show den μ cd L env g m = 0
            by_cases hz : den μ cd L env g m = 0
            · exact hz
            · rw [e, ite_eq_right hz] at h1
              exact absurd rfl h1
          | false =>
            have h1 : den μ cd L env g n = 0 := hs
            show den μ cd L env g m ≠ 0
            intro hz
            rw [e, ite_eq_left hz] at h1
            cases h1
        · cases h
      · cases h
    · cases h
  | neither i first =>
    simp only [derive] at h
    split at h
    · rename_i n hn
      have hs : den μ cd L env g n = 0 := hH _ (nth?_in known i _ hn)
      split at h
      · rename_i a b' hnode
        split at h
        · rename_i hlt
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hlt.1, hlt.2, trivial⟩ : allBelow n [a, b'])
          simp only [List.map, Op.eval] at e
          rw [e] at hs
          have h2 := Nat.or_eq_zero_iff.mp hs
          cases first with
          | true => exact h2.1
          | false => exact h2.2
        · cases h
      · cases h
    · cases h
  | below i =>
    simp only [derive] at h
    split at h
    · rename_i n nz hn
      have hs : Chosen (den μ cd L env g n) nz := hH _ (nth?_in known i _ hn)
      split at h
      · rename_i a b' hnode
        split at h
        · rename_i hlt
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hlt.1, hlt.2, trivial⟩ : allBelow n [a, b'])
          simp only [List.map, Op.eval] at e
          cases nz with
          | true =>
            have h1 : den μ cd L env g n ≠ 0 := hs
            simp only [cond]
            bsimp
            by_cases hab : den μ cd L env g a < den μ cd L env g b'
            · omega
            · rw [e, ite_eq_right hab] at h1
              exact absurd rfl h1
          | false =>
            have h1 : den μ cd L env g n = 0 := hs
            simp only [cond]
            bsimp
            by_cases hab : den μ cd L env g a < den μ cd L env g b'
            · rw [e, ite_eq_left hab] at h1
              cases h1
            · omega
        · cases h
      · cases h
    · cases h
  | fixed x up =>
    simp only [derive] at h
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
    have := fixedValue_ok (μ := μ) (cd := cd) (L := L) (env := env) hc 4 x hk
    cases up <;> simp only [cond] <;> bsimp <;> omega
  | size x =>
    simp only [derive] at h
    split at h
    · rename_i a hn
      split at h
      · rename_i ha
        cases h
        bsimp
        rw [den_alen μ cd L env g (ctx_node hc hn) ha]
        exact Nat.mod_le _ _
      · cases h
    · cases h
  | sizeDown x word =>
    simp only [derive] at h
    split at h
    · rename_i a hn
      split at h
      · rename_i ha
        cases h
        have hw := follows_le _ known hle ha.2
        bsimp_at hw
        bsimp
        rw [den_alen μ cd L env g (ctx_node hc hn) ha.1, Nat.mod_eq_of_lt hw]
        exact Nat.le_refl _
      · cases h
    · cases h
  | sizeWord x =>
    simp only [derive] at h
    split at h
    · rename_i a hn
      split at h
      · rename_i ha
        cases h
        bsimp
        rw [den_alen μ cd L env g (ctx_node hc hn) ha]
        exact Nat.mod_lt _ (Nat.two_pow_pos 256)
      · cases h
    · cases h
  | same i forward =>
    simp only [derive] at h
    split at h
    · rename_i n hn
      have hs : den μ cd L env g n ≠ 0 := hH _ (nth?_in known i _ hn)
      split at h
      · rename_i a b' hnode
        split at h
        · rename_i hh
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hh.1, hh.2, trivial⟩ : allBelow n [a,b'])
          simp only [List.map, Op.eval] at e
          rw [e] at hs
          split at hs
          · cases forward <;> simp only [cond] <;> bsimp <;> omega
          · exact absurd rfl hs
        · cases h
      · cases h
    · cases h
  | strict i uses =>
    simp only [derive] at h
    split at h
    · rename_i n hn
      have hs : den μ cd L env g n = 0 := hH _ (nth?_in known i _ hn)
      split at h
      · rename_i a b' hnode
        split at h
        · rename_i hh
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hh.1, hh.2.1, trivial⟩ : allBelow n [a,b'])
          simp only [List.map, Op.eval] at e
          have hab := follows_le _ known hle hh.2.2
          bsimp_at hab
          rw [e] at hs
          bsimp
          split at hs <;> omega
        · cases h
      · cases h
    · cases h
  | num x up =>
    simp only [derive] at h
    split at h
    · rename_i k hnode
      cases h
      have e := den_num μ cd L env g (ctx_node hc hnode)
      cases up <;> simp only [cond] <;> bsimp <;> omega
    · cases h
  | turns x =>
    simp only [derive] at h
    split at h
    · rename_i _ _ sz j hnode
      split at h
      · rename_i hj
        cases h
        have e := den_wvar μ cd L env g (ctx_node hc hnode)
        rw [hj] at e
        have := hctr sz rfl
        bsimp
        omega
      · cases h
    · cases h
  | subUp x uses =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i hh
        cases h
        obtain ⟨ha, hb, hf⟩ := hh
        have e := den_op μ cd L env g (ctx_node hc hnode) (⟨ha, hb, trivial⟩ : allBelow x [a, b'])
        simp only [List.map, Op.eval] at e
        have hba := follows_le _ known hle hf
        bsimp_at hba
        have e2 : den μ cd L env g a + W - den μ cd L env g b' = (den μ cd L env g a - den μ cd L env g b') + W := by
          omega
        rw [e2, Nat.add_mod_right] at e
        have := Nat.mod_le (den μ cd L env g a - den μ cd L env g b') W
        bsimp
        omega
      · cases h
    · cases h
  | subDown x uses word =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i hh
        cases h
        obtain ⟨ha, hb, hf, hw⟩ := hh
        have e := den_op μ cd L env g (ctx_node hc hnode) (⟨ha, hb, trivial⟩ : allBelow x [a, b'])
        simp only [List.map, Op.eval] at e
        have hba := follows_le _ known hle hf
        have haW := follows_le _ known hle hw
        bsimp_at hba
        bsimp_at haW
        have e2 : den μ cd L env g a + W - den μ cd L env g b' = (den μ cd L env g a - den μ cd L env g b') + W := by
          omega
        rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e
        bsimp
        omega
      · cases h
    · cases h
  | addUp x =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i hh
        cases h
        have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hh.1, hh.2, trivial⟩ : allBelow x [a, b'])
        simp only [List.map, Op.eval] at e
        have := Nat.mod_le (den μ cd L env g a + den μ cd L env g b') W
        bsimp
        omega
      · cases h
    · cases h
  | addDown x word =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i hh
        cases h
        obtain ⟨ha, hb, hw⟩ := hh
        have e := den_op μ cd L env g (ctx_node hc hnode) (⟨ha, hb, trivial⟩ : allBelow x [a, b'])
        simp only [List.map, Op.eval] at e
        have hW := follows_le _ known hle hw
        bsimp_at hW
        rw [Nat.mod_eq_of_lt (by omega)] at e
        bsimp
        omega
      · cases h
    · cases h
  | shlBound x k uses =>
    simp only [derive] at h
    split at h
    · rename_i s a hn
      split at h
      · rename_i hh
        cases h
        obtain ⟨hs,ha,hk,hu⟩ := hh
        have ub := follows_le _ known hle hu
        bsimp_at ub
        have e := den_op μ cd L env g (ctx_node hc hn) (⟨hs, ha, trivial⟩ : allBelow x [s, a])
        simp only [List.map, Op.eval, ite_eq_left (show den μ cd L env g s < 256 by omega)] at e
        have step := Nat.mul_le_mul_left (den μ cd L env g a)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (show den μ cd L env g s ≤ k by omega))
        have le := Nat.le_trans (Nat.mod_le _ W) step
        rw [Nat.mul_comm _ (2^k)] at le
        bsimp
        omega
      · cases h
    · cases h
  | shlUp x =>
    simp only [derive] at h
    split at h
    · rename_i s a hn
      split at h
      · rename_i k hk
        split at h
        · rename_i hh
          cases h
          have e := den_op μ cd L env g (ctx_node hc hn) (⟨hh.1, hh.2.1, trivial⟩ : allBelow x [s, a])
          simp only [List.map, Op.eval, den_num μ cd L env g (ctx_node hc hk),
            ite_eq_left (show k < 256 by omega)] at e
          have le := Nat.mod_le (den μ cd L env g a * 2 ^ k) W
          rw [Nat.mul_comm] at le e
          bsimp
          omega
        · cases h
      · cases h
    · cases h
  | mulUp x =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i k hk
        split at h
        · rename_i hh
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hh.1, hh.2, trivial⟩ : allBelow x [a, b'])
          simp only [List.map, Op.eval] at e
          rw [den_num μ cd L env g (ctx_node hc hk)] at e
          have := Nat.mod_le (k * den μ cd L env g b') W
          bsimp
          omega
        · cases h
      · cases h
    · cases h
  | mulRight x =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i k hk
        split at h
        · rename_i hh
          cases h
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hh.1, hh.2, trivial⟩ : allBelow x [a, b'])
          simp only [List.map, Op.eval] at e
          rw [den_num μ cd L env g (ctx_node hc hk)] at e
          rw [Nat.mul_comm (den μ cd L env g a) k] at e
          have := Nat.mod_le (k * den μ cd L env g a) W
          bsimp
          omega
        · cases h
      · cases h
    · cases h
  | mulDown x word =>
    simp only [derive] at h
    split at h
    · rename_i a b' hnode
      split at h
      · rename_i k hk
        split at h
        · rename_i hh
          cases h
          obtain ⟨ha, hb, hw⟩ := hh
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨ha, hb, trivial⟩ : allBelow x [a, b'])
          simp only [List.map, Op.eval, den_num μ cd L env g (ctx_node hc hk)] at e
          have hW := follows_le _ known hle hw
          bsimp_at hW
          rw [Nat.mod_eq_of_lt (by omega)] at e
          bsimp
          omega
        · cases h
      · cases h
    · cases h
  | shrShlLe x s y a =>
    simp only [derive] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨hx,hy,hyx,hs,ha⟩ := ok
      have ex := den_op μ cd L env g (ctx_node hc hx) (⟨by omega,hyx,trivial⟩ : allBelow x [s,y])
      have ey := den_op μ cd L env g (ctx_node hc hy) (⟨hs,ha,trivial⟩ : allBelow y [s,a])
      bsimp
      simp only [ex, ey, List.map, Op.eval]
      split
      · exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_mul_le_self _ _)
      · exact Nat.zero_le _
    · cases h
  | alignedStepUp x s y a d one k shift input =>
    simp only [derive] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨hx,hy,hd,ho,hyx,hs,ha,hsd,hod,hk,u,v⟩ := ok
      have ub := follows_le _ known hle u
      have ab := follows_le _ known hle v
      bsimp_at ub
      bsimp_at ab
      have ex := den_op μ cd L env g (ctx_node hc hx) (⟨by omega,hyx,trivial⟩ : allBelow x [s,y])
      have ey := den_op μ cd L env g (ctx_node hc hy) (⟨hs,ha,trivial⟩ : allBelow y [s,a])
      have ed := den_op μ cd L env g (ctx_node hc hd) (⟨hsd,hod,trivial⟩ : allBelow d [s,one])
      bsimp
      simp only [ex, ey, ed, den_num μ cd L env g (ctx_node hc ho), List.map, Op.eval,
        ite_eq_left (show den μ cd L env g s < 256 by omega), Nat.one_mul]
      exact alignedStepUp ub ab
    · cases h
  | shrBound x s a k shift input =>
    simp only [derive] at h
    split at h
    · rename_i ok
      cases h
      obtain ⟨hx,hs,ha,_,u,v⟩ := ok
      have lb := follows_le _ known hle u
      have ab := follows_le _ known hle v
      bsimp_at lb
      bsimp_at ab
      have ex := den_op μ cd L env g (ctx_node hc hx) (⟨hs,ha,trivial⟩ : allBelow x [s,a])
      bsimp
      simp only [ex, List.map, Op.eval]
      split
      · have lt : den μ cd L env g a / 2^den μ cd L env g s < 2^k := by
          apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
          rw [← Nat.pow_add]
          exact Nat.lt_of_lt_of_le ab (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left lb _))
        omega
      · exact Nat.zero_le _
    · cases h
  | shrUp x =>
    simp only [derive] at h
    split at h
    · rename_i s a hnode
      split at h
      · rename_i k hk
        split at h
        · rename_i hh
          cases h
          obtain ⟨hs, ha, hk256⟩ := hh
          have e := den_op μ cd L env g (ctx_node hc hnode) (⟨hs, ha, trivial⟩ : allBelow x [s, a])
          simp only [List.map, Op.eval] at e
          rw [den_num μ cd L env g (ctx_node hc hk), ite_eq_left hk256] at e
          have := Nat.mul_div_le (den μ cd L env g a) (2 ^ k)
          bsimp
          rw [e]
          exact this
        · cases h
      · cases h
    · cases h
  | literal a =>
    simp only [derive] at h
    split at h
    · rename_i xs hn
      cases h
      have he := aden_alit μ cd L env g (ctx_node hc hn)
      bsimp
      simp [he]
    · cases h
  | maskVar x m =>
    simp only [derive] at h
    split at h
    · rename_i a b hn
      split at h
      · rename_i hh
        cases h
        have he := den_op μ cd L env g (ctx_node hc hn) (⟨hh.1, hh.2.1, trivial⟩ : allBelow x [a,b])
        bsimp
        rw [he]
        rcases hh.2.2 with rfl | rfl
        · exact Nat.and_le_left
        · exact Nat.and_le_right
      · cases h
    · cases h
  | divUp x =>
    simp only [derive] at h
    split at h
    · rename_i a b hn
      split at h
      · rename_i hh
        cases h
        have he := den_op μ cd L env g (ctx_node hc hn) (⟨hh.1, hh.2, trivial⟩ : allBelow x [a,b])
        bsimp
        rw [he]
        simp only [List.map, Op.eval]
        split
        · exact Nat.zero_le _
        · exact Nat.div_le_self _ _
      · cases h
    · cases h
  | mask x m =>
    simp only [derive] at h
    split at h
    · rename_i a b k hn hm
      split at h
      · rename_i hh
        cases h
        have he := den_op μ cd L env g (ctx_node hc hn) (⟨hh.1, hh.2.1, trivial⟩ : allBelow x [a,b])
        simp only [List.map, Op.eval] at he
        bsimp
        rw [he, ← den_num μ cd L env g (ctx_node hc hm)]
        rcases hh.2.2 with rfl | rfl
        · exact Nat.and_le_left
        · exact Nat.and_le_right
      · cases h
    · cases h
  | made a up =>
    simp only [derive] at h
    split at h
    · rename_i n v hnode
      split at h
      · rename_i hh
        cases h
        have h2 := aroot_len (μ := μ) (cd := cd) (L := L) (env := env) hc (a + 1) a
        rw [aden_anew μ cd L env g (ctx_node hc hnode) hh.1 hh.2, List.length_replicate] at h2
        cases up <;> simp only [cond] <;> bsimp <;> omega
      · cases h
    · cases h
  | long a b' =>
    simp only [derive] at h
    split at h
    · rename_i hsl
      cases h
      have := sameLen_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hsl
      bsimp
      omega
    · cases h
  | pick i x up =>
    simp only [derive] at h
    split at h
    · rename_i t nz t' a b' hn hnode
      split at h
      · rename_i hlt
        cases h
        obtain ⟨e1, h1, h2, h3⟩ := hlt
        subst e1
        have hs : Chosen (den μ cd L env g t') nz := hH _ (nth?_in known i _ hn)
        have e := den_ite μ cd L env g (ctx_node hc hnode) h1 h2 h3
        cases nz with
        | true =>
          have hnz : den μ cd L env g t' ≠ 0 := hs
          rw [ite_eq_right hnz] at e
          cases up <;> simp only [cond] <;> bsimp <;> omega
        | false =>
          have hz : den μ cd L env g t' = 0 := hs
          rw [ite_eq_left hz] at e
          cases up <;> simp only [cond] <;> bsimp <;> omega
      · cases h
    · cases h

theorem owes_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {K : List (Nat × Bool)} {ctr : Option Nat} {ρ : Nat → Nat} (hK : Known μ cd L env g K)
    (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz) :
    ∀ (whys : List Why) (hyps known : List Bound), BoundsHold μ cd L env g ρ hyps →
      owes c K ctr hyps whys = some known → BoundsHold μ cd L env g ρ known
  | [], hyps, known, hH, h => by
      simp only [owes] at h
      cases h
      exact hH
  | y :: ys, hyps, known, hH, h => by
      simp only [owes] at h
      split at h
      · rename_i b hd
        have hb := derive_sound hc hK hctr hH hd
        exact owes_sound hc hK hctr ys _ known
          (bounds_append hH (fun b' hm => by
            have : b' = b := by simpa using hm
            rw [this]
            exact hb)) h
      · cases h

/-! ### What a segment is given, owed -/

/-- Each index of `F` is inside its array, by the bounds there are:
    `uses` names, for each, the bounds that add up to it. -/
def withinOk (c : Ctx) (K : List (Nat × Bool)) (ctr : Option Nat) (hyps : List Bound) (whys : List Why)
    (F : List (Nat × Nat)) (uses : List (List (Nat × Nat))) : Bool :=
  match owes c K ctr hyps whys with
  | some known =>
    all2 (fun (p : Nat × Nat) u => follows known u ⟨[(.node p.1, 1)], 1⟩ (.one (.len p.2))) F uses
  | none => false

theorem within_all {cd : Call} {L : Loops} {env : Env} {g : List Node} {ρ : Nat → Nat} {known : List Bound}
    (hH : BoundsHold μ cd L env g ρ known) :
    ∀ (F : List (Nat × Nat)) (uses : List (List (Nat × Nat))),
      all2 (fun (p : Nat × Nat) u => follows known u ⟨[(.node p.1, 1)], 1⟩ (.one (.len p.2))) F uses = true →
      Within μ cd L env g F
  | [], _, _ => within_nil
  | _ :: _, [], h => by simp [all2] at h
  | (x, a) :: F, u :: us, h => by
      simp only [all2, Bool.and_eq_true] at h
      have h1 := follows_le _ known (BoundsHold.le hH) h.1
      bsimp_at h1
      intro y b hm
      rcases List.mem_cons.mp hm with e | hm'
      · cases e
        omega
      · exact within_all hH F us h.2 y b hm'

/-- GIVEN. What a segment is given holds where the bounds it is owed
    from do. -/
theorem within_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {K : List (Nat × Bool)} {ctr : Option Nat} {ρ : Nat → Nat} {hyps : List Bound} {whys : List Why}
    {F : List (Nat × Nat)} {uses : List (List (Nat × Nat))}
    (h : withinOk c K ctr hyps whys F uses = true) (hK : Known μ cd L env g K)
    (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz) (hH : BoundsHold μ cd L env g ρ hyps) :
    Within μ cd L env g F := by
  unfold withinOk at h
  split at h
  · rename_i known ho
    exact within_all (owes_sound hc hK hctr whys hyps known hH ho) F uses h
  · cases h

/-- A single inequality paid for by the same reasons and sum as an
    index bound. In particular the coefficients are natural numbers. -/
def owesLe (c : Ctx) (K : List (Nat × Bool)) (ctr : Option Nat) (hyps : List Bound) (whys : List Why)
    (uses : List (Nat × Nat)) (l r : Side) : Bool :=
  match owes c K ctr hyps whys with
  | some known => follows known uses l r
  | none => false

theorem owesLe_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {K : List (Nat × Bool)} {ctr : Option Nat} {ρ : Nat → Nat} {hyps : List Bound} {whys : List Why}
    {uses : List (Nat × Nat)} {l r : Side} (h : owesLe c K ctr hyps whys uses l r = true)
    (hK : Known μ cd L env g K) (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz)
    (hH : BoundsHold μ cd L env g ρ hyps) :
    l.val (Qty.val μ cd L env g ρ) ≤ r.val (Qty.val μ cd L env g ρ) := by
  unfold owesLe at h
  split at h
  · rename_i known ho
    exact follows_le _ known (BoundsHold.le (owes_sound hc hK hctr whys hyps known hH ho)) h
  · cases h

/-- The comparison at the head of a loop without a counter. -/
def guardOk (c : Ctx) (lt x y : Nat) : Bool :=
  match c.node lt with
  | some (.op .lt [a, b]) => decide (a = x ∧ b = y ∧ a < lt ∧ b < lt)
  | _ => false

theorem guard_closed {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {lt x y : Nat} (h : guardOk c lt x y = true) (hle : den μ cd L env g y ≤ den μ cd L env g x + 0)
    (ht : Chosen (den μ cd L env g lt) true) : False := by
  unfold guardOk at h
  split at h
  · rename_i a b hn
    obtain ⟨rfl, rfl, ha, hb⟩ := of_decide_eq_true h
    have e := den_op μ cd L env g (ctx_node hc hn) (⟨ha, hb, trivial⟩ : allBelow lt [a, b])
    simp only [List.map, Op.eval] at e
    exact ht (e.trans (ite_eq_right (Nat.not_lt.mpr hle)))
  · cases h
