/-
A loop whose number of turns is an input.

The body is a node list of its own (`Lang.lean`): its parameters below `size`
are the state carried from turn to turn, and parameter `size` is the number of
turns left, an exact integer. The checker looks at the body once, from a state
for the loop head (the invariant) to the state the body leaves there, and
`loop_sound` carries that single check to every number of turns by induction.

Around it are two changes of view. Before the loop the tags name the kernel's
nodes; inside they name the body's. `entry_transfer` goes in, `exit_transfer`
comes back out, where the state is the kernel's `loop` nodes.

Besides the loop's state, the stack may hold literals and calldata words
across the loop; they mean the same in every view. So does memory that holds
only literals: the body may read it (a table of constants, by the turns
left) and must leave it as it found it. What else a turn writes to memory
is its own: the loop's head forgets it (`memSub`), and so does the head
with what was written before the loop that is no literal.
-/
import Adder.Sound

namespace Adder.Kernel

variable {μ : Nat}

theorem nth_map (f : Nat → Nat) : ∀ (l : List Nat) (j o : Nat), nth? l j = some o → nth (l.map f) j = f o
  | [], _, _, h => by simp [nth?] at h
  | a :: _, 0, o, h => by
      have : a = o := by simpa [nth?] using h
      subst this
      rfl
  | _ :: l, j + 1, o, h => by
      have h' : nth? l j = some o := by simpa [nth?] using h
      simpa [nth] using nth_map f l j o h'

/-- An empty tagged memory says the same under any parameters. -/
theorem memOk_nil {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node} {mem : Nat → Nat}
    {μ' : Nat} (_ : MemOk μ cd L env g [] mem) : MemOk μ' cd L' env' g' [] mem :=
  memOk_nil' mem

/-- Every write remembered is of a literal, at a literal offset. -/
def memLits : List Seg → Bool
  | [] => true
  | ⟨.lit _, _, .lit _, _⟩ :: l => memLits l
  | _ => false

theorem memLits_mem : ∀ (mt : List Seg), memLits mt = true →
    ∀ w, w ∈ mt → (∃ off, w.place = .lit off) ∧ ∃ x, w.tag = .lit x
  | [], _, _, hw => by simp at hw
  | ⟨place, len, tag, start⟩ :: mt, hl, w, hw => by
      cases place <;> cases tag <;> simp only [memLits] at hl <;> try cases hl
      rename_i off x
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨⟨off, rfl⟩, ⟨x, rfl⟩⟩
      · exact memLits_mem mt hl w hw'

theorem byteTag_lit : ∀ (mt : List Seg), memLits mt = true →
    ∀ k t i, byteTag none mt k = some (t, i) → ∃ x, t = .lit x
  | [], _, _, _, _, h => by simp [byteTag] at h
  | ⟨place, len, tag, start⟩ :: mt, hl, k, t, i, h => by
      cases place <;> cases tag <;> simp only [memLits] at hl <;> try cases hl
      rename_i off x
      simp only [byteTag, Place.reach] at h
      split at h
      · cases h
        exact ⟨x, rfl⟩
      · exact byteTag_lit mt hl k t i h

/-- Memory of literals says the same under any parameters. -/
theorem memOk_lits {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    (mt : List Seg) (mem : Nat → Nat) (hl : memLits mt = true)
    (h : MemOk μ cd L env g mt mem) : MemOk μ cd L' env' g' mt mem := by
  have hmem := memLits_mem mt hl
  intro asm _
  obtain ⟨ew, eb⟩ := tags_at asm mt (fun w hw => (hmem w hw).1)
  obtain ⟨hW, hB⟩ := h none trivial
  constructor
  · intro o t ht
    rw [ew] at ht
    obtain ⟨w, hw, _, htag⟩ := wordTag_mem mt o t ht
    obtain ⟨x, hx⟩ := (hmem w hw).2
    have := hW o t ht
    rw [← htag, hx] at this ⊢
    exact this
  · intro k t i ht
    rw [eb] at ht
    obtain ⟨v, hv, hb⟩ := hB k t i ht
    obtain ⟨x, rfl⟩ := byteTag_lit mt hl k t i ht
    exact ⟨v, hv, hb⟩

/-! ### Memory read under other tags

A loop's head may keep writes whose words are not literals: a word stored
before the loop that the body knows as a component of its state which no
turn changes. The write is the same, at the same place; its tag is read in
the body's own nodes. -/

/-- `hs` is `ms` with each write's tag read through `rel`: the same places,
    all literal offsets, the same lengths and bytes. -/
def retagOk (rel : Tag → Tag → Bool) : List Seg → List Seg → Bool
  | [], [] => true
  | h :: hs, m :: ms =>
    (match h.place with
      | .lit _ => true
      | _ => false) && decide (m.place = h.place) && decide (m.len = h.len) && decide (m.start = h.start) &&
      rel h.tag m.tag && retagOk rel hs ms
  | _, _ => false

theorem retag_lits {rel : Tag → Tag → Bool} : ∀ (hs ms : List Seg), retagOk rel hs ms = true →
    ∀ w, w ∈ hs → ∃ off, w.place = .lit off
  | [], [], _, _, hw => by simp at hw
  | [], _ :: _, h, _, _ => by simp [retagOk] at h
  | _ :: _, [], h, _, _ => by simp [retagOk] at h
  | x :: hs, m :: ms, h, w, hw => by
      simp only [retagOk, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hp := h.1.1.1.1.1
        split at hp
        · rename_i off hpl
          exact ⟨off, hpl⟩
        · cases hp
      · exact retag_lits hs ms h.2 w hw'

theorem retag_word {rel : Tag → Tag → Bool} : ∀ (hs ms : List Seg), retagOk rel hs ms = true →
    ∀ o f, wordTag none hs o = some f → ∃ a, wordTag none ms o = some a ∧ rel f a = true
  | [], [], _, _, _, h => by simp [wordTag] at h
  | [], _ :: _, h, _, _, _ => by simp [retagOk] at h
  | _ :: _, [], h, _, _, _ => by simp [retagOk] at h
  | x :: hs, m :: ms, h, o, f, hf => by
      simp only [retagOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hp, hmp⟩, hml⟩, hms⟩, hrel⟩, hrest⟩ := h
      split at hp
      · rename_i off hpl
        simp only [wordTag, hpl, Place.reach] at hf
        simp only [wordTag, hmp, hpl, Place.reach, hml, hms]
        split at hf
        · rename_i hc
          cases hf
          rw [if_pos hc]
          exact ⟨m.tag, rfl, hrel⟩
        · rename_i hc
          rw [if_neg hc]
          split at hf
          · rename_i hd
            rw [if_pos hd]
            exact retag_word hs ms hrest o f hf
          · cases hf
      · cases hp

theorem retag_byte {rel : Tag → Tag → Bool} : ∀ (hs ms : List Seg), retagOk rel hs ms = true →
    ∀ k f i, byteTag none hs k = some (f, i) → ∃ a, byteTag none ms k = some (a, i) ∧ rel f a = true
  | [], [], _, _, _, _, h => by simp [byteTag] at h
  | [], _ :: _, h, _, _, _, _ => by simp [retagOk] at h
  | _ :: _, [], h, _, _, _, _ => by simp [retagOk] at h
  | x :: hs, m :: ms, h, k, f, i, hf => by
      simp only [retagOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hp, hmp⟩, hml⟩, hms⟩, hrel⟩, hrest⟩ := h
      split at hp
      · rename_i off hpl
        simp only [byteTag, hpl, Place.reach] at hf
        simp only [byteTag, hmp, hpl, Place.reach, hml, hms]
        split at hf
        · rename_i hc
          cases hf
          rw [if_pos hc]
          exact ⟨m.tag, rfl, hrel⟩
        · rename_i hc
          rw [if_neg hc]
          exact retag_byte hs ms hrest k f i hf
      · cases hp

/-- What is promised of memory under one reading of the tags is promised
    under another, where each tag's word under the first is its word under
    the second. -/
theorem memOk_retag {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} {hs ms : List Seg} {mem : Nat → Nat}
    (hrel : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v)
    (h : retagOk rel hs ms = true) (hm : MemOk μ cd L env g ms mem) : MemOk μ' cd L' env' g' hs mem := by
  intro asm _
  obtain ⟨ew, eb⟩ := tags_at asm hs (retag_lits hs ms h)
  obtain ⟨hW, hB⟩ := hm none trivial
  constructor
  · intro o t ht
    rw [ew] at ht
    obtain ⟨a, ha, hr⟩ := retag_word hs ms h o t ht
    exact hrel t a _ hr (hW o a ha)
  · intro k t i ht
    rw [eb] at ht
    obtain ⟨a, ha, hr⟩ := retag_byte hs ms h k t i ht
    obtain ⟨v, hv, hb⟩ := hB k a i ha
    exact ⟨v, hrel t a v hr hv, hb⟩


/-! ### From one turn to the next -/

/-- A slot of the loop-head state `f` against what the body leaves there, `b`:
    a state slot now holds the node that computes its next value, the counter
    slot holds one less, and a literal is unchanged. -/
def slotStep (c : Ctx) (next : List Nat) (size : Nat) (f b : Tag) : Bool :=
  match f, b with
  | .lit x, .lit y => x == y
  | .word x, .word y => x == y
  | .is vj, .is o =>
    match c.node vj with
    | some (.wvar j) => decide (j < size) && decide (nth? next j = some o)
    | _ => false
  | .exact k, .pred k' => k == size && k' == size
  | _, _ => false

/-- Every write remembered at a loop's head says the same a turn later: it
    is at a literal offset, and its word is a literal, a calldata word, or
    a component of the state that the turn leaves as it is. -/
def memKept (c : Ctx) (next : List Nat) (size : Nat) (ws : List Seg) : Bool := retagOk (slotStep c next size) ws ws

/-- The body's end state is the loop-head state, one turn later. Of memory
    the head remembers what the turn did not write over, each write one
    that says the same of the next turn. -/
def stepOk (c : Ctx) (next : List Nat) (size : Nat) (head back : CState) : Bool :=
  decide (back.pc = head.pc) && all2 (slotStep c next size) head.tags back.tags &&
    memSub head.mem back.mem && memKept c next size head.mem

theorem slotStep_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} (f b : Tag) (v : Nat)
    (h : slotStep c next size f b = true) (hb : TagOk μ cd Lb (wloopEnv size σ (r + 1)) body b v) :
    TagOk μ cd Lb (wloopEnv size (wturn μ cd Lb body next size (r + 1) σ) r) body f v := by
  unfold slotStep at h
  split at h
  · rename_i x y
    have hv : v = y := hb
    have : x = y := by simpa using h
    subst this
    exact hv
  · rename_i x y
    have hv : v = cd y := hb
    have : x = y := by simpa using h
    subst this
    exact hv
  · rename_i vj o
    split at h
    · rename_i j hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hj, hnext⟩ := h
      obtain ⟨hval, hlt⟩ := hb
      refine ⟨?_, hlt⟩
      rw [den_wvar μ cd Lb _ body (ctx_node hc hn)]
      have hne : j ≠ size := by omega
      simp only [wloopEnv_apply, hne, if_false, wturn]
      rw [nth_map _ next j o hnext, ← hval]
    · cases h
  · rename_i k k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hb
    simp only [wloopEnv_apply, if_true] at h1 h2
    refine ⟨?_, by omega⟩
    simp only [wloopEnv_apply, if_true]
    omega
  · cases h

theorem step_transfer {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} {head back : CState} {m : Machine}
    (h : stepOk c next size head back = true) (hb : StateOk μ cd Lb (wloopEnv size σ (r + 1)) body back m) :
    StateOk μ cd Lb (wloopEnv size (wturn μ cd Lb body next size (r + 1) σ) r) body head m := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hkept⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hb
  refine ⟨by rw [mpc, hpc], all2_rel (slotStep_sound hc) _ _ _ hslots mst, ?_⟩
  exact memOk_retag (fun f a v hr hv => slotStep_sound hc f a v hr hv) hkept (memOk_sub hsame mmem)

/-- LOOP. Three checks of the body, each done once: the head forks on the
    counter, the taken side comes back to the head, and what it brings back is
    the head's state one turn later. Then from the head with `r` turns left
    the machine reaches the exit with the state `r` turns produce. -/
theorem loop_sound [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size nF nB : Nat} {head taken exit back : CState}
    {wF wB : List Nat}
    (hfork : forkOk μ c nF head size taken exit wF = true)
    (hbody : segOk μ c nB taken back wB = true)
    (hstep : stepOk c next size head back = true) {out : Outcome} :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ r) body head m →
      (∀ m', StateOk μ cd Lb (wloopEnv size (wturns μ cd Lb body next size r σ) 0) body exit m' →
        Reaches cd c.code m' out) →
      Reaches cd c.code m out
  | 0, σ, m, hm, k => by
      refine fork_sound hc hfork hm (fun hne => ?_) (fun _ m' hm' => k m' hm')
      simp [wloopEnv_apply] at hne
  | r + 1, σ, m, hm, k => by
      refine fork_sound hc hfork hm (fun _ m' hm' => ?_) (fun hz => ?_)
      · refine seg_sound hc hbody hm' (fun m'' hm'' => ?_)
        exact loop_sound hc hfork hbody hstep r _ m'' (step_transfer hc hstep hm'') k
      · simp [wloopEnv_apply] at hz

/-- LOOP, with a turn that is any checked pieces and not one segment: `hbody`
    says that what holds from the state a turn ends in holds from the state
    it starts in. So a turn may call a function. -/
theorem loop_to [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {next : List Nat} {size nF : Nat} {head taken exit back : CState} {wF : List Nat}
    (hfork : forkOk μ c nF head size taken exit wF = true)
    (hbody : ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ (r + 1)) body taken m →
      (∀ m', StateOk μ cd Lb (wloopEnv size σ (r + 1)) body back m' → Q m') → Q m)
    (hstep : stepOk c next size head back = true) :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ r) body head m →
      (∀ m', StateOk μ cd Lb (wloopEnv size (wturns μ cd Lb body next size r σ) 0) body exit m' → Q m') →
      Q m
  | 0, σ, m, hm, k => by
      refine fork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k m' hm')
      simp [wloopEnv_apply] at hne
  | r + 1, σ, m, hm, k => by
      refine fork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz => ?_)
      · refine hbody r σ m' hm' (fun m'' hm'' => ?_)
        exact loop_to hc hQ hfork hbody hstep r _ m'' (step_transfer hc hstep hm'') k
      · simp [wloopEnv_apply] at hz

/-! ### A loop that stops

A word of the state, component `f`, says the loop is done: where it is not
zero a turn leaves every component as it is, so the turns left change
nothing and the code may leave at once. -/

/-- Node `o`, what a turn leaves of component `j`, is the component itself
    where node `vf` is not zero: an `ite` on `vf` whose first arm is the
    component, or the component. -/
def keptAt (c : Ctx) (vf o j : Nat) : Bool :=
  match c.node o with
  | some (.wvar j') => decide (j' = j)
  | some (.ite x t e) =>
    decide (x = vf) && decide (x < o ∧ t < o ∧ e < o) &&
      (match c.node t with
        | some (.wvar j') => decide (j' = j)
        | _ => false)
  | _ => false

def keptFrom (c : Ctx) (vf : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | o :: os, j => keptAt c vf o j && keptFrom c vf os (j + 1)

/-- Node `vf` is component `f` of the state, and where it is not zero a
    turn leaves the state it found. -/
def frozenOk (c : Ctx) (next : List Nat) (vf f size : Nat) : Bool :=
  (match c.node vf with
    | some (.wvar f') => decide (f' = f)
    | _ => false) && decide (f < size) && decide (next.length = size) && keptFrom c vf next 0

/-- A slot of the state the loop is left in, which says the same of any
    turns left and of any state with the same components: a literal, a
    calldata word, or a component of the state. -/
def slotStop (c : Ctx) (size : Nat) (a b : Tag) : Bool :=
  decide (a = b) &&
    match a with
    | .lit _ => true
    | .word _ => true
    | .is v =>
      match c.node v with
      | some (.wvar j) => decide (j < size)
      | _ => false
    | _ => false

/-- The state at a loop's exit names nothing but the state's components. -/
def stopOk (c : Ctx) (size : Nat) (s : CState) : Bool :=
  all2 (slotStop c size) s.tags s.tags && memLits s.mem

theorem keptAt_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {vf o j : Nat} {env : Env}
    (h : keptAt c vf o j = true) (hnz : den μ cd Lb env body vf ≠ 0) :
    den μ cd Lb env body o = env j := by
  unfold keptAt at h
  split at h
  · rename_i j' hn
    have hj : j' = j := of_decide_eq_true h
    subst hj
    exact den_wvar μ cd Lb env body (ctx_node hc hn)
  · rename_i x t e hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx, hlt⟩, ht⟩ := h
    subst hx
    rw [den_ite μ cd Lb env body (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2, if_neg hnz]
    split at ht
    · rename_i j' hn'
      have hj : j' = j := of_decide_eq_true ht
      subst hj
      exact den_wvar μ cd Lb env body (ctx_node hc hn')
    · cases ht
  · cases h

theorem kept_nth {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {vf : Nat} {env : Env}
    (hnz : den μ cd Lb env body vf ≠ 0) :
    ∀ (next : List Nat) (i j : Nat), keptFrom c vf next i = true → j < next.length →
      nth (next.map (den μ cd Lb env body)) j = env (i + j)
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | o :: os, i, 0, h, _ => by
      simp only [keptFrom, Bool.and_eq_true] at h
      exact keptAt_sound hc h.1 hnz
  | o :: os, i, j + 1, h, hj => by
      simp only [keptFrom, Bool.and_eq_true] at h
      have ih := kept_nth hc hnz os (i + 1) j h.2 (Nat.lt_of_succ_lt_succ hj)
      show nth (os.map (den μ cd Lb env body)) j = env (i + (j + 1))
      rw [ih, Nat.add_assoc, Nat.add_comm 1 j]

theorem frozen_turns {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {next : List Nat}
    {vf f size : Nat} (h : frozenOk c next vf f size = true) :
    ∀ (r : Nat) (σ : List Nat), nth σ f ≠ 0 →
      ∀ j, j < size → nth (wturns μ cd Lb body next size r σ) j = nth σ j
  | 0, _, _, _, _ => rfl
  | r + 1, σ, hnz, j, hj => by
      have h' := h
      simp only [frozenOk, Bool.and_eq_true, decide_eq_true_eq] at h'
      obtain ⟨⟨⟨hvf, hf⟩, hlen⟩, hkept⟩ := h'
      have hstep : ∀ i, i < size → nth (wturn μ cd Lb body next size (r + 1) σ) i = nth σ i := by
        intro i hi
        have hden : den μ cd Lb (wloopEnv size σ (r + 1)) body vf ≠ 0 := by
          split at hvf
          · rename_i f' hn
            have hff : f' = f := of_decide_eq_true hvf
            subst hff
            rw [den_wvar μ cd Lb _ body (ctx_node hc hn), wloopEnv_apply, if_neg (Nat.ne_of_lt hf)]
            exact hnz
          · cases hvf
        have hk := kept_nth hc hden next 0 i hkept (by rw [hlen]; exact hi)
        rw [wturn, hk, Nat.zero_add, wloopEnv_apply, if_neg (Nat.ne_of_lt hi)]
      show nth (wturns μ cd Lb body next size r (wturn μ cd Lb body next size (r + 1) σ)) j = nth σ j
      rw [frozen_turns hc h r _ (by rw [hstep f hf]; exact hnz) j hj, hstep j hj]

theorem slotStop_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {size r r' : Nat}
    {σ σ' : List Nat} (hσ : ∀ j, j < size → nth σ' j = nth σ j) (a b : Tag) (v : Nat)
    (h : slotStop c size a b = true) (hb : TagOk μ cd Lb (wloopEnv size σ r) body b v) :
    TagOk μ cd Lb (wloopEnv size σ' r') body a v := by
  simp only [slotStop, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hab, hs⟩ := h
  subst hab
  split at hs
  · exact hb
  · exact hb
  · rename_i x
    split at hs
    · rename_i j hn
      have hj : j < size := of_decide_eq_true hs
      obtain ⟨hval, hw⟩ := hb
      refine ⟨?_, hw⟩
      rw [den_wvar μ cd Lb _ body (ctx_node hc hn), wloopEnv_apply, if_neg (Nat.ne_of_lt hj)] at hval
      rw [den_wvar μ cd Lb _ body (ctx_node hc hn), wloopEnv_apply, if_neg (Nat.ne_of_lt hj), hσ j hj]
      exact hval
    · cases hs
  · cases hs

/-- What the state at the exit says of one state and number of turns left,
    it says of any state with the same components. -/
theorem stop_transfer {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {size r r' : Nat}
    {σ σ' : List Nat} (hσ : ∀ j, j < size → nth σ' j = nth σ j) {s : CState} {m : Machine}
    (h : stopOk c size s = true) (hm : StateOk μ cd Lb (wloopEnv size σ r) body s m) :
    StateOk μ cd Lb (wloopEnv size σ' r') body s m := by
  simp only [stopOk, Bool.and_eq_true] at h
  obtain ⟨mpc, mst, mmem⟩ := hm
  exact ⟨mpc, all2_rel (slotStop_sound hc hσ) _ _ _ h.1 mst, memOk_lits _ _ h.2 mmem⟩

/-- STOP. A loop whose turn may leave it: as `loop_to`, and from the state
    a turn starts in the code may also reach the exit, where node `vf` is
    not zero. That node is a word of the state that, once set, every turn
    keeps with the rest of the state (`frozenOk`), so the state then is the
    state the turns left would end in. -/
theorem loop_stops [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {next : List Nat} {size vf f nF : Nat} {head taken exit back : CState} {wF : List Nat}
    (hfork : forkOk μ c nF head size taken exit wF = true)
    (hfrozen : frozenOk c next vf f size = true)
    (hstop : stopOk c size exit = true)
    (hbody : ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ (r + 1)) body taken m →
      (∀ m', StateOk μ cd Lb (wloopEnv size σ (r + 1)) body back m' → Q m') →
      (den μ cd Lb (wloopEnv size σ (r + 1)) body vf ≠ 0 →
        ∀ m', StateOk μ cd Lb (wloopEnv size σ (r + 1)) body exit m' → Q m') → Q m)
    (hstep : stepOk c next size head back = true) :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd Lb (wloopEnv size σ r) body head m →
      (∀ m', StateOk μ cd Lb (wloopEnv size (wturns μ cd Lb body next size r σ) 0) body exit m' → Q m') →
      Q m
  | 0, σ, m, hm, k => by
      refine fork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k m' hm')
      simp [wloopEnv_apply] at hne
  | r + 1, σ, m, hm, k => by
      refine fork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz => ?_)
      · refine hbody r σ m' hm' (fun m'' hm'' => ?_) (fun hnz m'' hm'' => ?_)
        · exact loop_stops hc hQ hfork hfrozen hstop hbody hstep r _ m'' (step_transfer hc hstep hm'') k
        · have h' := hfrozen
          simp only [frozenOk, Bool.and_eq_true, decide_eq_true_eq] at h'
          have hf : nth σ f ≠ 0 := by
            have hvf := h'.1.1.1
            split at hvf
            · rename_i f' hn
              have hff : f' = f := of_decide_eq_true hvf
              subst hff
              rw [den_wvar μ cd Lb _ body (ctx_node hc hn), wloopEnv_apply, if_neg (Nat.ne_of_lt h'.1.1.2)] at hnz
              exact hnz
            · cases hvf
          exact k m'' (stop_transfer hc (fun j hj => frozen_turns hc hfrozen (r + 1) σ hf j hj) hstop hm'')
      · simp [wloopEnv_apply] at hz

/-! ### Into the loop -/


/-- A slot of the state before the loop, `a`, against the loop-head state `f`:
    a state slot starts as exactly the node `init` names, and the counter
    slot starts as exactly node `count`. `cg` is the context before the
    loop. -/
def slotEntry (μ : Nat) (cg c : Ctx) (init : List Nat) (size count : Nat) (f a : Tag) : Bool :=
  match f with
  | .lit x =>
    match a with
    | .lit y => x == y
    | _ => false
  | .word x =>
    match a with
    | .word y => x == y
    | _ => false
  | .is vj =>
    match c.node vj with
    | some (.wvar j) =>
      match nth? init j with
      | some x => decide (j < size) && exactIs μ cg a x
      | none => false
    | _ => false
  | .exact k => k == size && exactIs μ cg a count
  | _ => false

def entryOk (μ : Nat) (cg c : Ctx) (init : List Nat) (size count : Nat) (before head : CState) : Bool :=
  decide (head.pc = before.pc) && all2 (slotEntry μ cg c init size count) head.tags before.tags &&
    memSub head.mem before.mem && memLits head.mem

theorem slotEntry_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c)
    {init : List Nat} {size count : Nat} (f a : Tag) (v : Nat)
    (h : slotEntry μ cg c init size count f a = true) (ha : TagOk μ cd L env g a v) :
    TagOk μ cd Lb (wloopEnv size (init.map (den μ cd L env g)) (den μ cd L env g count)) body f v := by
  unfold slotEntry at h
  split at h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = y := ha
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = cd y := ha
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i vj
    split at h
    · rename_i j hn
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hj, hx'⟩ := h
        obtain ⟨hval, hlt⟩ := exactIs_sound hg ha hx'
        refine ⟨?_, hlt⟩
        rw [den_wvar μ cd Lb _ body (ctx_node hc hn)]
        have hne : j ≠ size := by omega
        simp only [wloopEnv_apply, hne, if_false]
        rw [nth_map _ init j x hx, ← hval]
      · cases h
    · cases h
  · rename_i k
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hx⟩ := h
    obtain ⟨hval, hlt⟩ := exactIs_sound hg ha hx
    show v = wloopEnv k _ (den μ cd L env g count) k ∧ v < W
    simp only [wloopEnv_apply, if_true]
    exact ⟨hval, hlt⟩
  · cases h

/-- ENTRY. The state before the loop is the loop-head state for the initial
    values, with as many turns left as node `count` says. -/
theorem entry_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c)
    {init : List Nat} {size count : Nat} {before head : CState} {m : Machine}
    (h : entryOk μ cg c init size count before head = true) (hm : StateOk μ cd L env g before m) :
    StateOk μ cd Lb (wloopEnv size (init.map (den μ cd L env g)) (den μ cd L env g count)) body head m := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotEntry_sound hg hc) _ _ _ hslots mst, ?_⟩
  exact memOk_lits _ _ hlits (memOk_sub hsame mmem)

/-- The same, where the head remembers writes whose words are components
    of the state: `mid` is those writes as the state before the loop has
    them, each then read as the component it starts. -/
def entryKeeps (μ : Nat) (cg c : Ctx) (init : List Nat) (size count : Nat) (before head : CState) (mid : List Seg) :
    Bool :=
  decide (head.pc = before.pc) && all2 (slotEntry μ cg c init size count) head.tags before.tags &&
    memSub mid before.mem && retagOk (slotEntry μ cg c init size count) head.mem mid

theorem entry_keeps [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c)
    {init : List Nat} {size count : Nat} {before head : CState} {mid : List Seg} {m : Machine}
    (h : entryKeeps μ cg c init size count before head mid = true) (hm : StateOk μ cd L env g before m) :
    StateOk μ cd Lb (wloopEnv size (init.map (den μ cd L env g)) (den μ cd L env g count)) body head m := by
  simp only [entryKeeps, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hretag⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotEntry_sound hg hc) _ _ _ hslots mst, ?_⟩
  exact memOk_retag (fun f a v hr hv => slotEntry_sound hg hc f a v hr hv) hretag (memOk_sub hsame mmem)

/-! ### Out of the loop -/

/-- A slot of the state after the loop, `a`, against the body's state at the
    exit, `e`: state slot `j` is now the kernel's `wloop` node for component
    `j` of this loop, and a literal is unchanged. -/
def slotExit (cg c : Ctx) (b count : Nat) (init : List Nat) (size : Nat) (a e : Tag) : Bool :=
  match a, e with
  | .lit x, .lit y => x == y
  | .word x, .word y => x == y
  | .is o, .is vj =>
    match cg.node o, c.node vj with
    | some (.loop b' count' init' [] (.word j')), some (.wvar j) =>
      decide (b' = b) && decide (count' = count) && decide (init' = init) && decide (j' = j) &&
        decide (j < size) && allBelowB o init && decide (count < o)
    | _, _ => false
  | _, _ => false

def exitOk (cg c : Ctx) (b count : Nat) (init : List Nat) (size : Nat) (done after : CState) : Bool :=
  decide (after.pc = done.pc) && all2 (slotExit cg c b count init size) after.tags done.tags &&
    memSub after.mem done.mem && memLits after.mem

theorem slotExit_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = wturns μ cd Lb body next size r σ) (a e : Tag) (v : Nat)
    (h : slotExit cg c b count init size a e = true)
    (he : TagOk μ cd Lb
      (wloopEnv size (wturns μ cd Lb body next size (den μ cd L env g count) (init.map (den μ cd L env g))) 0) body e v) :
    TagOk μ cd L env g a v := by
  unfold slotExit at h
  split at h
  · rename_i x y
    have hv : v = y := he
    have : x = y := by simpa using h
    subst this
    exact hv
  · rename_i x y
    have hv : v = cd y := he
    have : x = y := by simpa using h
    subst this
    exact hv
  · rename_i o vj
    split at h
    · rename_i b' count' init' j' j ho hvj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hb, hcount⟩, hinit⟩, hj⟩, hlt⟩, hbelow⟩, hco⟩ := h
      subst hb hcount hinit hj
      obtain ⟨hval, hw⟩ := he
      refine ⟨?_, hw⟩
      rw [den_wvar μ cd Lb _ body (ctx_node hc hvj)] at hval
      have hne : j' ≠ size := by omega
      simp only [wloopEnv_apply, hne, if_false] at hval
      rw [den_wloop μ cd L env g (ctx_node hg ho) hco (allBelowB_sound _ hbelow), hL]
      exact hval
    · cases h
  · cases h

/-- EXIT. The body's state when no turns are left is the kernel's state after
    the loop: the slots that held the loop's state hold its `loop` nodes. -/
theorem exit_transfer {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = wturns μ cd Lb body next size r σ) {done after : CState} {m : Machine}
    (h : exitOk cg c b count init size done after = true)
    (hm : StateOk μ cd Lb
      (wloopEnv size (wturns μ cd Lb body next size (den μ cd L env g count) (init.map (den μ cd L env g))) 0) body done m) :
    StateOk μ cd L env g after m := by
  simp only [exitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotExit_sound hg hc hL) _ _ _ hslots mst, ?_⟩
  exact memOk_lits _ _ hlits (memOk_sub hsame mmem)

end Adder.Kernel
