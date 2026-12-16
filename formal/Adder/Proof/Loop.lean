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

A turn may also leave the loop by itself and revert (`Body.ends`): each
path of it knows how the tests it passed came out, a way out is checked
against the loop's exit where the body's stop is known not zero, a REVERT
where a requirement is known to fail, with its bytes, and the turn's end
where neither is so (`loop_leaves`, `revert_in`). There is no rule for a
loop whose state says it is done: a function that breaks is read into a
body that stops.
-/
import Adder.Proof.Sound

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
          rw [ite_eq_left hc]
          exact ⟨m.tag, rfl, hrel⟩
        · rename_i hc
          rw [ite_eq_right hc]
          split at hf
          · rename_i hd
            rw [ite_eq_left hd]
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
          rw [ite_eq_left hc]
          exact ⟨m.tag, rfl, hrel⟩
        · rename_i hc
          rw [ite_eq_right hc]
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
      simp only [wloopEnv_apply, hne, ite_false, wturn]
      rw [nth_map _ next j o hnext, ← hval]
    · cases h
  · rename_i k k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hb
    simp only [wloopEnv_apply, ite_true] at h1 h2
    refine ⟨?_, by omega⟩
    simp only [wloopEnv_apply, ite_true]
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

/-! ### A turn that leaves

A loop's body may require nodes to be nonzero and name a node that says
the turn is the last (`Body.ends`). The code tests each where the turn
does, once: a requirement is a branch to a REVERT, the stop a branch out
of the loop. What a path of the turn knows of a node comes from the
branches it passed, and on a path the kernel's choices are their arms. -/

/-- What a path knows of a node, from the forks it passed: whether it is
    not zero. -/
def knownOf : List (Nat × Bool) → Nat → Option Bool
  | [], _ => none
  | (y, b) :: K, x => if y = x then some b else knownOf K x

/-- Whether node `x` is not zero on a path that knows `K`: as `K` says, or
    the node a number, or an `ite` whose test is settled the same way, or
    the ISZERO of a node that is, or an OR one of whose sides is not zero
    or both are zero. -/
def signOf (c : Ctx) (K : List (Nat × Bool)) : Nat → Nat → Option Bool
  | 0, _ => none
  | fuel + 1, x =>
    match knownOf K x with
    | some b => some b
    | none =>
      match c.node x with
      | some (.num k) => some (!(k == 0))
      | some (.ite t a b) =>
        if t < x ∧ a < x ∧ b < x then
          match signOf c K fuel t with
          | some true => signOf c K fuel a
          | some false => signOf c K fuel b
          | none => none
        else none
      | some (.op .iszero [t]) =>
        if t < x then
          match signOf c K fuel t with
          | some b => some (!b)
          | none => none
        else none
      | some (.op .or [a, b]) =>
        if a < x ∧ b < x then
          match signOf c K fuel a with
          | some true => some true
          | some false =>
            (match signOf c K fuel b with
              | some nz => some nz
              | none => none)
          | none =>
            (match signOf c K fuel b with
              | some true => some true
              | _ => none)
        else none
      | _ => none

/-- Node `o` on such a path: an `ite` whose test is settled is its side. -/
def under (c : Ctx) (K : List (Nat × Bool)) : Nat → Nat → Nat
  | 0, o => o
  | fuel + 1, o =>
    match c.node o with
    | some (.ite t a b) =>
      if t < o ∧ a < o ∧ b < o then
        match signOf c K fuel t with
        | some true => under c K fuel a
        | some false => under c K fuel b
        | none => o
      else o
    | _ => o

/-- What the path knows holds of the body's nodes. -/
def Known (μ : Nat) (cd : Call) (Lb : Loops) (env : Env) (body : List Node) : List (Nat × Bool) → Prop
  | [] => True
  | (x, b) :: K => Chosen (den μ cd Lb env body x) b ∧ Known μ cd Lb env body K

theorem knownOf_sound {cd : Call} {env : Env} {body : List Node} :
    ∀ (K : List (Nat × Bool)) {x : Nat} {b : Bool}, Known μ cd Lb env body K → knownOf K x = some b →
      Chosen (den μ cd Lb env body x) b
  | [], _, _, _, h => by cases h
  | (y, b') :: K, x, b, hK, h => by
      simp only [knownOf] at h
      split at h
      · rename_i hy
        subst hy
        cases h
        exact hK.1
      · exact knownOf_sound K hK.2 h

theorem signOf_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} (hK : Known μ cd Lb env body K) :
    ∀ (fuel x : Nat) {b : Bool}, signOf c K fuel x = some b → Chosen (den μ cd Lb env body x) b
  | 0, _, _, h => by cases h
  | fuel + 1, x, b, h => by
      simp only [signOf] at h
      split at h
      · rename_i b' hk
        cases h
        exact knownOf_sound K hK hk
      · split at h
        · rename_i k hn
          cases h
          rw [den_num μ cd Lb env body (ctx_node hc hn)]
          by_cases hk0 : k = 0
          · subst hk0
            exact rfl
          · have hb : (!(k == 0)) = true := by simp [hk0]
            rw [hb]
            exact hk0
        · rename_i t a e hn
          split at h
          · rename_i hlt
            rw [den_ite μ cd Lb env body (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2]
            split at h
            · rename_i ht
              have h1 : den μ cd Lb env body t ≠ 0 := signOf_sound hc hK fuel t ht
              rw [ite_eq_right h1]
              exact signOf_sound hc hK fuel a h
            · rename_i ht
              have h0 : den μ cd Lb env body t = 0 := signOf_sound hc hK fuel t ht
              rw [ite_eq_left h0]
              exact signOf_sound hc hK fuel e h
            · cases h
          · cases h
        · rename_i t hn
          split at h
          · rename_i hlt
            rw [den_op μ cd Lb env body (ctx_node hc hn) ⟨hlt, trivial⟩]
            show Chosen (if den μ cd Lb env body t = 0 then 1 else 0) b
            split at h
            · rename_i b' ht
              cases h
              cases b'
              · have h0 : den μ cd Lb env body t = 0 := signOf_sound hc hK fuel t ht
                rw [ite_eq_left h0]
                exact Nat.one_ne_zero
              · have h1 : den μ cd Lb env body t ≠ 0 := signOf_sound hc hK fuel t ht
                rw [ite_eq_right h1]
                rfl
            · cases h
          · cases h
        · rename_i a e hn
          split at h
          · rename_i hlt
            rw [den_op μ cd Lb env body (ctx_node hc hn) ⟨hlt.1, hlt.2, trivial⟩]
            show Chosen (Nat.lor (den μ cd Lb env body a) (den μ cd Lb env body e)) b
            split at h
            · rename_i ha
              cases h
              have h1 : den μ cd Lb env body a ≠ 0 := signOf_sound hc hK fuel a ha
              exact fun hz => h1 (Nat.or_eq_zero_iff.mp hz).1
            · rename_i ha
              have h0 : den μ cd Lb env body a = 0 := signOf_sound hc hK fuel a ha
              split at h
              · rename_i nz he
                have enz : nz = b := Option.some.inj h
                subst enz
                cases nz
                · have h0e : den μ cd Lb env body e = 0 := signOf_sound hc hK fuel e he
                  exact Nat.or_eq_zero_iff.mpr ⟨h0, h0e⟩
                · have h1 : den μ cd Lb env body e ≠ 0 := signOf_sound hc hK fuel e he
                  exact fun hz => h1 (Nat.or_eq_zero_iff.mp hz).2
              · cases h
            · split at h
              · rename_i he
                cases h
                have h1 : den μ cd Lb env body e ≠ 0 := signOf_sound hc hK fuel e he
                exact fun hz => h1 (Nat.or_eq_zero_iff.mp hz).2
              · cases h
          · cases h
        · cases h

theorem under_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} (hK : Known μ cd Lb env body K) :
    ∀ (fuel o : Nat), den μ cd Lb env body (under c K fuel o) = den μ cd Lb env body o
  | 0, _ => rfl
  | fuel + 1, o => by
      simp only [under]
      split
      · rename_i t a e hn
        split
        · rename_i hlt
          split
          · rename_i ht
            have h1 : den μ cd Lb env body t ≠ 0 := signOf_sound hc hK fuel t ht
            rw [under_sound hc hK fuel a, den_ite μ cd Lb env body (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2, ite_eq_right h1]
          · rename_i ht
            have h0 : den μ cd Lb env body t = 0 := signOf_sound hc hK fuel t ht
            rw [under_sound hc hK fuel e, den_ite μ cd Lb env body (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2, ite_eq_left h0]
          · rfl
        · rfl
      · rfl

theorem known_nil {cd : Call} {env : Env} {body : List Node} : Known μ cd Lb env body [] := trivial

theorem known_cons {cd : Call} {env : Env} {body : List Node} {x : Nat} {b : Bool} {K : List (Nat × Bool)}
    (h : Chosen (den μ cd Lb env body x) b) (hK : Known μ cd Lb env body K) :
    Known μ cd Lb env body ((x, b) :: K) := ⟨h, hK⟩

/-- A join with identical results on every path needs no test. Split
    the search budget between children to bound work on shared DAGs. -/
def agrees (c : Ctx) (x : Nat) : Nat → Nat → Bool
  | 0, o => x == o
  | f+1, o => x == o || match c.node o with
    | some (.ite t a b) => decide (t < o ∧ a < o ∧ b < o) &&
        agrees c x (f / 2) a && agrees c x (f / 2) b
    | _ => false
termination_by f _ => f
decreasing_by all_goals omega

theorem agrees_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {env : Env} (x : Nat) : ∀ f o, agrees c x f o = true →
    den μ cd Lb env body x = den μ cd Lb env body o
  | 0, o, h => by simp [agrees] at h; rw [h]
  | f+1, o, h => by
    rw [agrees, Bool.or_eq_true] at h
    rcases h with he | h
    · rw [eq_of_beq he]
    split at h
    · rename_i t a b hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [den_ite μ cd Lb env body (ctx_node hc hn) h.1.1.1 h.1.1.2.1 h.1.1.2.2]
      split
      · exact agrees_sound hc x (f / 2) b h.2
      · exact agrees_sound hc x (f / 2) a h.1.2
    · cases h
termination_by f _ _ => f
decreasing_by all_goals omega

/-- A slot holds node `o` on a path that knows `K`: a node that is the
    same there, or exactly what `o` is there. -/
def isUnder (μ : Nat) (c : Ctx) (K : List (Nat × Bool)) (fuel : Nat) (l : Tag) (o : Nat) : Bool :=
  match l with
  | .is x => under c K fuel x == under c K fuel o || agrees c (under c K fuel x) fuel (under c K fuel o)
  | _ => exactIs μ c l (under c K fuel o)

theorem isUnder_sound [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} {fuel : Nat} (hK : Known μ cd Lb env body K) {l : Tag} {o v : Nat}
    (h : isUnder μ c K fuel l o = true) (hl : TagOk μ cd Lb env body l v) :
    v = den μ cd Lb env body o ∧ v < W := by
  have hexact : exactIs μ c l (under c K fuel o) = true → v = den μ cd Lb env body o ∧ v < W := fun he => by
    obtain ⟨hval, hlt⟩ := exactIs_sound hc hl he
    exact ⟨by rw [hval, under_sound hc hK], hlt⟩
  unfold isUnder at h
  split at h
  · rename_i x
    obtain ⟨hval, hlt⟩ := hl
    refine ⟨?_, hlt⟩
    rw [hval, ← under_sound hc hK fuel x, ← under_sound hc hK fuel o]
    rcases Bool.or_eq_true_iff.mp h with he | he
    · rw [eq_of_beq he]
    · exact agrees_sound hc _ _ _ he
  all_goals exact hexact h

/-- A slot of the exit's state, `e`, against the slot `l` of a state the
    turn leaves from: a literal and a calldata word are the same, and a
    component is exactly what the turn leaves of it on that path. -/
def slotLeave (μ : Nat) (c : Ctx) (next : List Nat) (size : Nat) (K : List (Nat × Bool)) (fuel : Nat)
    (e l : Tag) : Bool :=
  match e with
  | .lit x =>
    (match l with
      | .lit y => x == y
      | _ => false)
  | .word x =>
    (match l with
      | .word y => x == y
      | _ => false)
  | .is vj =>
    (match c.node vj with
      | some (.wvar j) =>
        decide (j < size) &&
          (match nth? next j with
            | some o => isUnder μ c K fuel l o
            | none => false)
      | _ => false)
  | _ => false
/-- LEAVE. From state `left`, on a path of a turn that knows `K`, the code
    is at the loop's exit with the state the turn leaves: each component
    of `exit` is in `left` what the turn's next value is on that path, the
    node that stops the loop is then not zero, and of memory the exit
    keeps literals alone. -/
def leaveOk (μ : Nat) (c : Ctx) (next : List Nat) (size : Nat) (stop : Option Nat) (K : List (Nat × Bool))
    (fuel : Nat) (exit left : CState) : Bool :=
  decide (left.pc = exit.pc) && all2 (slotLeave μ c next size K fuel) exit.tags left.tags &&
    memLits exit.mem && memSub exit.mem left.mem &&
    (match stop with
      | some s => signOf c K fuel s == some true
      | none => false)

/-- On a path that knows `K` the node that stops the loop is zero, or
    there is none. -/
def goesOk (c : Ctx) (stop : Option Nat) (K : List (Nat × Bool)) (fuel : Nat) : Bool :=
  match stop with
  | some s => signOf c K fuel s == some false
  | none => true

/-- Whether a turn is the last: the node that stops the loop is not zero. -/
def Stops (μ : Nat) (cd : Call) (Lb : Loops) (env : Env) (body : List Node) : Option Nat → Bool → Prop
  | none, b => b = false
  | some s, b => Chosen (den μ cd Lb env body s) b

theorem slotLeave_sound [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} {K : List (Nat × Bool)} {fuel : Nat}
    (hK : Known μ cd Lb (wloopEnv size σ (r + 1)) body K) (e l : Tag) (v : Nat)
    (h : slotLeave μ c next size K fuel e l = true) (hl : TagOk μ cd Lb (wloopEnv size σ (r + 1)) body l v) :
    TagOk μ cd Lb (wloopEnv size (wturn μ cd Lb body next size (r + 1) σ) r) body e v := by
  unfold slotLeave at h
  split at h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = y := hl
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = cd y := hl
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i vj
    split at h
    · rename_i j hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hj, h⟩ := h
      split at h
      · rename_i o hnext
        obtain ⟨hval, hlt⟩ := isUnder_sound hc hK h hl
        refine ⟨?_, hlt⟩
        rw [den_wvar μ cd Lb _ body (ctx_node hc hn)]
        have hne : j ≠ size := by omega
        simp only [wloopEnv_apply, hne, ite_false, wturn]
        rw [nth_map _ next j o hnext, hval]
      · cases h
    · cases h
  · cases h
/-- What holds of the state a turn leaves from holds of the exit one turn
    later, and the turn is the last. -/
theorem leave_transfer [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {stop : Option Nat} {σ : List Nat} {K : List (Nat × Bool)} {fuel : Nat}
    {exit left : CState} {m : Machine}
    (h : leaveOk μ c next size stop K fuel exit left = true)
    (hK : Known μ cd Lb (wloopEnv size σ (r + 1)) body K)
    (hm : StateOk μ cd Lb (wloopEnv size σ (r + 1)) body left m) :
    Stops μ cd Lb (wloopEnv size σ (r + 1)) body stop true ∧
      StateOk μ cd Lb (wloopEnv size (wturn μ cd Lb body next size (r + 1) σ) r) body exit m := by
  simp only [leaveOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hpc, hslots⟩, hlits⟩, hsub⟩, hdone⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨?_, by rw [mpc, hpc], all2_rel (slotLeave_sound hc hK) _ _ _ hslots mst,
    memOk_lits _ _ hlits (memOk_sub hsub mmem)⟩
  split at hdone
  · rename_i s
    have hsign : signOf c K fuel s = some true := by simpa using hdone
    exact signOf_sound hc hK fuel s hsign
  · cases hdone

theorem goes_on {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {size r : Nat} {stop : Option Nat} {σ : List Nat} {K : List (Nat × Bool)} {fuel : Nat}
    (h : goesOk c stop K fuel = true)
    (hK : Known μ cd Lb (wloopEnv size σ (r + 1)) body K) :
    Stops μ cd Lb (wloopEnv size σ (r + 1)) body stop false := by
  unfold goesOk at h
  split at h
  · rename_i s
    have hsign : signOf c K fuel s = some false := by simpa using h
    exact signOf_sound hc hK fuel s hsign
  · rfl

theorem wfails_held {cd : Call} {env : Env} {body : List Node} :
    ∀ {reqs : List (Nat × List Nat)}, Held μ cd Lb env body reqs → wfails μ cd Lb env body reqs = none
  | [], _ => rfl
  | (x, _) :: reqs, ⟨hx, hrest⟩ => by
      simp only [wfails, ite_eq_right hx]
      exact wfails_held hrest

theorem wfails_failsAt {cd : Call} {env : Env} {body : List Node} {data : List Nat} :
    ∀ {reqs : List (Nat × List Nat)}, FailsAt μ cd Lb env body reqs data → wfails μ cd Lb env body reqs = some data
  | [], h => nomatch h
  | (x, d) :: reqs, h => by
      rcases h with ⟨hz, rfl⟩ | ⟨hnz, hrest⟩
      · simp only [wfails, ite_eq_left hz]
      · simp only [wfails, ite_eq_right hnz]
        exact wfails_failsAt hrest

/-- A path that knows `K` knows whether node `x` is not zero: `b`. -/
def knowsOk (c : Ctx) (K : List (Nat × Bool)) (fuel x : Nat) (b : Bool) : Bool :=
  signOf c K fuel x == some b

theorem knows_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} {fuel x : Nat} {b : Bool} (h : knowsOk c K fuel x b = true)
    (hK : Known μ cd Lb env body K) : Chosen (den μ cd Lb env body x) b :=
  signOf_sound hc hK fuel x (eq_of_beq h)

/-- A turn whose requirements hold and that is not the last goes on. -/
theorem turn_goes {cd : Call} {body : List Node} {next : List Nat} {reqs : List (Nat × List Nat)} {stop : Option Nat}
    {r : Nat} {σ : List Nat} (hh : Held μ cd Lb (wloopEnv next.length σ r) body reqs)
    (hs : Stops μ cd Lb (wloopEnv next.length σ r) body stop false) :
    turn μ cd Lb (.ends body next reqs stop) r ⟨σ, []⟩ = .go ⟨wturn μ cd Lb body next next.length r σ, []⟩ := by
  rw [turn_ends, wfails_held hh]
  cases stop with
  | none => rfl
  | some s =>
    have hz : den μ cd Lb (wloopEnv next.length σ r) body s = 0 := hs
    simp only [hz, ite_true]

/-- One whose requirements hold and that is the last stops. -/
theorem turn_stops {cd : Call} {body : List Node} {next : List Nat} {reqs : List (Nat × List Nat)} {stop : Option Nat}
    {r : Nat} {σ : List Nat} (hh : Held μ cd Lb (wloopEnv next.length σ r) body reqs)
    (hs : Stops μ cd Lb (wloopEnv next.length σ r) body stop true) :
    turn μ cd Lb (.ends body next reqs stop) r ⟨σ, []⟩ = .stop ⟨wturn μ cd Lb body next next.length r σ, []⟩ := by
  rw [turn_ends, wfails_held hh]
  cases stop with
  | none => cases hs
  | some s =>
    have hnz : ¬ den μ cd Lb (wloopEnv next.length σ r) body s = 0 := hs
    simp only [hnz, ite_false]

/-- One with a requirement that fails fails with its bytes. -/
theorem turn_fails {cd : Call} {body : List Node} {next : List Nat} {reqs : List (Nat × List Nat)} {stop : Option Nat}
    {r : Nat} {σ : List Nat} {data : List Nat} (hf : FailsAt μ cd Lb (wloopEnv next.length σ r) body reqs data) :
    turn μ cd Lb (.ends body next reqs stop) r ⟨σ, []⟩ = .fail data := by
  rw [turn_ends, wfails_failsAt hf]

/-- LEAVES. A loop whose turn may require and may leave it. A turn, from
    where it starts, comes back with its requirements held and the node
    that stops the loop zero; or is at the exit with them held, that node
    not zero and the state the turn leaves; or is where `X` holds of the
    bytes of the first requirement that fails, which is where the code
    reverts with them. Then from the head the code is at the exit with
    the state the kernel's turns end in, or the turns fail and `X` holds
    of what they fail with. -/
theorem loop_leaves [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop}
    {next : List Nat} {reqs : List (Nat × List Nat)} {stop : Option Nat} {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat}
    (hsize : next.length = size)
    (hfork : forkOk μ c nF head size taken exit wF = true)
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
      refine fork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k σ 0 m' rfl hm')
      simp [wloopEnv_apply] at hne
  | r + 1, σ, m, hm, k, kf => by
      subst hsize
      refine fork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz' => ?_)
      · refine hbody r σ m' hm' (fun m'' hh hs hm'' => ?_) (fun m'' hh hs hm'' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (turn_goes hh hs)
          exact loop_leaves hc hQ rfl hfork hbody hstep r _ m'' (step_transfer hc hstep hm'')
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (turn_stops hh hs)) hm''
        · exact kf data (turns_fail μ cd Lb _ r _ data (turn_fails hf))
      · simp [wloopEnv_apply] at hz'

/-- A slot `a` read as `b` on a path that knows `K`: the same, or a node
    that is `b`'s there. -/
def slotUnder (μ : Nat) (c : Ctx) (K : List (Nat × Bool)) (fuel : Nat) (b a : Tag) : Bool :=
  decide (a = b) ||
    match b with
    | .is o => isUnder μ c K fuel a o
    | _ => false

/-- State `s` read as `t` on a path that knows `K`. -/
def readOk (μ : Nat) (c : Ctx) (K : List (Nat × Bool)) (fuel : Nat) (s t : CState) : Bool :=
  decide (t.pc = s.pc) && all2 (slotUnder μ c K fuel) t.tags s.tags && decide (t.mem = s.mem)

theorem slotUnder_sound [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} {fuel : Nat} (hK : Known μ cd Lb env body K) (b a : Tag) (v : Nat)
    (h : slotUnder μ c K fuel b a = true) (ha : TagOk μ cd Lb env body a v) : TagOk μ cd Lb env body b v := by
  simp only [slotUnder, Bool.or_eq_true, decide_eq_true_eq] at h
  cases h with
  | inl hab =>
    subst hab
    exact ha
  | inr h =>
    split at h
    · exact isUnder_sound hc hK h ha
    · cases h

theorem read_under [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} {fuel : Nat} {s t : CState} {m : Machine}
    (h : readOk μ c K fuel s t = true) (hK : Known μ cd Lb env body K)
    (hm : StateOk μ cd Lb env body s m) : StateOk μ cd Lb env body t m := by
  simp only [readOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, hslots⟩, hmem⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  exact ⟨by rw [mpc, hpc], all2_rel (slotUnder_sound hc hK) _ _ _ hslots mst, by rw [hmem]; exact mmem⟩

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
        simp only [wloopEnv_apply, hne, ite_false]
        rw [nth_map _ init j x hx, ← hval]
      · cases h
    · cases h
  · rename_i k
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hx⟩ := h
    obtain ⟨hval, hlt⟩ := exactIs_sound hg ha hx
    show v = wloopEnv k _ (den μ cd L env g count) k ∧ v < W
    simp only [wloopEnv_apply, ite_true]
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

/-- A slot at the exit, where the loop ended in the words `σ'`: whatever
    number of turns the state at the exit is read with. -/
theorem slotExit_at {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init : List Nat} {b count size r' : Nat} {σ' : List Nat}
    (hL : L b (den μ cd L env g count) (init.map (den μ cd L env g)) = σ') (a e : Tag) (v : Nat)
    (h : slotExit cg c b count init size a e = true)
    (he : TagOk μ cd Lb (wloopEnv size σ' r') body e v) :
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
      simp only [wloopEnv_apply, hne, ite_false] at hval
      rw [den_wloop μ cd L env g (ctx_node hg ho) hco (allBelowB_sound _ hbelow)]
      show v = nth (L b' (den μ cd L env g count') (init'.map (den μ cd L env g))) j'
      rw [hL]
      exact hval
    · cases h
  · cases h

/-- EXIT, of a loop that ended in the words `σ'`: the body's state at the
    exit is the kernel's state after the loop. -/
theorem exit_at {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init : List Nat} {b count size r' : Nat} {σ' : List Nat}
    (hL : L b (den μ cd L env g count) (init.map (den μ cd L env g)) = σ') {done after : CState} {m : Machine}
    (h : exitOk cg c b count init size done after = true)
    (hm : StateOk μ cd Lb (wloopEnv size σ' r') body done m) :
    StateOk μ cd L env g after m := by
  simp only [exitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotExit_at hg hc hL) _ _ _ hslots mst, ?_⟩
  exact memOk_lits _ _ hlits (memOk_sub hsame mmem)

/-- EXIT. The body's state when no turns are left is the kernel's state after
    the loop: the slots that held the loop's state hold its `loop` nodes. -/
theorem exit_transfer {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = wturns μ cd Lb body next size r σ) {done after : CState} {m : Machine}
    (h : exitOk cg c b count init size done after = true)
    (hm : StateOk μ cd Lb
      (wloopEnv size (wturns μ cd Lb body next size (den μ cd L env g count) (init.map (den μ cd L env g))) 0) body done m) :
    StateOk μ cd L env g after m :=
  exit_at hg hc (hL _ _) h hm

/-- A boolean negation, including a word compared to literal zero. -/
def zeroOf (c : Ctx) (z : Nat) : Option Nat :=
  match c.node z with
  | some (.op .iszero [x]) => if x < z then some x else none
  | some (.op .eq [x,k]) => if x < z ∧ k < z ∧ c.node k = some (.num 0) then some x else none
  | _ => none

theorem zeroOf_chosen {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {z x : Nat} (h : zeroOf c z = some x) {nz : Bool}
    (hval : Chosen (den μ cd L env g x) nz) : Chosen (den μ cd L env g z) (!nz) := by
  suffices den μ cd L env g z = (if den μ cd L env g x = 0 then 1 else 0) by
    cases nz <;> simp [Chosen] at hval <;> simp [Chosen,this,hval]
  unfold zeroOf at h
  split at h
  · rename_i a hn
    split at h <;> try contradiction
    rename_i ha
    cases h
    exact den_op μ cd L env g (ctx_node hc hn) (⟨ha,trivial⟩ : allBelow z [x])
  · rename_i a k hn
    split at h <;> try contradiction
    rename_i he
    cases h
    simpa only [List.map,Op.eval,den_num μ cd L env g (ctx_node hc he.2.2)] using
      den_op μ cd L env g (ctx_node hc hn) (⟨he.1,he.2.1,trivial⟩ : allBelow z [x,k])
  · contradiction

/-- A loop exit tests the source predicate after dropping one or two
    single-use negations. Keep the successors in source order. -/
def turnJump (μ : Nat) (c : Ctx) (z : Nat) (s : CState) : Option (CState × CState) :=
  match zeroOf c z with
  | some x =>
    match cforkVal μ c x s with
    | some (f,t) => some (t,f)
    | none => (zeroOf c x).bind fun y => cforkVal μ c y s
  | none => none

def turnJumpOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (z : Nat) (t f : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s => decide (turnJump μ c z s = some (t,f))
  | _ => false

theorem turnJump_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n z : Nat} {a t f : CState} {w : List Nat}
    (h : turnJumpOk μ c n a z t f w = true) {m : Machine} (hm : StateOk μ cd L env g a m)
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
    exact forkVal_to hc hQ (n := n) (w := w) (x := x) (taken := f) (fall := t)
      (by simp [forkValOk,hr,he]) hm
      (fun e => kF (zeroOf_chosen hc hx e)) (fun e => kT (zeroOf_chosen hc hx e))
  cases hy : zeroOf c x with
  | none => simp [hy] at h
  | some y =>
    simp only [hy,Option.bind_some] at h
    exact forkVal_to hc hQ (n := n) (w := w) (x := y) (taken := t) (fall := f)
      (by simp [forkValOk,hr,h]) hm
      (fun e => kT (zeroOf_chosen hc hx (zeroOf_chosen hc hy e)))
      (fun e => kF (zeroOf_chosen hc hx (zeroOf_chosen hc hy e)))

end Adder.Kernel
