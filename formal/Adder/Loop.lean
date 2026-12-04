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

namespace Adder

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
theorem memOk_nil {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node} {mem : List (Nat × Nat)}
    {μ' : Nat} (_ : MemOk μ cd L env g [] mem) : MemOk μ' cd L' env' g' [] mem :=
  fun k t h => by simp [lookup] at h

/-- Every tagged word of memory is a literal. -/
def memLits : List (Nat × Tag) → Bool
  | [] => true
  | (_, .lit _) :: l => memLits l
  | _ => false

theorem lits_lookup : ∀ (mt : List (Nat × Tag)), memLits mt = true → ∀ k t, lookup mt k = some t → ∃ x, t = .lit x
  | [], _, _, _, h => by simp [lookup] at h
  | (o, .lit x) :: mt, hl, k, t, h => by
      by_cases hk : o = k
      · exact ⟨x, by simpa [lookup, hk] using h.symm⟩
      · exact lits_lookup mt (by simpa [memLits] using hl) k t (by simpa [lookup, hk] using h)
  | (_, .val _ _) :: _, hl, _, _, _ => by simp [memLits] at hl
  | (_, .is _) :: _, hl, _, _, _ => by simp [memLits] at hl
  | (_, .word _) :: _, hl, _, _, _ => by simp [memLits] at hl
  | (_, .exact _) :: _, hl, _, _, _ => by simp [memLits] at hl
  | (_, .pos _) :: _, hl, _, _, _ => by simp [memLits] at hl
  | (_, .pred _) :: _, hl, _, _, _ => by simp [memLits] at hl
  | (_, .slot _ _ _ _) :: _, hl, _, _, _ => by simp [memLits] at hl

/-- Memory of literals says the same under any parameters. -/
theorem memOk_lits {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    (mt : List (Nat × Tag)) (mem : List (Nat × Nat)) (hl : memLits mt = true)
    (h : MemOk μ cd L env g mt mem) : MemOk μ cd L' env' g' mt mem := by
  intro k t hk
  obtain ⟨x, rfl⟩ := lits_lookup mt hl k t hk
  obtain ⟨v, hv, ht⟩ := h k _ hk
  exact ⟨v, hv, ht⟩

/-- Every tagged word of `small` is found in `big`, with the same tag: what
    `big` promises of memory, `small` promises less of. -/
def memSub : List (Nat × Tag) → List (Nat × Tag) → Bool
  | [], _ => true
  | (o, t) :: l, big => decide (lookup big o = some t) && memSub l big

theorem memSub_lookup : ∀ (small big : List (Nat × Tag)), memSub small big = true →
    ∀ k t, lookup small k = some t → lookup big k = some t
  | [], _, _, _, _, h => by simp [lookup] at h
  | (o, t0) :: l, big, hs, k, t, h => by
      simp only [memSub, Bool.and_eq_true, decide_eq_true_eq] at hs
      by_cases hk : o = k
      · have : t0 = t := by simpa [lookup, hk] using h
        rw [← this, ← hk]
        exact hs.1
      · exact memSub_lookup l big hs.2 k t (by simpa [lookup, hk] using h)

/-- Tags may be dropped: the words they were about are forgotten. -/
theorem memOk_sub {cd : Call} {L : Loops} {env : Env} {g : List Node} {small big : List (Nat × Tag)}
    {mem : List (Nat × Nat)} (hs : memSub small big = true) (h : MemOk μ cd L env g big mem) :
    MemOk μ cd L env g small mem :=
  fun k t hk => h k t (memSub_lookup small big hs k t hk)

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

/-- The body's end state is the loop-head state, one turn later. -/
def stepOk (c : Ctx) (next : List Nat) (size : Nat) (head back : CState) : Bool :=
  decide (back.pc = head.pc) && all2 (slotStep c next size) head.tags back.tags &&
    memSub head.mem back.mem && memLits head.mem

theorem slotStep_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} (f b : Tag) (v : Nat)
    (h : slotStep c next size f b = true) (hb : TagOk μ cd noLoops (loopEnv size σ (r + 1)) body b v) :
    TagOk μ cd noLoops (loopEnv size (turn μ cd body next size (r + 1) σ) r) body f v := by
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
      rw [den_wvar μ cd noLoops _ body (ctx_node hc hn)]
      have hne : j ≠ size := by omega
      simp only [loopEnv, hne, if_false, turn]
      rw [nth_map _ next j o hnext, ← hval]
    · cases h
  · rename_i k k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hb
    simp only [loopEnv, if_true] at h1 h2
    refine ⟨?_, by omega⟩
    simp only [loopEnv, if_true]
    omega
  · cases h

theorem step_transfer {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} {head back : CState} {m : Machine}
    (h : stepOk c next size head back = true) (hb : StateOk μ cd noLoops (loopEnv size σ (r + 1)) body back m) :
    StateOk μ cd noLoops (loopEnv size (turn μ cd body next size (r + 1) σ) r) body head m := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hb
  refine ⟨by rw [mpc, hpc], all2_rel (slotStep_sound hc) _ _ _ hslots mst, ?_⟩
  exact memOk_lits _ _ hlits (memOk_sub hsame mmem)

/-- LOOP. Three checks of the body, each done once: the head forks on the
    counter, the taken side comes back to the head, and what it brings back is
    the head's state one turn later. Then from the head with `r` turns left
    the machine reaches the exit with the state `r` turns produce. -/
theorem loop_sound [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    (hcd : ∀ o, cd o < W) {next : List Nat} {size nF nB : Nat} {head taken exit back : CState}
    {wF wB : List Nat}
    (hfork : forkOk μ c nF head size taken exit wF = true)
    (hbody : segOk μ c nB taken back wB = true)
    (hstep : stepOk c next size head back = true) {out : Outcome} :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk μ cd noLoops (loopEnv size σ r) body head m →
      (∀ m', StateOk μ cd noLoops (loopEnv size (turns μ cd body next size r σ) 0) body exit m' →
        Reaches cd c.code m' out) →
      Reaches cd c.code m out
  | 0, σ, m, hm, k => by
      refine fork_sound hc hcd hfork hm (fun hne => ?_) (fun _ m' hm' => k m' hm')
      simp [loopEnv] at hne
  | r + 1, σ, m, hm, k => by
      refine fork_sound hc hcd hfork hm (fun _ m' hm' => ?_) (fun hz => ?_)
      · refine seg_sound hc hcd hbody hm' (fun m'' hm'' => ?_)
        exact loop_sound hc hcd hfork hbody hstep r _ m'' (step_transfer hc hstep hm'') k
      · simp [loopEnv] at hz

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
    (hg : CtxOk g cg) (hc : CtxOk body c) (hcd : ∀ o, cd o < W)
    {init : List Nat} {size count : Nat} (f a : Tag) (v : Nat)
    (h : slotEntry μ cg c init size count f a = true) (ha : TagOk μ cd L env g a v) :
    TagOk μ cd noLoops (loopEnv size (init.map (den μ cd L env g)) (den μ cd L env g count)) body f v := by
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
        obtain ⟨hval, hlt⟩ := exactIs_sound hg hcd ha hx'
        refine ⟨?_, hlt⟩
        rw [den_wvar μ cd noLoops _ body (ctx_node hc hn)]
        have hne : j ≠ size := by omega
        simp only [loopEnv, hne, if_false]
        rw [nth_map _ init j x hx, ← hval]
      · cases h
    · cases h
  · rename_i k
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hx⟩ := h
    obtain ⟨hval, hlt⟩ := exactIs_sound hg hcd ha hx
    show v = loopEnv k _ (den μ cd L env g count) k ∧ v < W
    simp only [loopEnv, if_true]
    exact ⟨hval, hlt⟩
  · cases h

/-- ENTRY. The state before the loop is the loop-head state for the initial
    values, with as many turns left as node `count` says. -/
theorem entry_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) (hcd : ∀ o, cd o < W)
    {init : List Nat} {size count : Nat} {before head : CState} {m : Machine}
    (h : entryOk μ cg c init size count before head = true) (hm : StateOk μ cd L env g before m) :
    StateOk μ cd noLoops (loopEnv size (init.map (den μ cd L env g)) (den μ cd L env g count)) body head m := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotEntry_sound hg hc hcd) _ _ _ hslots mst, ?_⟩
  exact memOk_lits _ _ hlits (memOk_sub hsame mmem)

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
    | some (.wloop b' count' init' j'), some (.wvar j) =>
      decide (b' = b) && decide (count' = count) && decide (init' = init) && decide (j' = j) &&
        decide (j < size) && allBelowB o init && decide (count < o)
    | _, _ => false
  | _, _ => false

def exitOk (cg c : Ctx) (b count : Nat) (init : List Nat) (size : Nat) (done after : CState) : Bool :=
  decide (after.pc = done.pc) && all2 (slotExit cg c b count init size) after.tags done.tags &&
    memSub after.mem done.mem && memLits after.mem

theorem slotExit_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = turns μ cd body next size r σ) (a e : Tag) (v : Nat)
    (h : slotExit cg c b count init size a e = true)
    (he : TagOk μ cd noLoops
      (loopEnv size (turns μ cd body next size (den μ cd L env g count) (init.map (den μ cd L env g))) 0) body e v) :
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
      rw [den_wvar μ cd noLoops _ body (ctx_node hc hvj)] at hval
      have hne : j' ≠ size := by omega
      simp only [loopEnv, hne, if_false] at hval
      rw [den_wloop μ cd L env g (ctx_node hg ho) hco (allBelowB_sound _ hbelow), hL]
      exact hval
    · cases h
  · cases h

/-- EXIT. The body's state when no turns are left is the kernel's state after
    the loop: the slots that held the loop's state hold its `loop` nodes. -/
theorem exit_transfer {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = turns μ cd body next size r σ) {done after : CState} {m : Machine}
    (h : exitOk cg c b count init size done after = true)
    (hm : StateOk μ cd noLoops
      (loopEnv size (turns μ cd body next size (den μ cd L env g count) (init.map (den μ cd L env g))) 0) body done m) :
    StateOk μ cd L env g after m := by
  simp only [exitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotExit_sound hg hc hL) _ _ _ hslots mst, ?_⟩
  exact memOk_lits _ _ hlits (memOk_sub hsame mmem)

end Adder
