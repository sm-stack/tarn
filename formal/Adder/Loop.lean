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
left) and must leave it as it found it.
-/
import Adder.Sound

namespace Adder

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
theorem memOk_nil {cd : Calldata} {L L' : Loops} {env env' : Env} {g g' : List Node} {mem : List (Nat × Nat)}
    (h : MemOk cd L env g [] mem) : MemOk cd L' env' g' [] mem := by
  cases mem with
  | nil => simp [MemOk, Rel]
  | cons _ _ => simp [MemOk, Rel] at h

/-- Every tagged word of memory is a literal. -/
def memLits : List (Nat × Tag) → Bool
  | [] => true
  | (_, .lit _) :: l => memLits l
  | _ => false

/-- Memory of literals says the same under any parameters. -/
theorem memOk_lits {cd : Calldata} {L L' : Loops} {env env' : Env} {g g' : List Node} :
    ∀ (mt : List (Nat × Tag)) (mem : List (Nat × Nat)), memLits mt = true →
      MemOk cd L env g mt mem → MemOk cd L' env' g' mt mem
  | [], mem, _, h => memOk_nil h
  | (_, .lit _) :: _, [], _, h => by simp [MemOk, Rel] at h
  | (o, .lit x) :: mt, (o', v) :: mem, hl, h => by
      have h' : (o = o' ∧ v = x) ∧ MemOk cd L env g mt mem := h
      exact ⟨h'.1, memOk_lits mt mem (by simpa [memLits] using hl) h'.2⟩
  | (_, .val _ _) :: _, _, hl, _ => by simp [memLits] at hl
  | (_, .is _) :: _, _, hl, _ => by simp [memLits] at hl
  | (_, .word _) :: _, _, hl, _ => by simp [memLits] at hl
  | (_, .exact _) :: _, _, hl, _ => by simp [memLits] at hl
  | (_, .pos _) :: _, _, hl, _ => by simp [memLits] at hl
  | (_, .pred _) :: _, _, hl, _ => by simp [memLits] at hl
  | (_, .slot _ _ _ _) :: _, _, hl, _ => by simp [memLits] at hl

/-! ### From one turn to the next -/

/-- A slot of the loop-head state `f` against what the body leaves there, `b`:
    a state slot now holds the node that computes its next value, as a residue
    (`var`) or as the word itself (`wvar`), the counter slot holds one less,
    and a literal is unchanged. -/
def slotStep (c : Ctx) (next : List Nat) (size : Nat) (f b : Tag) : Bool :=
  match f, b with
  | .lit x, .lit y => x == y
  | .word x, .word y => x == y
  | .val vj bf, .val o bb =>
    match c.node vj with
    | some (.var j) => decide (j < size) && decide (nth? next j = some o) && decide (bb ≤ bf)
    | _ => false
  | .is vj, .is o =>
    match c.node vj with
    | some (.wvar j) => decide (j < size) && decide (nth? next j = some o)
    | _ => false
  | .exact k, .pred k' => k == size && k' == size
  | _, _ => false

/-- The body's end state is the loop-head state, one turn later. -/
def stepOk (c : Ctx) (next : List Nat) (size : Nat) (head back : CState) : Bool :=
  decide (back.pc = head.pc) && all2 (slotStep c next size) head.tags back.tags &&
    decide (back.mem = head.mem) && memLits head.mem

theorem slotStep_sound {cd : Calldata} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} (f b : Tag) (v : Nat)
    (h : slotStep c next size f b = true) (hb : TagOk cd noLoops (loopEnv size σ (r + 1)) body b v) :
    TagOk cd noLoops (loopEnv size (turn cd body next size (r + 1) σ) r) body f v := by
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
  · rename_i vj bf o bb
    split at h
    · rename_i j hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hj, hnext⟩, hbound⟩ := h
      obtain ⟨hval, hle⟩ := hb
      refine ⟨?_, Nat.le_trans hle hbound⟩
      rw [den_var cd noLoops _ body (ctx_node hc hn)]
      have hne : j ≠ size := by omega
      simp only [loopEnv, hne, if_false, turn]
      rw [nth_map _ next j o hnext, ← hval, Nat.mod_mod]
    · cases h
  · rename_i vj o
    split at h
    · rename_i j hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hj, hnext⟩ := h
      obtain ⟨hval, hlt⟩ := hb
      refine ⟨?_, hlt⟩
      rw [den_wvar cd noLoops _ body (ctx_node hc hn)]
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

theorem step_transfer {cd : Calldata} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} {head back : CState} {m : Machine}
    (h : stepOk c next size head back = true) (hb : StateOk cd noLoops (loopEnv size σ (r + 1)) body back m) :
    StateOk cd noLoops (loopEnv size (turn cd body next size (r + 1) σ) r) body head m := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hb
  refine ⟨by rw [mpc, hpc], all2_rel (slotStep_sound hc) _ _ _ hslots mst, ?_⟩
  rw [hsame] at mmem
  exact memOk_lits _ _ hlits mmem

/-- LOOP. Three checks of the body, each done once: the head forks on the
    counter, the taken side comes back to the head, and what it brings back is
    the head's state one turn later. Then from the head with `r` turns left
    the machine reaches the exit with the state `r` turns produce. -/
theorem loop_sound {cd : Calldata} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    (hcd : ∀ o, cd o < W) {next : List Nat} {size nF nB : Nat} {head taken exit back : CState}
    {wF wB : List Nat}
    (hfork : forkOk c nF head size taken exit wF = true)
    (hbody : segOk c nB taken back wB = true)
    (hstep : stepOk c next size head back = true) {out : Outcome} :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk cd noLoops (loopEnv size σ r) body head m →
      (∀ m', StateOk cd noLoops (loopEnv size (turns cd body next size r σ) 0) body exit m' →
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
    a state slot starts as the node `init` names, exactly it where the slot
    is a `wvar`, and the counter slot starts as the calldata word at `count`.
    `cg` is the context before the loop. -/
def slotEntry (cg c : Ctx) (init : List Nat) (size count : Nat) (f a : Tag) : Bool :=
  match f with
  | .lit x =>
    match a with
    | .lit y => x == y
    | _ => false
  | .word x =>
    match a with
    | .word y => x == y
    | _ => false
  | .val vj bf =>
    match c.node vj with
    | some (.var j) =>
      match nth? init j with
      | some x => decide (j < size) && tagIs cg a x && decide (bnd a ≤ bf)
      | none => false
    | _ => false
  | .is vj =>
    match c.node vj with
    | some (.wvar j) =>
      match nth? init j with
      | some x => decide (j < size) && exactIs cg a x
      | none => false
    | _ => false
  | .exact k =>
    match a with
    | .word o => k == size && o == count
    | _ => false
  | _ => false

def entryOk (cg c : Ctx) (init : List Nat) (size count : Nat) (before head : CState) : Bool :=
  decide (head.pc = before.pc) && all2 (slotEntry cg c init size count) head.tags before.tags &&
    decide (before.mem = head.mem) && memLits head.mem

theorem slotEntry_sound {cd : Calldata} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) (hcd : ∀ o, cd o < W)
    {init : List Nat} {size count : Nat} (f a : Tag) (v : Nat)
    (h : slotEntry cg c init size count f a = true) (ha : TagOk cd L env g a v) :
    TagOk cd noLoops (loopEnv size (init.map (den cd L env g)) (cd count)) body f v := by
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
  · rename_i vj bf
    split at h
    · rename_i j hn
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hj, hx'⟩, hbound⟩ := h
        obtain ⟨hval, hle⟩ := tagIs_sound hg hcd ha hx'
        refine ⟨?_, Nat.le_trans hle hbound⟩
        rw [den_var cd noLoops _ body (ctx_node hc hn)]
        have hne : j ≠ size := by omega
        simp only [loopEnv, hne, if_false]
        rw [nth_map _ init j x hx, ← hval, Nat.mod_mod]
      · cases h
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
        rw [den_wvar cd noLoops _ body (ctx_node hc hn)]
        have hne : j ≠ size := by omega
        simp only [loopEnv, hne, if_false]
        rw [nth_map _ init j x hx, ← hval]
      · cases h
    · cases h
  · rename_i k
    split at h
    · rename_i o
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv : v = cd o := ha
      show v = loopEnv k _ (cd o) k ∧ v < W
      simp only [loopEnv, if_true]
      exact ⟨hv, by rw [hv]; exact hcd o⟩
    · cases h
  · cases h

/-- ENTRY. The state before the loop is the loop-head state for the initial
    values, with as many turns left as the calldata word at `count` says. -/
theorem entry_transfer {cd : Calldata} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) (hcd : ∀ o, cd o < W)
    {init : List Nat} {size count : Nat} {before head : CState} {m : Machine}
    (h : entryOk cg c init size count before head = true) (hm : StateOk cd L env g before m) :
    StateOk cd noLoops (loopEnv size (init.map (den cd L env g)) (cd count)) body head m := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotEntry_sound hg hc hcd) _ _ _ hslots mst, ?_⟩
  rw [hsame] at mmem
  exact memOk_lits _ _ hlits mmem

/-! ### Out of the loop -/

/-- A slot of the state after the loop, `a`, against the body's state at the
    exit, `e`: state slot `j` is now the kernel's `loop` node for component
    `j` of this loop, or its `wloop` node where the slot is a `wvar`, and a
    literal is unchanged. -/
def slotExit (cg c : Ctx) (b count : Nat) (init : List Nat) (size : Nat) (a e : Tag) : Bool :=
  match a, e with
  | .lit x, .lit y => x == y
  | .word x, .word y => x == y
  | .val o ba, .val vj be =>
    match cg.node o, c.node vj with
    | some (.loop b' count' init' j'), some (.var j) =>
      decide (b' = b) && decide (count' = count) && decide (init' = init) && decide (j' = j) &&
        decide (j < size) && allBelowB o init && decide (be ≤ ba)
    | _, _ => false
  | .is o, .is vj =>
    match cg.node o, c.node vj with
    | some (.wloop b' count' init' j'), some (.wvar j) =>
      decide (b' = b) && decide (count' = count) && decide (init' = init) && decide (j' = j) &&
        decide (j < size) && allBelowB o init
    | _, _ => false
  | _, _ => false

def exitOk (cg c : Ctx) (b count : Nat) (init : List Nat) (size : Nat) (done after : CState) : Bool :=
  decide (after.pc = done.pc) && all2 (slotExit cg c b count init size) after.tags done.tags &&
    decide (done.mem = after.mem) && memLits after.mem

theorem slotExit_sound {cd : Calldata} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = turns cd body next size r σ) (a e : Tag) (v : Nat)
    (h : slotExit cg c b count init size a e = true)
    (he : TagOk cd noLoops
      (loopEnv size (turns cd body next size (cd count) (init.map (den cd L env g))) 0) body e v) :
    TagOk cd L env g a v := by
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
  · rename_i o ba vj be
    split at h
    · rename_i b' count' init' j' j ho hvj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hb, hcount⟩, hinit⟩, hj⟩, hlt⟩, hbelow⟩, hbound⟩ := h
      subst hb hcount hinit hj
      obtain ⟨hval, hle⟩ := he
      refine ⟨?_, Nat.le_trans hle hbound⟩
      rw [den_var cd noLoops _ body (ctx_node hc hvj)] at hval
      have hne : j' ≠ size := by omega
      simp only [loopEnv, hne, if_false] at hval
      rw [den_loop cd L env g (ctx_node hg ho) (allBelowB_sound _ hbelow), hL]
      exact hval
    · cases h
  · rename_i o vj
    split at h
    · rename_i b' count' init' j' j ho hvj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hb, hcount⟩, hinit⟩, hj⟩, hlt⟩, hbelow⟩ := h
      subst hb hcount hinit hj
      obtain ⟨hval, hw⟩ := he
      refine ⟨?_, hw⟩
      rw [den_wvar cd noLoops _ body (ctx_node hc hvj)] at hval
      have hne : j' ≠ size := by omega
      simp only [loopEnv, hne, if_false] at hval
      rw [den_wloop cd L env g (ctx_node hg ho) (allBelowB_sound _ hbelow), hL]
      exact hval
    · cases h
  · cases h

/-- EXIT. The body's state when no turns are left is the kernel's state after
    the loop: the slots that held the loop's state hold its `loop` nodes. -/
theorem exit_transfer {cd : Calldata} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {next init : List Nat} {b count size : Nat}
    (hL : ∀ r σ, L b r σ = turns cd body next size r σ) {done after : CState} {m : Machine}
    (h : exitOk cg c b count init size done after = true)
    (hm : StateOk cd noLoops
      (loopEnv size (turns cd body next size (cd count) (init.map (den cd L env g))) 0) body done m) :
    StateOk cd L env g after m := by
  simp only [exitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hsame⟩, hlits⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotExit_sound hg hc hL) _ _ _ hslots mst, ?_⟩
  rw [hsame] at mmem
  exact memOk_lits _ _ hlits mmem

end Adder
