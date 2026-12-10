/-
Loops and functions whose state holds arrays in regions of memory.

A body's view has its own parameters and the regions of the view around
it (`withRegs`): where a region starts and how many words it is does not
change from view to view. Going into a loop, from one turn to the next,
out of a loop, into a function laid where it is called and out of it are
each a state read in another view (`stateView`, over `view_ok` of
`Region.lean`): a slot of the stack against a slot, a region's array
against an array.

`aloop_leaves` is `loop_leaves` of `Loop.lean` for such a state: a turn
may require and may leave, and what the kernel's `turns` end in is what
the exit's state is read with.

Not here: a function reached by a JUMP and left by its return address
(`Call.lean`) does not carry regions, so a function over arrays is laid
where it is called, asks nothing, and its regions are those of its one
caller. An array made inside a body. A loop's count kept in memory.
-/
import Adder.Region
import Adder.Loop

namespace Adder.Kernel

variable {μ : Nat} {Lb : Loops}

/-! ### A view with regions -/

/-- Parameters `e`, with the regions of `E`. -/
def withRegs (E e : Env) : Env := { word := e.word, arr := e.arr, base := E.base, cap := E.cap, kept := E.kept }

theorem evalNode_regs (μ : Nat) (cd : Call) (L : Loops) (E e : Env) (vals : List Nat) (avals : List (List Nat))
    (n : Node) : evalNode μ cd L (withRegs E e) vals avals n = evalNode μ cd L e vals avals n := by
  cases n <;> rfl

theorem evalFrom_regs (μ : Nat) (cd : Call) (L : Loops) (E e : Env) :
    ∀ (ns : List Node) (acc : List Nat) (aacc : List (List Nat)),
      evalFrom μ cd L (withRegs E e) ns acc aacc = evalFrom μ cd L e ns acc aacc
  | [], _, _ => rfl
  | n :: ns, acc, aacc => by
      simp only [evalFrom, evalNode_regs]
      exact evalFrom_regs μ cd L E e ns _ _

/-- No node reads where a region lies. -/
theorem den_regs (μ : Nat) (cd : Call) (L : Loops) (E e : Env) (g : List Node) (i : Nat) :
    den μ cd L (withRegs E e) g i = den μ cd L e g i := by
  unfold den eval
  rw [evalFrom_regs]

theorem aden_regs (μ : Nat) (cd : Call) (L : Loops) (E e : Env) (g : List Node) (i : Nat) :
    aden μ cd L (withRegs E e) g i = aden μ cd L e g i := by
  unfold aden eval
  rw [evalFrom_regs]

theorem wfails_regs (μ : Nat) (cd : Call) (L : Loops) (E e : Env) (g : List Node) :
    ∀ (reqs : List (Nat × List Nat)), wfails μ cd L (withRegs E e) g reqs = wfails μ cd L e g reqs
  | [] => rfl
  | (x, d) :: reqs => by simp only [wfails, den_regs, wfails_regs μ cd L E e g reqs]

theorem anth_map (f : Nat → List Nat) : ∀ (l : List Nat) (j o : Nat), nth? l j = some o → anth (l.map f) j = f o
  | [], _, _, h => by simp [nth?] at h
  | a :: _, 0, o, h => by
      have : a = o := by simpa [nth?] using h
      subst this
      rfl
  | _ :: l, j + 1, o, h => by
      have h' : nth? l j = some o := by simpa [nth?] using h
      simpa [anth] using anth_map f l j o h'

/-- State `head` is state `back` read in another view: at the same place,
    slot against slot (`rel`), memory against memory (`viewOk`). -/
def stateView (rel : Tag → Tag → Bool) (arrs : Nat → Nat → Bool) (head back : CState) : Bool :=
  decide (head.pc = back.pc) && all2 rel head.tags back.tags && viewOk arrs head.mem back.mem

theorem state_view {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} {arrs : Nat → Nat → Bool} {head back : CState} {m : Machine}
    (hb : env'.base = env.base) (hcp : env'.cap = env.cap)
    (hrel : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v)
    (harr : ∀ a b, arrs a b = true → aden μ' cd L' env' g' a = aden μ cd L env g b)
    (h : stateView rel arrs head back = true) (hm : AState μ cd L env g back m) :
    AState μ' cd L' env' g' head m := by
  simp only [stateView, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, hslots⟩, hview⟩ := h
  obtain ⟨⟨mpc, mst, mmem⟩, hr⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok hb hcp harr hview mmem hr
  exact ⟨⟨by rw [mpc, hpc], all2_rel hrel _ _ _ hslots mst, h1⟩, h2⟩

/-- A relation of slots, with the two tags every change of view takes: a
    word of which nothing is said, for any word that fits, and a word
    kept under a function, as itself. -/
def keptOr (rel : Tag → Tag → Bool) (f b : Tag) : Bool :=
  match f, b with
  | .any, _ => decide (bnd b < W)
  | .kept i, .kept i' => Nat.beq i i'
  | _, _ => rel f b

theorem keptOr_sound {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} (hk : env'.kept = env.kept)
    (hrel : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v) :
    ∀ f a v, keptOr rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v := by
  intro f a v h ha
  unfold keptOr at h
  split at h
  · exact tagOk_lt ha (by simpa using h)
  · rename_i i i'
    have : i = i' := Nat.eq_of_beq_eq_true h
    subst this
    have h1 : v = env.kept i := ha.1
    exact ⟨by rw [hk]; exact h1, ha.2⟩
  · exact hrel f a v h ha

/-- A region's start is where the region is, also as the literal that
    region 0 starts at. -/
theorem baseOf_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg} {mem : Nat → Nat}
    (hr : RegsOk μ cd L env g ws mem) {t : Tag} {v j : Nat} (ht : TagOk μ cd L env g t v)
    (h : baseOf ws t = some j) : v = env.base j ∧ v < W := by
  refine ⟨baseOf_sound hr ht h, ?_⟩
  unfold baseOf at h
  split at h
  · exact ht.2
  · split at h
    · rename_i lo t' hra
      split at h
      · rename_i hlo
        obtain ⟨w, hw, hwp, _⟩ := regionAt_mem 0 ws 0 lo t' hra
        have hf := hr.fit w 0 lo hw hwp
        have h1 := hf.fitsW
        have h2 := hf.base0
        have hv : v = _ := ht
        omega
      · cases h
    · cases h
  · cases h

/-- A relation of slots, with a region's start read from whatever is
    one in the state before. -/
def baseOr (mem : List Seg) (rel : Tag → Tag → Bool) (f a : Tag) : Bool :=
  match f with
  | .addr j => decide (baseOf mem a = some j)
  | _ => rel f a

theorem baseOr_sound {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} {ws : List Seg} {mem : Nat → Nat} (hr : RegsOk μ cd L env g ws mem)
    (hb : env'.base = env.base)
    (hrel : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v) :
    ∀ f a v, baseOr ws rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v := by
  intro f a v h ha
  unfold baseOr at h
  split at h
  · rename_i j
    obtain ⟨h1, h2⟩ := baseOf_ok hr ha (by simpa using h)
    exact ⟨by rw [hb]; exact h1, h2⟩
  · exact hrel f a v h ha

/-! ### A loop's view and its turns -/

/-- A loop's parameters when its state is `σ` and `r` turns are left,
    with the regions of `E`. -/
def aenv (E : Env) (size : Nat) (σ : St) (r : Nat) : Env := withRegs E (loopEnv size σ r)

theorem aenv_apply (E : Env) (size : Nat) (σ : St) (r j : Nat) :
    aenv E size σ r j = if j = size then r else nth σ.words j := rfl

theorem aenv_arr (E : Env) (size : Nat) (σ : St) (r i : Nat) : (aenv E size σ r).arr i = anth σ.arrs i := rfl

/-- The state a turn leaves, where it asks nothing that fails. -/
def aturn (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (size r : Nat) (σ : St) : St :=
  ⟨B.next.map (den μ cd inner (loopEnv size σ r) B.nodes), B.anext.map (aden μ cd inner (loopEnv size σ r) B.nodes)⟩

/-- A turn of a body that asks only that nodes are not zero. -/
theorem turn_asks (μ : Nat) (cd : Call) (inner : Loops) (B : Body) {reqs : List (Nat × List Nat)}
    (hreq : B.requires = upReqs reqs) (r : Nat) (σ : St) :
    turn μ cd inner B r σ =
      match wfails μ cd inner (loopEnv B.next.length σ r) B.nodes reqs with
      | some d => .fail d
      | none =>
        match B.stop with
        | none => .go (aturn μ cd inner B B.next.length r σ)
        | some s =>
          if den μ cd inner (loopEnv B.next.length σ r) B.nodes s = 0 then .go (aturn μ cd inner B B.next.length r σ)
          else .stop (aturn μ cd inner B B.next.length r σ) := by
  simp only [turn, hreq, firstFailure_wfails]
  rfl

theorem aturn_goes {cd : Call} {B : Body} {reqs : List (Nat × List Nat)} (hreq : B.requires = upReqs reqs)
    {E : Env} {r : Nat} {σ : St} (hh : Held μ cd Lb (aenv E B.next.length σ r) B.nodes reqs)
    (hs : Stops μ cd Lb (aenv E B.next.length σ r) B.nodes B.stop false) :
    turn μ cd Lb B r σ = .go (aturn μ cd Lb B B.next.length r σ) := by
  have h1 : wfails μ cd Lb (loopEnv B.next.length σ r) B.nodes reqs = none := by
    rw [← wfails_regs μ cd Lb E]
    exact wfails_held hh
  rw [turn_asks μ cd Lb B hreq, h1]
  cases hst : B.stop with
  | none => rfl
  | some s =>
    rw [hst] at hs
    have hz : den μ cd Lb (loopEnv B.next.length σ r) B.nodes s = 0 := by
      rw [← den_regs μ cd Lb E]
      exact hs
    simp only [hz, if_true]

theorem aturn_stops {cd : Call} {B : Body} {reqs : List (Nat × List Nat)} (hreq : B.requires = upReqs reqs)
    {E : Env} {r : Nat} {σ : St} (hh : Held μ cd Lb (aenv E B.next.length σ r) B.nodes reqs)
    (hs : Stops μ cd Lb (aenv E B.next.length σ r) B.nodes B.stop true) :
    turn μ cd Lb B r σ = .stop (aturn μ cd Lb B B.next.length r σ) := by
  have h1 : wfails μ cd Lb (loopEnv B.next.length σ r) B.nodes reqs = none := by
    rw [← wfails_regs μ cd Lb E]
    exact wfails_held hh
  rw [turn_asks μ cd Lb B hreq, h1]
  cases hst : B.stop with
  | none =>
    rw [hst] at hs
    cases hs
  | some s =>
    rw [hst] at hs
    have hnz : ¬ den μ cd Lb (loopEnv B.next.length σ r) B.nodes s = 0 := by
      rw [← den_regs μ cd Lb E]
      exact hs
    simp only [hnz, if_false]

theorem aturn_fails {cd : Call} {B : Body} {reqs : List (Nat × List Nat)} (hreq : B.requires = upReqs reqs)
    {E : Env} {r : Nat} {σ : St} {data : List Nat}
    (hf : FailsAt μ cd Lb (aenv E B.next.length σ r) B.nodes reqs data) : turn μ cd Lb B r σ = .fail data := by
  have h1 : wfails μ cd Lb (loopEnv B.next.length σ r) B.nodes reqs = some data := by
    rw [← wfails_regs μ cd Lb E]
    exact wfails_failsAt hf
  rw [turn_asks μ cd Lb B hreq, h1]

/-! ### From one turn to the next, and out by a turn that stops -/

/-- Array node `a` of the head against array node `b` a turn leaves: `a`
    is a component of the state, and `b` is what the turn makes of it. -/
def arrTurn (c : Ctx) (anext : List Nat) (a b : Nat) : Bool :=
  match c.node a with
  | some (.avar i) => decide (nth? anext i = some b)
  | _ => false

/-- The same of a length: what the turn makes of the component is as
    long as array node `a'`. -/
def lenTurn (c : Ctx) (anext : List Nat) (a a' : Nat) : Bool :=
  match c.node a with
  | some (.avar i) =>
    (match nth? anext i with
      | some o => sameLen c o a'
      | none => false)
  | _ => false

/-- A slot one turn later, `f`, against the slot `b` a turn leaves on a
    path that knows `K`: a component is what the turn makes of it there,
    the counter one less, a literal, a calldata word and a region's start
    the same, and a length that of what the turn makes of its array. -/
def aslotTurn (μ : Nat) (c : Ctx) (next anext : List Nat) (size : Nat) (K : List (Nat × Bool)) (fuel : Nat)
    (f b : Tag) : Bool :=
  match f, b with
  | .lit x, .lit y => x == y
  | .word x, .word y => x == y
  | .exact k, .pred k' => k == size && k' == size
  | .addr j, .addr j' => j == j'
  | .len a, .len a' => lenTurn c anext a a'
  | .is vj, l =>
    (match c.node vj with
      | some (.wvar j) =>
        decide (j < size) &&
          (match nth? next j with
            | some o => isUnder μ c K fuel l o
            | none => false)
      | _ => false)
  | _, _ => false

theorem arrTurn_sound {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat} {σ : St}
    (a b : Nat) (h : arrTurn c B.anext a b = true) :
    aden μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes a =
      aden μ cd Lb (aenv E size σ (r + 1)) B.nodes b := by
  unfold arrTurn at h
  split at h
  · rename_i i hn
    have hnx : nth? B.anext i = some b := by simpa using h
    rw [aden_avar μ cd Lb _ B.nodes (ctx_node hc hn)]
    show anth (B.anext.map (aden μ cd Lb (loopEnv size σ (r + 1)) B.nodes)) i = _
    rw [anth_map _ B.anext i b hnx]
    exact (aden_regs μ cd Lb E _ B.nodes b).symm
  · cases h

theorem lenTurn_sound {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat} {σ : St}
    {a a' : Nat} (h : lenTurn c B.anext a a' = true) :
    (aden μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes a).length =
      (aden μ cd Lb (aenv E size σ (r + 1)) B.nodes a').length := by
  unfold lenTurn at h
  split at h
  · rename_i i hn
    split at h
    · rename_i o hnx
      have e : arrTurn c B.anext a o = true := by simp [arrTurn, hn, hnx]
      rw [arrTurn_sound hc a o e]
      exact sameLen_sound hc h
    · cases h
  · cases h

theorem aslotTurn_sound [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env}
    {size r : Nat} {σ : St} {K : List (Nat × Bool)} {fuel : Nat}
    (hK : Known μ cd Lb (aenv E size σ (r + 1)) B.nodes K) (f b : Tag) (v : Nat)
    (h : aslotTurn μ c B.next B.anext size K fuel f b = true)
    (hb : TagOk μ cd Lb (aenv E size σ (r + 1)) B.nodes b v) :
    TagOk μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes f v := by
  unfold aslotTurn at h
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
  · rename_i k k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hb
    simp only [aenv_apply, if_true] at h1 h2
    refine ⟨?_, by omega⟩
    simp only [aenv_apply, if_true]
    omega
  · rename_i j j'
    have : j = j' := by simpa using h
    subst this
    exact hb
  · rename_i a a'
    exact ⟨by rw [lenTurn_sound hc h]; exact hb.1, hb.2⟩
  · rename_i vj l
    split at h
    · rename_i j hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hj, h⟩ := h
      split at h
      · rename_i o hnext
        obtain ⟨hval, hlt⟩ := isUnder_sound hc hK h hb
        refine ⟨?_, hlt⟩
        rw [den_wvar μ cd Lb _ B.nodes (ctx_node hc hn), aenv_apply, if_neg (by omega)]
        show v = nth (B.next.map (den μ cd Lb (loopEnv size σ (r + 1)) B.nodes)) j
        rw [nth_map _ B.next j o hnext]
        exact hval.trans (den_regs μ cd Lb E _ B.nodes o)
      · cases h
    · cases h
  · cases h

/-- The body's end state is the loop-head state, one turn later. -/
def astepOk (μ : Nat) (c : Ctx) (next anext : List Nat) (size : Nat) (head back : CState) : Bool :=
  stateView (keptOr (aslotTurn μ c next anext size [] 0)) (arrTurn c anext) head back

theorem astep_transfer [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env}
    {size r : Nat} {σ : St} {head back : CState} {m : Machine}
    (h : astepOk μ c B.next B.anext size head back = true)
    (hb : AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m) :
    AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes head m :=
  state_view (env := aenv E size σ (r + 1)) (env' := aenv E size (aturn μ cd Lb B size (r + 1) σ) r) rfl rfl
    (keptOr_sound rfl (aslotTurn_sound hc (K := []) trivial)) (arrTurn_sound hc) h hb

/-- LEAVE, with regions: from state `left`, on a path of a turn that
    knows `K`, the code is at the loop's exit with the state the turn
    leaves, and the node that stops the loop is not zero. -/
def aleaveOk (μ : Nat) (c : Ctx) (next anext : List Nat) (size : Nat) (stop : Option Nat) (K : List (Nat × Bool))
    (fuel : Nat) (exit left : CState) : Bool :=
  stateView (keptOr (aslotTurn μ c next anext size K fuel)) (arrTurn c anext) exit left &&
    (match stop with
      | some s => signOf c K fuel s == some true
      | none => false)

theorem aleave_transfer [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env}
    {size r : Nat} {σ : St} {K : List (Nat × Bool)} {fuel : Nat} {exit left : CState} {m : Machine}
    (h : aleaveOk μ c B.next B.anext size B.stop K fuel exit left = true)
    (hK : Known μ cd Lb (aenv E size σ (r + 1)) B.nodes K)
    (hm : AState μ cd Lb (aenv E size σ (r + 1)) B.nodes left m) :
    Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true ∧
      AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m := by
  simp only [aleaveOk, Bool.and_eq_true] at h
  obtain ⟨hview, hdone⟩ := h
  refine ⟨?_, state_view (env := aenv E size σ (r + 1)) (env' := aenv E size (aturn μ cd Lb B size (r + 1) σ) r)
    rfl rfl (keptOr_sound rfl (aslotTurn_sound hc hK)) (arrTurn_sound hc) hview hm⟩
  split at hdone
  · rename_i s hst
    rw [hst]
    have hsign : signOf c K fuel s = some true := by simpa using hdone
    exact signOf_sound hc hK fuel s hsign
  · cases hdone

/-- LEAVES, with regions: `loop_leaves` for a state that holds arrays. -/
theorem aloop_leaves [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = upReqs reqs) {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat}
    (hsize : B.next.length = size)
    (hfork : aforkOk μ c nF head size taken exit wF = true)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      (∀ m', Held μ cd Lb (aenv E size σ (r + 1)) B.nodes reqs →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' → Q m') →
      (∀ m', Held μ cd Lb (aenv E size σ (r + 1)) B.nodes reqs →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m' → Q m') →
      (∀ data, FailsAt μ cd Lb (aenv E size σ (r + 1)) B.nodes reqs data → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size head back = true) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ r) B.nodes head m →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m
  | 0, σ, m, hm, k, _ => by
      refine afork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k σ 0 m' rfl hm')
      simp [aenv_apply] at hne
  | r + 1, σ, m, hm, k, kf => by
      subst hsize
      refine afork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz' => ?_)
      · refine hbody r σ m' hm' (fun m'' hh hs hm'' => ?_) (fun m'' hh hs hm'' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (aturn_goes hreq hh hs)
          exact aloop_leaves hc hQ hreq rfl hfork hbody hstep r _ m'' (astep_transfer hc hstep hm'')
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (aturn_stops hreq hh hs)) hm''
        · exact kf data (turns_fail μ cd Lb _ r _ data (aturn_fails hreq hf))
      · simp [aenv_apply] at hz'

/-! ### What lies under a loop or a function -/

theorem nth_of_nth? : ∀ (l : List Nat) (i v : Nat), nth? l i = some v → nth l i = v
  | [], _, _, h => by simp [nth?] at h
  | a :: _, 0, v, h => by
      have : a = v := by simpa [nth?] using h
      simpa [nth] using this
  | _ :: l, i + 1, v, h => by
      have h' : nth? l i = some v := by simpa [nth?] using h
      simpa [nth] using nth_of_nth? l i v h'

/-- The function's first slots against those before it: `kept p` at
    place `p` takes whatever word lies there, where it fits. -/
def enterTags (rel : Tag → Tag → Bool) : Nat → List Tag → List Tag → Bool
  | _, [], [] => true
  | p, f :: fs, a :: as =>
    (match f with
      | .kept i => Nat.beq i p && decide (bnd a < W)
      | _ => rel f a) && enterTags rel (p + 1) fs as
  | _, _, _ => false

theorem enterTags_sound {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} {ks : Nat → Nat} (hk : env'.kept = ks)
    (hrel : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v) :
    ∀ (p : Nat) (fs as : List Tag) (st : List Nat), enterTags rel p fs as = true →
      Rel (TagOk μ cd L env g) as st → (∀ i, ks (p + i) = nth st i) → Rel (TagOk μ' cd L' env' g') fs st
  | _, [], [], [], _, _, _ => by simp [Rel]
  | _, [], [], _ :: _, _, h, _ => by simp [Rel] at h
  | _, [], _ :: _, _, h, _, _ => by simp [enterTags] at h
  | _, _ :: _, [], _, h, _, _ => by simp [enterTags] at h
  | _, _ :: _, _ :: _, [], _, h, _ => by simp [Rel] at h
  | p, f :: fs, a :: as, v :: st, h, hr, hks => by
      simp only [enterTags, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, enterTags_sound hk hrel (p + 1) fs as st h2 hr.2 (fun i => ?_)⟩
      · split at h1
        · rename_i i
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have e : i = p := Nat.eq_of_beq_eq_true h1.1
          subst e
          have hv := hks 0
          simp only [Nat.add_zero, nth] at hv
          exact ⟨by rw [hk, hv], tagOk_lt hr.1 h1.2⟩
        · exact hrel f a v h1 hr.1
      · have hv := hks (i + 1)
        rw [show p + 1 + i = p + (i + 1) by omega, hv]
        rfl

/-- The slots after a call against the function's last: a word kept
    under the function has the tag it had before, a word of which nothing
    is said is any that fits. -/
def backTags (rel : Tag → Tag → Bool) (before : List Tag) : List Tag → List Tag → Bool
  | [], [] => true
  | a :: as, e :: es =>
    (match e with
      | .kept i => decide (nth? before i = some a)
      | _ =>
        match a with
        | .any => decide (bnd e < W)
        | _ => rel a e) && backTags rel before as es
  | _, _ => false

theorem backTags_sound {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} {before : List Tag}
    (hbefore : ∀ i t, nth? before i = some t → TagOk μ cd L env g t (env'.kept i))
    (hrel : ∀ a e v, rel a e = true → TagOk μ' cd L' env' g' e v → TagOk μ cd L env g a v) :
    ∀ (as es : List Tag) (st : List Nat), backTags rel before as es = true →
      Rel (TagOk μ' cd L' env' g') es st → Rel (TagOk μ cd L env g) as st
  | [], [], [], _, _ => by simp [Rel]
  | [], [], _ :: _, _, h => by simp [Rel] at h
  | [], _ :: _, _, h, _ => by simp [backTags] at h
  | _ :: _, [], _, h, _ => by simp [backTags] at h
  | _ :: _, _ :: _, [], _, h => by simp [Rel] at h
  | a :: as, e :: es, v :: st, h, hr => by
      simp only [backTags, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, backTags_sound hbefore hrel as es st h2 hr.2⟩
      split at h1
      · rename_i i
        have hv : v = env'.kept i := hr.1.1
        rw [hv]
        exact hbefore i a (by simpa using h1)
      · split at h1
        · exact tagOk_lt hr.1 (by simpa using h1)
        · exact hrel a e v h1 hr.1

/-! ### Into a loop -/

/-- Array node `a` of a body against array node `b` of what is around
    it: `a` is the parameter that starts as `b`. -/
def arrEntry (c : Ctx) (ainit : List Nat) (a b : Nat) : Bool :=
  match c.node a with
  | some (.avar i) => decide (nth? ainit i = some b)
  | _ => false

/-- A slot of the state before a loop or a function, `a`, against the
    slot `f` of the state it starts in: a component starts as exactly the
    node `init` names, the counter as exactly node `count` where there is
    one, and a length is that of the array its parameter starts as. -/
def aslotEntry (μ : Nat) (cg c : Ctx) (init ainit : List Nat) (size : Nat) (count : Option Nat) (f a : Tag) : Bool :=
  match f with
  | .lit x =>
    (match a with
      | .lit y => x == y
      | _ => false)
  | .word x =>
    (match a with
      | .word y => x == y
      | _ => false)
  | .is vj =>
    (match c.node vj with
      | some (.wvar j) =>
        (match nth? init j with
          | some x => decide (j < size) && exactIs μ cg a x
          | none => false)
      | _ => false)
  | .exact k =>
    (match count with
      | some cn => k == size && exactIs μ cg a cn
      | none => false)
  | .addr j =>
    (match a with
      | .addr j' => j == j'
      | _ => false)
  | .len x =>
    (match c.node x with
      | some (.avar i) =>
        (match nth? ainit i with
          | some o => lenIs μ cg a o
          | none => false)
      | _ => false)
  | _ => false

theorem arrEntry_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {ainit : List Nat} {e : Env} {E : Env} {avals : Nat → List Nat} (he : e.arr = fun i => anth (ainit.map avals) i)
    (a b : Nat) (h : arrEntry c ainit a b = true) : aden μ cd Lb (withRegs E e) body a = avals b := by
  unfold arrEntry at h
  split at h
  · rename_i i hn
    have hnx : nth? ainit i = some b := by simpa using h
    rw [aden_avar μ cd Lb _ body (ctx_node hc hn)]
    show e.arr i = _
    rw [he]
    exact anth_map _ ainit i b hnx
  · cases h

/-- A slot that is no counter's, into a view whose word parameters are
    the nodes `init` and whose arrays the nodes `ainit`. -/
theorem aslotEntry_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {size : Nat} {count : Option Nat} {e : Env}
    (hw : ∀ j, j < size → e j = nth (init.map (den μ cd L env g)) j)
    (ha : e.arr = fun i => anth (ainit.map (aden μ cd L env g)) i)
    (hcount : ∀ cn, count = some cn → e size = den μ cd L env g cn)
    {E' : Env} (hbE : E'.base = env.base)
    (f a : Tag) (v : Nat) (h : aslotEntry μ cg c init ainit size count f a = true)
    (hv : TagOk μ cd L env g a v) : TagOk μ cd Lb (withRegs E' e) body f v := by
  unfold aslotEntry at h
  split at h
  · rename_i x
    split at h
    · rename_i y
      have hv' : v = y := hv
      have : x = y := by simpa using h
      subst this
      exact hv'
    · cases h
  · rename_i x
    split at h
    · rename_i y
      have hv' : v = cd y := hv
      have : x = y := by simpa using h
      subst this
      exact hv'
    · cases h
  · rename_i vj
    split at h
    · rename_i j hn
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hval, hlt⟩ := exactIs_sound hg hv h.2
        refine ⟨?_, hlt⟩
        rw [den_wvar μ cd Lb _ body (ctx_node hc hn)]
        show v = e j
        rw [hw j h.1, nth_map _ init j x hx]
        exact hval
      · cases h
    · cases h
  · rename_i k
    split at h
    · rename_i cn
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hex⟩ := h
      obtain ⟨hval, hlt⟩ := exactIs_sound hg hv hex
      refine ⟨?_, hlt⟩
      show v = e k
      rw [hcount cn rfl]
      exact hval
    · cases h
  · rename_i j
    split at h
    · rename_i j'
      have : j = j' := by simpa using h
      subst this
      exact ⟨by show v = E'.base j; rw [hbE]; exact hv.1, hv.2⟩
    · cases h
  · rename_i x
    split at h
    · rename_i i hn
      split at h
      · rename_i o hnx
        obtain ⟨hval, hlt⟩ := lenIs_sound hg hv h
        have e1 : arrEntry c ainit x o = true := by simp [arrEntry, hn, hnx]
        refine ⟨?_, hlt⟩
        rw [arrEntry_sound hc ha x o e1]
        exact hval
      · cases h
    · cases h
  · cases h

/-- The state before a loop is the loop-head state for what the loop
    starts from, with as many turns left as node `count` says. -/
def aentryOk (μ : Nat) (cg c : Ctx) (init ainit : List Nat) (size count : Nat) (before head : CState) : Bool :=
  decide (head.pc = before.pc) &&
    enterTags (baseOr before.mem (aslotEntry μ cg c init ainit size (some count))) 0 head.tags before.tags &&
    viewOk (arrEntry c ainit) head.mem before.mem

theorem aentry_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {size count : Nat} {before head : CState}
    {m : Machine} (h : aentryOk μ cg c init ainit size count before head = true)
    (hm : AState μ cd L env g before m) :
    AState μ cd Lb
      (aenv { env with kept := fun i => nth m.stack i } size
        ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) body
      head m := by
  simp only [aentryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (env := env)
    (env' := aenv { env with kept := fun i => nth m.stack i } size
      ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) rfl rfl
    (fun a b hab => arrEntry_sound
      (e := loopEnv size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      hc rfl a b hab) hview mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  exact enterTags_sound (ks := fun i => nth m.stack i)
    (env' := aenv { env with kept := fun i => nth m.stack i } size
      ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) rfl
    (baseOr_sound
      (env' := aenv { env with kept := fun i => nth m.stack i } size
        ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      hr rfl (aslotEntry_sound
      (e := loopEnv size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      (E' := { env with kept := fun i => nth m.stack i }) (count := some count) hg hc
      (fun j hj => by
        show (if j = size then _ else _) = _
        rw [if_neg (by omega)])
      rfl
      (fun cn hcn => by
        cases hcn
        show (if size = size then _ else _) = _
        rw [if_pos rfl])
      rfl))
    0 _ _ _ htags mst (fun i => by rw [Nat.zero_add])

/-! ### Out of a loop -/

theorem den_aloop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat}
    {init ainit : List Nat} (h : nodeAt g r = some (.loop b count init ainit (.word j))) (hcount : count < r)
    (hinit : allBelow r init) (hainit : allBelow r ainit) :
    den μ cd L env g r =
      nth (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩).words j := by
  rw [den_eq μ cd L env g r _ h ⟨hcount, hinit, hainit⟩]
  rfl

theorem aden_aloop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat}
    {init ainit : List Nat} (h : nodeAt g r = some (.loop b count init ainit (.arr j))) (hcount : count < r)
    (hinit : allBelow r init) (hainit : allBelow r ainit) :
    aden μ cd L env g r =
      anth (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩).arrs j := by
  rw [aden_eq μ cd L env g r _ h ⟨hcount, hinit, hainit⟩]
  rfl

/-- Array node `a` after a loop against array node `e` of its body at
    the exit: `a` is the kernel's `loop` node for the component `e` is. -/
def arrExit (cg c : Ctx) (b count : Nat) (init ainit : List Nat) (a e : Nat) : Bool :=
  match cg.node a, c.node e with
  | some (.loop b' count' init' ainit' (.arr i')), some (.avar i) =>
    decide (b' = b ∧ count' = count ∧ init' = init ∧ ainit' = ainit ∧ i' = i ∧ count < a) &&
      allBelowB a init && allBelowB a ainit
  | _, _ => false

/-- A slot of the state after the loop, `a`, against the body's at the
    exit, `e`. -/
def aslotExit (cg c : Ctx) (b count : Nat) (init ainit : List Nat) (size : Nat) (a e : Tag) : Bool :=
  match a, e with
  | .lit x, .lit y => x == y
  | .word x, .word y => x == y
  | .is o, .is vj =>
    (match cg.node o, c.node vj with
      | some (.loop b' count' init' ainit' (.word j')), some (.wvar j) =>
        decide (b' = b ∧ count' = count ∧ init' = init ∧ ainit' = ainit ∧ j' = j ∧ j < size ∧ count < o) &&
          allBelowB o init && allBelowB o ainit
      | _, _ => false)
  | .addr j, .addr j' => j == j'
  | .len x, .len y => arrExit cg c b count init ainit x y
  | _, _ => false

theorem arrExit_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {b count size r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {E' : Env} (a e : Nat) (h : arrExit cg c b count init ainit a e = true) :
    aden μ cd L env g a = aden μ cd Lb (aenv E' size σ' r') body e := by
  unfold arrExit at h
  split at h
  · rename_i b' count' init' ainit' i' i ha he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, hco⟩, hbi⟩, hba⟩ := h
    rw [aden_aloop μ cd L env g (ctx_node hg ha) hco (allBelowB_sound _ hbi) (allBelowB_sound _ hba), hL,
      aden_avar μ cd Lb _ body (ctx_node hc he)]
    rfl
  · cases h

theorem aslotExit_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {b count size r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {E' : Env} (hbE : E'.base = env.base)
    (a e : Tag) (v : Nat) (h : aslotExit cg c b count init ainit size a e = true)
    (he : TagOk μ cd Lb (aenv E' size σ' r') body e v) : TagOk μ cd L env g a v := by
  unfold aslotExit at h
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
    · rename_i b' count' init' ainit' j' j ho hvj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, hlt, hco⟩, hbi⟩, hba⟩ := h
      obtain ⟨hval, hw⟩ := he
      refine ⟨?_, hw⟩
      rw [den_wvar μ cd Lb _ body (ctx_node hc hvj), aenv_apply, if_neg (by omega)] at hval
      rw [den_aloop μ cd L env g (ctx_node hg ho) hco (allBelowB_sound _ hbi) (allBelowB_sound _ hba), hL]
      exact hval
    · cases h
  · rename_i j j'
    have : j = j' := by simpa using h
    subst this
    exact ⟨by rw [← hbE]; exact he.1, he.2⟩
  · rename_i x y
    exact ⟨by rw [arrExit_sound hg hc hL (E' := E') x y h]; exact he.1, he.2⟩
  · cases h

def aexitOk (cg c : Ctx) (b count : Nat) (init ainit : List Nat) (size : Nat) (before done after : CState) : Bool :=
  decide (after.pc = done.pc) &&
    backTags (aslotExit cg c b count init ainit size) before.tags after.tags done.tags &&
    viewOk (arrExit cg c b count init ainit) after.mem done.mem

/-- EXIT, with regions, of a loop that ended in the state `σ'`: what lay
    on the stack in state `before`, where the loop was entered, is as it
    was. -/
theorem aexit_at {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {b count size r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {before done after : CState} {m0 m : Machine}
    (h : aexitOk cg c b count init ainit size before done after = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (aenv { env with kept := fun i => nth m0.stack i } size σ' r') body done m) :
    AState μ cd L env g after m := by
  simp only [aexitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (env := aenv { env with kept := fun i => nth m0.stack i } size σ' r') (env' := env)
    rfl rfl (arrExit_sound hg hc hL) hview mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  refine backTags_sound (env' := aenv { env with kept := fun i => nth m0.stack i } size σ' r')
    (fun i t ht => ?_) (aslotExit_sound hg hc hL rfl) _ _ _ htags mst
  obtain ⟨v, hv, hR⟩ := rel_nth? _ _ i t hb.1.2.1 ht
  show TagOk μ cd L env g t (nth m0.stack i)
  rw [nth_of_nth? _ i v hv]
  exact hR

/-- Whether the loop a node names failed, as its turns say: any loop. -/
theorem afailure_loop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {x b count : Nat}
    {init ainit : List Nat} {out : Out} (h : nodeAt g x = some (.loop b count init ainit out)) :
    (nodeAt g x).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) =
      (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩).failure := by
  rw [h]
  rfl

theorem aran_done {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x b count : Nat}
    {init ainit : List Nat} {out : Out} (hn : c.node x = some (.loop b count init ainit out)) {σ : St}
    (h : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ) :
    Ran μ cd L env g x := by
  rw [Ran, afailure_loop μ cd L env g (ctx_node hc hn), h]
  rfl

theorem afailed_with {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x b count : Nat}
    {init ainit : List Nat} {out : Out} (hn : c.node x = some (.loop b count init ainit out)) {data : List Nat}
    (h : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ =
      .failed data) : Failed μ cd L env g x data := by
  rw [Failed, afailure_loop μ cd L env g (ctx_node hc hn), h]
  rfl

/-! ### A function laid where it is called

The function's code stands at its one call: no JUMP goes to it and none
comes back. Its view is its arguments' (`fenv`); the state before it is
read in that view, and the state its code ends in is read again in the
caller's, where what it returns are the caller's `call` nodes. Such a
function asks nothing. -/

/-- A function's parameters on arguments `args`, with the regions of `E`
    and the words of `stack` kept: its caller's, where it was entered. -/
def fenv (E : Env) (args : St) (stack : List Nat) : Env :=
  withRegs { E with kept := fun i => nth stack i } (callEnv args)

def aenterOk (μ : Nat) (cg c : Ctx) (args aargs : List Nat) (before first : CState) : Bool :=
  decide (first.pc = before.pc) &&
    enterTags (baseOr before.mem (aslotEntry μ cg c args aargs args.length none)) 0 first.tags before.tags &&
    viewOk (arrEntry c aargs) first.mem before.mem

/-- ENTER. The state before a function is its first state, on the
    arguments the call names; what its caller left on the stack is kept. -/
theorem aenter_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {args aargs : List Nat} {before first : CState} {m : Machine}
    (h : aenterOk μ cg c args aargs before first = true) (hm : AState μ cd L env g before m) :
    AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ m.stack) body first m := by
  simp only [aenterOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (env := env) (env' := fenv env _ m.stack) rfl rfl
    (fun a b hab => arrEntry_sound (e := callEnv ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
      hc rfl a b hab) hview mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  exact enterTags_sound (ks := fun i => nth m.stack i)
    (env' := fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ m.stack) rfl
    (baseOr_sound (env' := fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ m.stack)
      hr rfl (aslotEntry_sound
      (e := callEnv ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
      (E' := { env with kept := fun i => nth m.stack i }) (count := none) hg hc (fun j _ => rfl) rfl
      (fun cn hcn => by cases hcn) rfl))
    0 _ _ _ htags mst (fun i => by rw [Nat.zero_add])

/-- A call of a body that asks nothing returns what its `next` and
    `anext` name. -/
theorem applied_free (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (hreq : B.requires = []) (args : St) :
    applied μ cd inner B args =
      .done ⟨B.next.map (den μ cd inner (callEnv args) B.nodes), B.anext.map (aden μ cd inner (callEnv args) B.nodes)⟩ := by
  simp only [applied, hreq, firstFailure]
  rfl

theorem acalledBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {B : Body}
    (h : bodyAt bodies f = some B) :
    ∀ (n : Nat), f < n → ∀ (args : St),
      (loopsBelow μ cd bodies n).called f args = applied μ cd (loopsBelow μ cd bodies f) B args
  | 0, hf, _ => absurd hf (Nat.not_lt_zero _)
  | n + 1, hf, args => by
      by_cases hn : f = n
      · subst hn
        show (if f = f then _ else _) = _
        rw [if_pos rfl, h]
      · have := acalledBelow_at μ cd h n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hf) hn) args
        show (if f = n then _ else _) = _
        rw [if_neg hn]
        exact this

theorem acalledOf_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {B : Body} (h : bodyAt bodies f = some B)
    (args : St) : (loopsOf μ cd bodies).called f args = applied μ cd (loopsBelow μ cd bodies f) B args :=
  acalledBelow_at μ cd h bodies.length (bodyAt_lt bodies f _ h) args

theorem den_acall (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r f j : Nat} {args aargs : List Nat}
    (h : nodeAt g r = some (.call f args aargs (.word j))) (ha : allBelow r args) (haa : allBelow r aargs) :
    den μ cd L env g r =
      nth (L.called f ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩).words j := by
  rw [den_eq μ cd L env g r _ h ⟨ha, haa⟩]
  rfl

theorem aden_acall (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r f j : Nat} {args aargs : List Nat}
    (h : nodeAt g r = some (.call f args aargs (.arr j))) (ha : allBelow r args) (haa : allBelow r aargs) :
    aden μ cd L env g r =
      anth (L.called f ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩).arrs j := by
  rw [aden_eq μ cd L env g r _ h ⟨ha, haa⟩]
  rfl

/-- Array node `a` after a call against array node `e` of the function:
    `a` is the caller's `call` node for the result `e` is. -/
def arrBack (cg : Ctx) (f : Nat) (args aargs anext : List Nat) (a e : Nat) : Bool :=
  match cg.node a with
  | some (.call f' args' aargs' (.arr i)) =>
    decide (f' = f ∧ args' = args ∧ aargs' = aargs ∧ nth? anext i = some e) && allBelowB a args && allBelowB a aargs
  | _ => false

/-- A slot of the state after the call, `a`, against the function's at
    its end, `e`. -/
def aslotBack (μ : Nat) (cg c : Ctx) (f : Nat) (args aargs next anext : List Nat) (a e : Tag) : Bool :=
  match a with
  | .lit x =>
    (match e with
      | .lit y => x == y
      | _ => false)
  | .word x =>
    (match e with
      | .word y => x == y
      | _ => false)
  | .is o =>
    (match cg.node o with
      | some (.call f' args' aargs' (.word j)) =>
        decide (f' = f ∧ args' = args ∧ aargs' = aargs) && allBelowB o args && allBelowB o aargs &&
          (match nth? next j with
            | some x => exactIs μ c e x
            | none => false)
      | _ => false)
  | .addr j =>
    (match e with
      | .addr j' => j == j'
      | _ => false)
  | .len x =>
    (match e, cg.node x with
      | .len y, some (.call f' args' aargs' (.arr i)) =>
        decide (f' = f ∧ args' = args ∧ aargs' = aargs) && allBelowB x args && allBelowB x aargs &&
          (match nth? anext i with
            | some o => sameLen c o y
            | none => false)
      | _, _ => false)
  | _ => false

theorem arrBack_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg : Ctx} (hg : CtxOk g cg)
    {B : Body} {f : Nat} {args aargs : List Nat} {E : Env} {st : St}
    (hst : st = ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
    (hL : L.called f st =
      .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    (a e : Nat) (h : arrBack cg f args aargs B.anext a e = true) :
    aden μ cd L env g a = aden μ cd Lb (withRegs E (callEnv st)) B.nodes e := by
  unfold arrBack at h
  split at h
  · rename_i f' args' aargs' i ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl, hnx⟩, hbi⟩, hba⟩ := h
    rw [aden_acall μ cd L env g (ctx_node hg ha) (allBelowB_sound _ hbi) (allBelowB_sound _ hba), ← hst, hL,
      aden_regs]
    exact anth_map _ B.anext i e hnx
  · cases h

theorem aslotBack_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat} {st : St}
    (hst : st = ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
    (hL : L.called f st =
      .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {E' : Env} (hbE : E'.base = env.base)
    (a e : Tag) (v : Nat) (h : aslotBack μ cg c f args aargs B.next B.anext a e = true)
    (he : TagOk μ cd Lb (withRegs E' (callEnv st)) B.nodes e v) : TagOk μ cd L env g a v := by
  unfold aslotBack at h
  split at h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = y := he
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = cd y := he
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i o
    split at h
    · rename_i f' args' aargs' j ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl, rfl⟩, hbi⟩, hba⟩, h⟩ := h
      split at h
      · rename_i x hx
        obtain ⟨hval, hlt⟩ := exactIs_sound hc he h
        refine ⟨?_, hlt⟩
        rw [den_acall μ cd L env g (ctx_node hg ho) (allBelowB_sound _ hbi) (allBelowB_sound _ hba), ← hst, hL]
        show v = nth (B.next.map (den μ cd Lb (callEnv st) B.nodes)) j
        rw [nth_map _ B.next j x hx]
        exact hval.trans (den_regs μ cd Lb E' _ B.nodes x)
      · cases h
    · cases h
  · rename_i j
    split at h
    · rename_i j'
      have : j = j' := by simpa using h
      subst this
      exact ⟨by rw [← hbE]; exact he.1, he.2⟩
    · cases h
  · rename_i x
    split at h
    · rename_i y f' args' aargs' i hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨rfl, rfl, rfl⟩, hbi⟩, hba⟩, h⟩ := h
      split at h
      · rename_i o hnx
        refine ⟨?_, he.2⟩
        rw [aden_acall μ cd L env g (ctx_node hg hx) (allBelowB_sound _ hbi) (allBelowB_sound _ hba), ← hst, hL]
        show v = (anth (B.anext.map (aden μ cd Lb (callEnv st) B.nodes)) i).length
        rw [anth_map _ B.anext i o hnx, ← aden_regs μ cd Lb E', sameLen_sound hc h]
        exact he.1
      · cases h
    · cases h
  · cases h

def abackOk (μ : Nat) (cg c : Ctx) (f : Nat) (args aargs next anext : List Nat) (before last after : CState) :
    Bool :=
  decide (after.pc = last.pc) &&
    backTags (aslotBack μ cg c f args aargs next anext) before.tags after.tags last.tags &&
    viewOk (arrBack cg f args aargs anext) after.mem last.mem

/-- BACK. The state a function ends in is its caller's state after the
    call: what it returns are the caller's `call` nodes, and what the
    caller left on the stack is as it was in state `before`. -/
theorem aback_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : ∀ st, L.called f st =
      .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ m0.stack)
      B.nodes last m) :
    AState μ cd L env g after m := by
  simp only [abackOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (env := fenv env _ m0.stack) (env' := env) rfl rfl
    (arrBack_sound hg rfl (hL _)) hview mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  refine backTags_sound (env' := fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ m0.stack)
    (fun i t ht => ?_)
    (aslotBack_sound (E' := { env with kept := fun i => nth m0.stack i }) hg hc rfl (hL _) rfl) _ _ _ htags mst
  obtain ⟨v, hv, hR⟩ := rel_nth? _ _ i t hb.1.2.1 ht
  show TagOk μ cd L env g t (nth m0.stack i)
  rw [nth_of_nth? _ i v hv]
  exact hR

/-! ### Where the regions of a kernel lie

The body a call runs has no parameters; its regions start at `lo` and
follow one another, region `j` as many words as `caps j`. -/

def layBase (lo : Nat) (caps : Nat → Nat) : Nat → Nat
  | 0 => lo
  | k + 1 => layBase lo caps k + 32 * caps k

/-- `noEnv` with the regions laid from `lo` on. -/
def laid (lo : Nat) (caps : Nat → Nat) : Env :=
  { word := fun _ => 0, arr := fun _ => [], base := layBase lo caps, cap := caps }

theorem laid_regs (lo : Nat) (caps : Nat → Nat) : laid lo caps = withRegs (laid lo caps) noEnv := rfl

/-- A node required that is `n < C` holds `n` below `2^32`, where `C` is
    no more: what a new region asks of its length. -/
theorem lt_bound {cd : Call} {L : Loops} {env : Env} {g : List Node} {x n c C : Nat}
    (hx : nodeAt g x = some (.op .lt [n, c])) (hb : allBelowB x [n, c] = true) (hc : nodeAt g c = some (.num C))
    (hC : C ≤ 2 ^ 32) (h : Chosen (den μ cd L env g x) true) : den μ cd L env g n < 2 ^ 32 := by
  have e := den_op μ cd L env g hx (allBelowB_sound _ hb)
  simp only [List.map, Op.eval] at e
  rw [den_num μ cd L env g hc] at e
  have h' : den μ cd L env g x ≠ 0 := h
  by_cases hlt : den μ cd L env g n < C
  · omega
  · rw [e, if_neg hlt] at h'
    exact absurd rfl h'

theorem den_laid (μ : Nat) (cd : Call) (L : Loops) (lo : Nat) (caps : Nat → Nat) (g : List Node) (i : Nat) :
    den μ cd L (laid lo caps) g i = den μ cd L noEnv g i := by
  rw [laid_regs, den_regs]

theorem aden_laid (μ : Nat) (cd : Call) (L : Loops) (lo : Nat) (caps : Nat → Nat) (g : List Node) (i : Nat) :
    aden μ cd L (laid lo caps) g i = aden μ cd L noEnv g i := by
  rw [laid_regs, aden_regs]

theorem outs_laid (μ : Nat) (cd : Call) (L : Loops) (lo : Nat) (caps : Nat → Nat) (g : List Node)
    (outs : List Nat) : outs.map (den μ cd L (laid lo caps) g) = outs.map (den μ cd L noEnv g) :=
  congrArg (fun f => outs.map f) (funext (den_laid μ cd L lo caps g))

theorem outcomeOf_laid (μ : Nat) (cd : Call) (L : Loops) (lo : Nat) (caps : Nat → Nat) (g : List Node)
    (outs : List Nat) (reqs : List Req) :
    outcomeOf μ cd L (laid lo caps) g outs reqs = outcomeOf μ cd L noEnv g outs reqs := by
  unfold outcomeOf eval
  rw [laid_regs, evalFrom_regs]

/-! ### A state read again on a path, and two sides joined -/

/-- `read_under`, with regions: memory is the same. -/
theorem aread_under [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} {fuel : Nat} {s t : CState} {m : Machine}
    (h : readOk μ c K fuel s t = true) (hK : Known μ cd Lb env body K)
    (hm : AState μ cd Lb env body s m) : AState μ cd Lb env body t m := by
  refine ⟨read_under hc h hK hm.1, ?_⟩
  simp only [readOk, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2]
  exact hm.2

/-- `chooseOk` for two sides that remember the same of memory. -/
def achooseOk (μ : Nat) (c : Ctx) (x : Nat) (nz : Bool) (a b : CState) : Bool :=
  chooseOk μ c x nz a b && decide (b.mem = a.mem)

theorem achoose_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {x : Nat} {nz : Bool} (hfact : Chosen (den μ cd L env g x) nz) {a b : CState} {m : Machine}
    (h : achooseOk μ c x nz a b = true) (hm : AState μ cd L env g a m) : AState μ cd L env g b m := by
  simp only [achooseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨choose_sound hc hfact h.1 hm.1, ?_⟩
  rw [h.2]
  exact hm.2

end Adder.Kernel
