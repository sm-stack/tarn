/-
Loops and functions whose state holds arrays in regions of memory.

A body's view has its own parameters and the regions of the view around
it (`withRegs`): where a region starts and how many words it is does not
change from view to view. Going into a loop, from one turn to the next,
out of a loop, into a function laid where it is called and out of it are
each a state read in another view (`stateView`, over `view_ok` of
`Region.lean`): a slot of the stack against a slot, a region's array
against an array.

`floop_layout` allows a layout per state and countdown. Its caller must
prove the next complete machine state in that layout. The current
generator uses the constant-layout specialization `floop_leaves`.

`aloop_leaves` is `loop_leaves` of `Loop.lean` for such a state: a turn
may require and may leave, and what the kernel's `turns` end in is what
the exit's state is read with.

Bounds of `Facts.lean` go the same ways. `floop_leaves` is `aloop_leaves`
with bounds that hold at the head of each turn: they are owed where the
loop is entered (`entryOwes`, `entry_bounds`) and by a turn for the next
(`roundOwes`, `round_sound`), and a bound known after the loop is one
the body's bounds give where it ends (`exitOwes`, `exit_bounds`). Into
a function and back: `enter_bounds`, `backOwes`, `back_bounds`. A value
of the view around a body is a `ghost` inside it.

Two sides of a branch meet by `achoose_to` where they remember the same
of memory and differ by the branch's own choices, and else each is read
as what both are (`aread_regions`) on what its way knows, the bytes
below the regions forgotten where the sides wrote them differently. A
way that tested an ISZERO knows of the node under it (`flip_known`).

A shared frame borrows its caller's regions and returns to a literal
address on success. On failure its first refused requirement determines
the revert bytes for the whole invocation.
-/
import Adder.Proof.Facts
import Adder.Proof.RefineArr

namespace Adder.Kernel

variable {μ : Nat} {Lb : Loops}

/-! ### A view with regions -/

/-- Parameters `e`, with the regions of `E`. -/
def withRegs (E e : Env) : Env := { word := e.word, arr := e.arr, base := E.base, cap := E.cap, kept := E.kept, saved := E.saved }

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
  decide (head.pc = back.pc) && all2 rel head.tags back.tags && viewOk arrs head.mem back.mem .same (fun _ => rel)

theorem state_view {μ' : Nat} {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node}
    {rel : Tag → Tag → Bool} {arrs : Nat → Nat → Bool} {head back : CState} {m : Machine}
    (hb : env'.base = env.base) (hcp : env'.cap = env.cap)
    (hs : env'.saved = env.saved)
    (hrel : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ' cd L' env' g' f v)
    (harr : ∀ a b, arrs a b = true → aden μ' cd L' env' g' a = aden μ cd L env g b)
    (h : stateView rel arrs head back = true) (hm : AState μ cd L env g back m) :
    AState μ' cd L' env' g' head m := by
  simp only [stateView, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, hslots⟩, hview⟩ := h
  obtain ⟨⟨mpc, mst, mmem⟩, hr⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (frame := .same) hb hcp harr hs hview (fun _ f a => hrel f a _) mmem hr
  exact ⟨⟨by rw [mpc, hpc], all2_rel hrel _ _ _ hslots mst, h1⟩, h2⟩

/-- Scaling a length by 32 discards a possible word reduction. -/
def scaledAlias (c : Ctx) (a b : Nat) : Bool :=
  match c.node a with
  | some (.anew x z) => decide (x < a ∧ z < a) &&
    match c.node x with
    | some (.alen y) => decide (y < x) && sameLen c y b
    | _ => false
  | _ => false

theorem scaledAlias_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {a b : Nat} (hc : CtxOk g c) (h : scaledAlias c a b = true) :
    32 * (aden μ cd L env g a).length % W = 32 * (aden μ cd L env g b).length % W := by
  unfold scaledAlias at h
  split at h
  · rename_i x z hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlt,h⟩ := h
    split at h
    · rename_i y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [aden_anew μ cd L env g (ctx_node hc hn) hlt.1 hlt.2, List.length_replicate,
        den_alen μ cd L env g (ctx_node hc hy) h.1, sameLen_sound hc h.2, Nat.mul_mod_mod]
    · cases h
  · cases h

/-- A shared length may serve as a word or as an array parameter.
    The existing tag must establish the *unscaled* length. -/
def lengthSlot (μ : Nat) (c : Ctx) (f a : Tag) : Bool :=
  if f = a then true else
    match f with
    | .is n => match c.node n with
      | some (.alen b) => decide (b < n) && lenIs μ c a b
      | _ => false
    | .len b => lenIs μ c a b
    | .off x => match a with
      | .size y =>
        let r := aroot c (y+1) y
        match c.node r with
        | some (.anew n z) => decide (n = x ∧ n < r ∧ z < r)
        | _ => false
      | _ => false
    | .size b => match a with
      | .size x => scaledAlias c x b || scaledAlias c b x
      | _ => false
    | _ => false

def lengthViewOk (μ : Nat) (c : Ctx) (s t : CState) : Bool :=
  decide (s.pc = t.pc ∧ s.mem = t.mem) && all2 (lengthSlot μ c) t.tags s.tags

theorem lengthSlot_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) (f a : Tag) (v : Nat) (hf : lengthSlot μ c f a = true)
    (hv : TagOk μ cd L env g a v) : TagOk μ cd L env g f v := by
  unfold lengthSlot at hf
  split at hf
  · subst f; exact hv
  split at hf
  · split at hf
    · rename_i b hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨he,hw⟩ := lenIs_sound hc hv hf.2
      exact ⟨by rw [den_alen μ cd L env g (ctx_node hc hn) hf.1, ← he, Nat.mod_eq_of_lt hw],hw⟩
    · cases hf
  · exact lenIs_sound hc hv hf
  · split at hf
    · rename_i y _
      dsimp only at hf
      split at hf
      · rename_i n z hn
        obtain ⟨rfl,hx,hz⟩ := of_decide_eq_true hf
        change v = 32 * den μ cd L env g n % W
        change v = 32 * (aden μ cd L env g y).length % W at hv
        rw [← aroot_len hc (y+1) y, aden_anew _ _ _ _ _ (ctx_node hc hn) hx hz,
            List.length_replicate] at hv
        exact hv
      · cases hf
    · cases hf
  · split at hf
    · rcases Bool.or_eq_true_iff.mp hf with h | h
      · exact Eq.trans hv (scaledAlias_sound hc h)
      · exact Eq.trans hv (scaledAlias_sound hc h).symm
    · cases hf
  · cases hf

theorem lengthView_ok [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {s t : CState} {m : Machine} (hc : CtxOk g c)
    (h : lengthViewOk μ c s t = true) (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [lengthViewOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hr⟩,hs⟩ := h
  obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
  refine ⟨⟨mp.trans hp, all2_rel ?_ _ _ _ hs ms, hr ▸ mm⟩, hr ▸ mr⟩
  exact lengthSlot_sound hc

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

/-- Keep the compact direct-test witnesses. Mixed turns
    use the same ordered failure evidence as the enclosing kernel. -/
def nestedReq (qs : List Req) : Option (List Req) :=
  if qs.any (· matches .ran _ | .ranIf ..) then some qs else none

def turnReqs (reqs : List (Nat × List Nat)) : Option (List Req) → List Req
  | none => upReqs reqs
  | some qs => qs

abbrev TurnResult (μ : Nat) (cd : Call) (L : Loops) (e : Env) (B : Body)
    (reqs : List (Nat × List Nat)) (result : Option (List Nat)) : Prop :=
  match nestedReq B.requires, result with
  | none, none => Held μ cd L e B.nodes reqs
  | none, some d => FailsAt μ cd L e B.nodes reqs d
  | some qs, none => Asked μ cd L e B.nodes qs
  | some qs, some d => Refused μ cd L e B.nodes qs d

theorem turn_asks {cd : Call} {B : Body} {reqs : List (Nat × List Nat)}
    (hreq : B.requires = turnReqs reqs (nestedReq B.requires))
    {r : Nat} {σ : St} {E : Env} {result : Option (List Nat)}
    (h : TurnResult μ cd Lb (aenv E B.next.length σ r) B reqs result) :
    turn μ cd Lb B r σ =
      match result with
      | some d => .fail d
      | none =>
        match B.stop with
        | none => .go (aturn μ cd Lb B B.next.length r σ)
        | some s =>
          if den μ cd Lb (loopEnv B.next.length σ r) B.nodes s = 0 then .go (aturn μ cd Lb B B.next.length r σ)
          else .stop (aturn μ cd Lb B B.next.length r σ) := by
  let e := loopEnv B.next.length σ r
  have eq : firstFailure Lb B.nodes (eval μ cd Lb e B.nodes).1 (eval μ cd Lb e B.nodes).2 B.requires = result := by
    unfold TurnResult at h
    cases hn : nestedReq B.requires with
    | none =>
      rw [hn] at hreq h
      rw [hreq, turnReqs, firstFailure_wfails, ← wfails_regs μ cd Lb E]
      cases result with
      | none => exact wfails_held h
      | some d => exact wfails_failsAt h
    | some qs =>
      rw [hn] at hreq h
      rw [hreq, turnReqs]
      cases result with
      | none =>
        have ok := outcomeOf_asked (outs := []) (show Asked μ cd Lb (withRegs E e) B.nodes qs from h)
        simp only [outcomeOf, eval, evalFrom_regs] at ok
        unfold eval
        split at ok <;> first | contradiction | assumption
      | some d =>
        have bad := outcomeOf_refused (outs := []) (show Refused μ cd Lb (withRegs E e) B.nodes qs d from h)
        simp only [outcomeOf, eval, evalFrom_regs] at bad
        unfold eval
        split at bad <;> simp_all only [Outcome.reverts.injEq, reduceCtorEq]
  unfold turn
  dsimp only
  rw [eq]
  cases result <;> rfl

theorem aturn_goes {cd : Call} {B : Body} {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires))
    {E : Env} {r : Nat} {σ : St} (hh : TurnResult μ cd Lb (aenv E B.next.length σ r) B reqs none)
    (hs : Stops μ cd Lb (aenv E B.next.length σ r) B.nodes B.stop false) :
    turn μ cd Lb B r σ = .go (aturn μ cd Lb B B.next.length r σ) := by
  rw [turn_asks hreq hh]
  dsimp only
  cases hst : B.stop with
  | none => rfl
  | some s =>
    rw [hst] at hs
    have hz : den μ cd Lb (loopEnv B.next.length σ r) B.nodes s = 0 := by
      rw [← den_regs μ cd Lb E]
      exact hs
    simp only [hz, ite_true]

theorem aturn_stops {cd : Call} {B : Body} {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires))
    {E : Env} {r : Nat} {σ : St} (hh : TurnResult μ cd Lb (aenv E B.next.length σ r) B reqs none)
    (hs : Stops μ cd Lb (aenv E B.next.length σ r) B.nodes B.stop true) :
    turn μ cd Lb B r σ = .stop (aturn μ cd Lb B B.next.length r σ) := by
  rw [turn_asks hreq hh]
  dsimp only
  cases hst : B.stop with
  | none =>
    rw [hst] at hs
    cases hs
  | some s =>
    rw [hst] at hs
    have hnz : ¬ den μ cd Lb (loopEnv B.next.length σ r) B.nodes s = 0 := by
      rw [← den_regs μ cd Lb E]
      exact hs
    simp only [hnz, ite_false]

theorem aturn_fails {cd : Call} {B : Body} {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires))
    {E : Env} {r : Nat} {σ : St} {data : List Nat}
    (hf : TurnResult μ cd Lb (aenv E B.next.length σ r) B reqs (some data)) : turn μ cd Lb B r σ = .fail data := by
  exact turn_asks hreq hf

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
    simp only [aenv_apply, ite_true] at h1 h2
    refine ⟨?_, by omega⟩
    simp only [aenv_apply, ite_true]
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
        rw [den_wvar μ cd Lb _ B.nodes (ctx_node hc hn), aenv_apply, ite_eq_right (by omega)]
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
  state_view (env := aenv E size σ (r + 1)) (env' := aenv E size (aturn μ cd Lb B size (r + 1) σ) r) rfl rfl rfl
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
    rfl rfl rfl (keptOr_sound rfl (aslotTurn_sound hc hK)) (arrTurn_sound hc) hview hm⟩
  split at hdone
  · rename_i s hst
    rw [hst]
    have hsign : signOf c K fuel s = some true := by simpa using hdone
    exact signOf_sound hc hK fuel s hsign
  · cases hdone

/-- LEAVES, with regions: `loop_leaves` for a state that holds arrays. -/
theorem aloop_preserving [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat}
    (hsize : B.next.length = size)
    (hfork : aforkOk μ c nF head size taken exit wF = true)
    (I : St → Prop)
    (keep : ∀ r σ τ, turn μ cd Lb B r σ = .go τ → I σ → I τ)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine), I σ →
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' → Q m') →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m' → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs (some data) → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size head back = true) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ r) B.nodes head m → I σ →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m
  | 0, σ, m, hm, _, k, _ => by
      refine afork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k σ 0 m' rfl hm')
      simp [aenv_apply] at hne
  | r + 1, σ, m, hm, inv, k, kf => by
      subst hsize
      refine afork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz' => ?_)
      · refine hbody r σ m' inv hm' (fun m'' hh hs hm'' => ?_) (fun m'' hh hs hm'' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (aturn_goes hreq hh hs)
          exact aloop_preserving hc hQ hreq rfl hfork I keep hbody hstep r _ m'' (astep_transfer hc hstep hm'')
            (keep _ _ _ (aturn_goes hreq hh hs) inv)
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (aturn_stops hreq hh hs)) hm''
        · exact kf data (turns_fail μ cd Lb _ r _ data (aturn_fails hreq hf))
      · simp [aenv_apply] at hz'

/-- LEAVES, with regions: `loop_leaves` for a state that holds arrays. -/
theorem aloop_leaves [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat}
    (hsize : B.next.length = size)
    (hfork : aforkOk μ c nF head size taken exit wF = true)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' → Q m') →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m' → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs (some data) → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size head back = true) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ r) B.nodes head m →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m
  := fun r σ m hm => aloop_preserving hc hQ hreq hsize hfork (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun r σ m _ => hbody r σ m) hstep r σ m hm trivial

/-- A nonzero branch fact alone does not imply a one-turn loop. Check
    both the producer and its operand indices in the enclosing graph. -/
theorem booleanCount_one {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {x : Nat} (h : isBit c x = true)
    (hz : Chosen (den μ cd L env g x) true) : den μ cd L env g x = 1 := by
  change den μ cd L env g x ≠ 0 at hz
  exact (isBit_sound (μ := μ) (cd := cd) (L := L) (env := env) hc h).resolve_left hz

/-- On the skipped side nothing changes, even for a fallible body. -/
theorem skippedTurn {cd : Call} {B : Body} {r : Nat} {σ : St} {size : Nat}
    {E : Env} {s : CState} {m : Machine} {inv : List Bound} {ρ : Nat → Nat}
    {Q : Machine → Prop} {code : List Nat} (_ : Back cd code Q)
    (hm : AState μ cd Lb (aenv E size σ r) B.nodes s m)
    (hi : BoundsHold μ cd Lb (aenv E size σ r) B.nodes ρ inv)
    (h : Chosen r false)
    (k : ∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes s m' →
      BoundsHold μ cd Lb (aenv E size σ' r') B.nodes ρ inv → Q m') : Q m := by
  change r = 0 at h
  subst r
  exact k σ 0 m rfl hm hi

/-- The branch selected exactly one turn. Its output layout may differ
    from its input layout because there is no return to the loop head. -/
theorem singleTurn [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (_ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires))
    {size : Nat} {taken exit back : CState} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      BoundsHold μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ inv →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs (some data) → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size exit back = true)
    {n : Nat} {σ : St} {m : Machine}
    (hm : AState μ cd Lb (aenv E size σ n) B.nodes taken m)
    (hi : BoundsHold μ cd Lb (aenv E size σ n) B.nodes ρ inv)
    (hn : n = 1)
    (k : ∀ σ' r' m', turns μ cd Lb B n σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' →
      BoundsHold μ cd Lb (aenv E size σ' r') B.nodes ρ inv → Q m')
    (kf : ∀ data, turns μ cd Lb B n σ = .failed data → X data) : Q m := by
  subst n size
  refine hbody 0 σ m hm hi (fun m' hh hs hb hi' => ?_) (fun data hf => ?_)
  · exact k _ 0 m' (turns_go μ cd Lb _ 0 _ _ (aturn_goes hreq hh hs)) (astep_transfer hc hstep hb) hi'
  · exact kf data (turns_fail μ cd Lb _ 0 _ data (aturn_fails hreq hf))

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
      Rel (TagOk μ cd L env g) as st → (∀ i, i < as.length → ks (p + i) = nth st i) → Rel (TagOk μ' cd L' env' g') fs st
  | _, [], [], [], _, _, _ => by simp [Rel]
  | _, [], [], _ :: _, _, h, _ => by simp [Rel] at h
  | _, [], _ :: _, _, h, _, _ => by simp [enterTags] at h
  | _, _ :: _, [], _, h, _, _ => by simp [enterTags] at h
  | _, _ :: _, _ :: _, [], _, h, _ => by simp [Rel] at h
  | p, f :: fs, a :: as, v :: st, h, hr, hks => by
      simp only [enterTags, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, enterTags_sound hk hrel (p + 1) fs as st h2 hr.2 (fun i hi => ?_)⟩
      · split at h1
        · rename_i i
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have e : i = p := Nat.eq_of_beq_eq_true h1.1
          subst e
          have hv := hks 0 (by simp)
          simp only [Nat.add_zero, nth] at hv
          exact ⟨by rw [hk, hv], tagOk_lt hr.1 h1.2⟩
        · exact hrel f a v h1 hr.1
      · have hv := hks (i + 1) (by simpa using hi)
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
          | some x => decide (j < size) && (exactIs μ cg a x || lengthSlot μ cg (.is x) a)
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
        have eq : TagOk μ cd L env g (.is x) v := by
          rcases Bool.or_eq_true_iff.mp h.2 with hx | hx
          · exact exactIs_sound hg hv hx
          · exact lengthSlot_sound hg _ _ _ hx hv
        obtain ⟨hval, hlt⟩ := eq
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

/-- Indices below the entry height name stack words. Above it they
    name words of entry memory, indexed by byte offset. -/
def savedWords (before : CState) (m : Machine) (i : Nat) : Nat :=
  if i < before.tags.length then nth m.stack i else loadWord m.mem (i - before.tags.length)

theorem savedStack {before : CState} {m : Machine} {i : Nat} {t : Tag}
    (h : nth? before.tags i = some t) : savedWords before m i = nth m.stack i := by
  have bound : ∀ (ts : List Tag) (k : Nat), nth? ts k = some t → k < ts.length := by
    intro ts
    induction ts with
    | nil => intro k; cases k <;> simp [nth?]
    | cons a ts ih =>
      intro k
      cases k with
      | zero => simp
      | succ k => exact fun e => Nat.succ_lt_succ (ih k e)
  exact ite_eq_left (bound _ _ h)

def borrow (before : CState) (rel : Tag → Tag → Bool) (off : Nat) (f a : Tag) : Bool :=
  match f with
  | .kept i => decide (i = before.tags.length + off ∧ bnd a < W)
  | _ => rel f a

theorem borrow_sound {cd : Call} {L : Loops} {env env' : Env} {g body : List Node}
    {before : CState} {m : Machine} {rel : Tag → Tag → Bool}
    (he : env'.kept = savedWords before m)
    (hr : ∀ f a v, rel f a = true → TagOk μ cd L env g a v → TagOk μ cd Lb env' body f v)
    (off : Nat) (f a : Tag) (h : borrow before rel off f a = true)
    (hv : TagOk μ cd L env g a (loadWord m.mem off)) :
    TagOk μ cd Lb env' body f (loadWord m.mem off) := by
  unfold borrow at h
  split at h
  · obtain ⟨rfl, hb⟩ := of_decide_eq_true h
    exact ⟨by rw [he]; simp [savedWords, Nat.not_lt_of_le (Nat.le_add_right before.tags.length off)], tagOk_lt hv hb⟩
  · exact hr f a _ h hv

/-- The state before a loop is the loop-head state for what the loop
    starts from, with as many turns left as node `count` says. -/
def aentryOk (μ : Nat) (cg c : Ctx) (init ainit : List Nat) (size count : Nat) (before head : CState) : Bool :=
  decide (head.pc = before.pc) &&
    enterTags (baseOr before.mem (aslotEntry μ cg c init ainit size (some count))) 0 head.tags before.tags &&
    viewOk (arrEntry c ainit) head.mem before.mem .enter (borrow before (aslotEntry μ cg c init ainit size (some count)))

theorem aentry_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {size count : Nat} {before head : CState}
    {m : Machine} (h : aentryOk μ cg c init ainit size count before head = true)
    (hm : AState μ cd L env g before m) :
    AState μ cd Lb
      (aenv { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved } size
        ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) body
      head m := by
  simp only [aentryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (frame := .enter) (env := env)
    (env' := aenv { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved } size
      ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) rfl rfl
    (fun a b hab => arrEntry_sound
      (e := loopEnv size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      hc rfl a b hab) rfl hview (borrow_sound (m := m) rfl (aslotEntry_sound
      (e := loopEnv size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      (E' := { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved }) (count := some count) hg hc
      (fun j hj => by
        show (if j = size then _ else _) = _
        rw [ite_eq_right (by omega)])
      rfl
      (fun cn hcn => by
        cases hcn
        show (if size = size then _ else _) = _
        rw [ite_eq_left rfl])
      rfl)) mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  exact enterTags_sound (ks := savedWords before m)
    (env' := aenv { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved } size
      ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) rfl
    (baseOr_sound
      (env' := aenv { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved } size
        ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      hr rfl (aslotEntry_sound
      (e := loopEnv size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count))
      (E' := { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved }) (count := some count) hg hc
      (fun j hj => by
        show (if j = size then _ else _) = _
        rw [ite_eq_right (by omega)])
      rfl
      (fun cn hcn => by
        cases hcn
        show (if size = size then _ else _) = _
        rw [ite_eq_left rfl])
      rfl))
    0 _ _ _ htags mst (fun i hi => by rw [Nat.zero_add]; exact ite_eq_left hi)

/-! ### Out of a loop -/

theorem den_aloop (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {r b count j : Nat}
    {init ainit : List Nat} (h : nodeAt g r = some (.loop b count init ainit (.word j))) (hcount : count < r)
    (hinit : allBelow r init) (hainit : allBelow r ainit) :
    den μ cd L env g r =
      nth (L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩).words j := by
  rw [den_eq μ cd L env g r _ h ⟨hcount, hinit, hainit⟩]
  rfl

/-! ### Bounds for derived allocations

A live region witnesses the size even after an in-place update. A
static root can also witness it after a loop has consumed the array.
All arithmetic below is on denotations, independently of the layout. -/

def regionSizeOk (c : Ctx) (s : CState) (n a r p k : Nat) : Bool :=
  decide (c.node n = some (.alen a) ∧ a < n) && holdsLen c s.mem r a && isNum c p k

theorem liveSize_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {s : CState} {m : Machine} {n a r : Nat} (hc : CtxOk g c)
    (h : (decide (c.node n = some (.alen a) ∧ a < n) && holdsLen c s.mem r a) = true)
    (hm : AState μ cd L env g s m) : den μ cd L env g n < 2^32 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨size,_,fit⟩ := holdsLen_sound hc hm.2 h.2
  rw [den_alen μ cd L env g (ctx_node hc h.1.1) h.1.2, size]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) fit.small

theorem capacityBound_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {s : CState} {m : Machine} {n a r p k : Nat} (hc : CtxOk g c)
    (h : (decide (c.node n = some (.alen a) ∧ a < n) && holdsLen c s.mem r a) = true)
    (hp : env.cap r = den μ cd L env g p) (hb : den μ cd L env g p ≤ k)
    (hm : AState μ cd L env g s m) : den μ cd L env g n ≤ k := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [den_alen μ cd L env g (ctx_node hc h.1.1) h.1.2,
    (holdsLen_sound hc hm.2 h.2).1, hp]
  exact Nat.le_trans (Nat.mod_le _ _) hb

theorem inheritedSize_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {s : CState} {m : Machine} {n a r p : Nat} (hc : CtxOk g c)
    (h : (decide (c.node n = some (.alen a) ∧ a < n) && holdsLen c s.mem r a) = true)
    (hp : env.cap r = den μ cd L env g p) (hb : den μ cd L env g p < 2^32)
    (hm : AState μ cd L env g s m) : den μ cd L env g n < 2^32 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [den_alen μ cd L env g (ctx_node hc h.1.1) h.1.2,
    (holdsLen_sound hc hm.2 h.2).1, hp]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb

theorem regionSize_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {s : CState} {m : Machine} {n a r p k : Nat} (hc : CtxOk g c)
    (h : regionSizeOk c s n a r p k = true) (hp : env.cap r = den μ cd L env g p)
    (hm : AState μ cd L env g s m) : den μ cd L env g n ≤ k := by
  simp only [regionSizeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [den_alen μ cd L env g (ctx_node hc h.1.1.1) h.1.1.2,
    (holdsLen_sound hc hm.2 h.1.2).1, hp, isNum_sound hc h.2]
  exact Nat.mod_le _ _

theorem staticSize_ok [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {n k : Nat} (hc : CtxOk g c) (h : lengthSlot μ c (.is n) (.lit k) = true) :
    den μ cd L env g n ≤ k := by
  simp only [lengthSlot, reduceCtorEq, ↓reduceIte] at h
  split at h
  · rename_i a hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have e := lenIs_sound (cd := cd) (L := L) (env := env) hc (t := .lit k) (v := k) rfl h.2
    rw [den_alen μ cd L env g (ctx_node hc hn) h.1, ← e.1]
    exact Nat.mod_le _ _
  · cases h

/-- A run-time allocation may use either operand of AND as its bound. -/
def maskedSizeOk (c : Ctx) (n x y k : Nat) : Bool :=
  decide (c.node n = some (.op .and [x,y]) ∧ x < n ∧ y < n) && (isNum c x k || isNum c y k)

theorem maskedSize_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {n x y k : Nat} (hc : CtxOk g c) (h : maskedSizeOk c n x y k = true) :
    den μ cd L env g n ≤ k := by
  simp only [maskedSizeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [den_op μ cd L env g (ctx_node hc h.1.1) ⟨h.1.2.1,h.1.2.2,trivial⟩]
  simp only [List.map, Op.eval]
  rcases h.2 with e | e
  · rw [isNum_sound hc e]; exact Nat.and_le_left
  · rw [isNum_sound hc e]; exact Nat.and_le_right

theorem sumBound {cd : Call} {L : Loops} {env : Env} {g : List Node} {n x y k d : Nat}
    (hn : nodeAt g n = some (.op .add [x,y])) (hb : allBelowB n [x,y] = true)
    (hx : den μ cd L env g x ≤ k) (hy : den μ cd L env g y ≤ d) :
    den μ cd L env g n ≤ k + d := by
  rw [den_op μ cd L env g hn (allBelowB_sound _ hb)]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add hx hy)

theorem quotientBound {cd : Call} {L : Loops} {env : Env} {g : List Node} {n x y k d : Nat}
    (hn : nodeAt g n = some (.op .div [x,y])) (hb : allBelowB n [x,y] = true)
    (hy : nodeAt g y = some (.num d)) (hx : den μ cd L env g x ≤ k) :
    den μ cd L env g n ≤ k / d := by
  rw [den_op μ cd L env g hn (allBelowB_sound _ hb)]
  simp only [List.map, Op.eval, den_num μ cd L env g hy]
  split
  · exact Nat.zero_le _
  · exact Nat.div_le_div_right hx

theorem remainderBound {cd : Call} {L : Loops} {env : Env} {g : List Node} {n x y d : Nat}
    (hn : nodeAt g n = some (.op .mod [x,y])) (hb : allBelowB n [x,y] = true)
    (hy : nodeAt g y = some (.num d)) : den μ cd L env g n ≤ d - 1 := by
  rw [den_op μ cd L env g hn (allBelowB_sound _ hb)]
  simp only [List.map, Op.eval, den_num μ cd L env g hy]
  split
  · exact Nat.zero_le _
  · rename_i h
    have := Nat.mod_lt (den μ cd L env g x) (Nat.pos_of_ne_zero h)
    omega

theorem differenceBound {cd : Call} {L : Loops} {env : Env} {g : List Node} {n x y k t : Nat}
    (hn : nodeAt g n = some (.op .sub [x,y])) (hb : allBelowB n [x,y] = true)
    (ht : nodeAt g t = some (.op .lt [x,y])) (htb : allBelowB t [x,y] = true)
    (h : Chosen (den μ cd L env g t) false) (hx : den μ cd L env g x ≤ k) :
    den μ cd L env g n ≤ k := by
  change den μ cd L env g t = 0 at h
  rw [den_op μ cd L env g ht (allBelowB_sound _ htb)] at h
  rw [den_op μ cd L env g hn (allBelowB_sound _ hb)]
  simp only [List.map, Op.eval] at h ⊢
  split at h
  · contradiction
  · rw [show den μ cd L env g x + W - den μ cd L env g y =
        den μ cd L env g x - den μ cd L env g y + W by omega, Nat.add_mod_right]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (Nat.sub_le _ _) hx)

def scaledOk (c : Ctx) (n x y d : Nat) : Bool :=
  decide (c.node n = some (.op .mul [x,y]) ∧ x < n ∧ y < n) && isNum c y d

theorem scaled_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {n x y d k : Nat} (hc : CtxOk g c) (h : scaledOk c n x y d = true)
    (hx : den μ cd L env g x ≤ k) : den μ cd L env g n ≤ k * d := by
  simp only [scaledOk, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [den_op μ cd L env g (ctx_node hc h.1.1) ⟨h.1.2.1,h.1.2.2,trivial⟩]
  simp only [List.map, Op.eval, isNum_sound hc h.2]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ hx)

def shiftedOk (c : Ctx) (n x y d : Nat) : Bool :=
  decide (c.node n = some (.op .shl [y,x]) ∧ x < n ∧ y < n ∧ d < 256) && isNum c y d

theorem shifted_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {n x y d k : Nat} (hc : CtxOk g c) (h : shiftedOk c n x y d = true)
    (hx : den μ cd L env g x ≤ k) : den μ cd L env g n ≤ k * 2^d := by
  simp only [shiftedOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn,hx',hy,hd⟩,num⟩ := h
  rw [den_op μ cd L env g (ctx_node hc hn) ⟨hy,hx',trivial⟩]
  simp only [List.map, Op.eval, isNum_sound hc num, ite_eq_left hd]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_right _ hx)

def rangeSizeOk (c : Ctx) (n x y t z u : Nat) : Bool :=
  decide (c.node n = some (.ite t z u) ∧ t < n ∧ z < n ∧ u < n ∧
    c.node t = some (.op .lt [x,y]) ∧ x < t ∧ y < t ∧
    c.node u = some (.op .sub [x,y]) ∧ x < u ∧ y < u) && isNum c z 0

theorem rangeSize_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    {n x y t z u k : Nat} (hc : CtxOk g c) (h : rangeSizeOk c n x y t z u = true)
    (hx : den μ cd L env g x ≤ k) : den μ cd L env g n ≤ k := by
  simp only [rangeSizeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn,ht,hz,hu,hl,hx',hy,hs,hx'',hy'⟩,h0⟩ := h
  rw [den_ite μ cd L env g (ctx_node hc hn) ht hz hu, isNum_sound hc h0,
    den_op μ cd L env g (ctx_node hc hl) ⟨hx',hy,trivial⟩,
    den_op μ cd L env g (ctx_node hc hs) ⟨hx'',hy',trivial⟩]
  simp only [List.map, Op.eval]
  split
  · simp
  · rename_i hle
    have e : den μ cd L env g x + W - den μ cd L env g y = (den μ cd L env g x - den μ cd L env g y) + W := by omega
    simp only [e, Nat.add_mod_right]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (Nat.sub_le _ _) hx)

/-- The selected accumulator either stays put or adds one. -/
def tallyOk (B : Body) (j o t inc x y : Nat) : Bool :=
  decide (j < B.next.length ∧ nth? B.next j = some o ∧
    nodeAt B.nodes o = some (.ite t inc x) ∧ t < o ∧ inc < o ∧ x < o ∧
    nodeAt B.nodes inc = some (.op .add [x,y]) ∧ x < inc ∧ y < inc ∧
    nodeAt B.nodes x = some (.wvar j) ∧ nodeAt B.nodes y = some (.num 1))

theorem tally_turns (μ : Nat) (cd : Call) (L : Loops) {B : Body} {j o t inc x y : Nat}
    (h : tallyOk B j o t inc x y = true) (r : Nat) (σ : St) :
    nth (turns μ cd L B r σ).words j ≤ nth σ.words j + r := by
  simp only [tallyOk, decide_eq_true_eq] at h
  obtain ⟨hj,ho,hi,ht,hinc,hx,ha,hx',hy,hv,h1⟩ := h
  induction r generalizing σ with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    let e := loopEnv B.next.length σ (r+1)
    have step : nth (B.next.map (den μ cd L e B.nodes)) j ≤ nth σ.words j + 1 := by
      rw [nth_map _ _ j o ho, den_ite μ cd L e B.nodes hi ht hinc hx,
        den_op μ cd L e B.nodes ha ⟨hx',hy,trivial⟩]
      simp only [List.map, Op.eval, den_num μ cd L e B.nodes h1, den_wvar μ cd L e B.nodes hv]
      have eq : e j = nth σ.words j := ite_eq_right (Nat.ne_of_lt hj)
      rw [eq]
      split
      · omega
      · exact Nat.mod_le _ _
    let v := eval μ cd L e B.nodes
    let next : St := ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩
    have hs : nth next.words j ≤ nth σ.words j + 1 := step
    have go : nth (turns μ cd L B r next).words j ≤ nth σ.words j + (r + 1) := by
      have := ih next
      omega
    have cases' : turn μ cd L B (r+1) σ = .go next ∨ turn μ cd L B (r+1) σ = .stop next ∨
        ∃ d, turn μ cd L B (r+1) σ = .fail d := by
      unfold turn
      dsimp only
      split
      · exact .inr (.inr ⟨_, rfl⟩)
      · split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · exact .inr (.inl rfl)
    rcases cases' with hg | hs' | ⟨d,hf⟩
    · rw [turns, hg]; exact go
    · rw [turns, hs']; exact Nat.le_trans hs (by omega)
    · rw [turns, hf]; exact Nat.zero_le _

def countedSizeOk (c : Ctx) (n b count j z : Nat) (init ainit : List Nat) : Bool :=
  decide (c.node n = some (.loop b count init ainit (.word j)) ∧ count < n ∧ nth? init j = some z) &&
    allBelowB n init && allBelowB n ainit && isNum c z 0

theorem countedSize_ok {cd : Call} {env : Env} {g : List Node} {c : Ctx} {bs : List Body}
    {B : Body} {n b count j z o t inc x y k : Nat} {init ainit : List Nat}
    (hc : CtxOk g c) (hb : bodyAt bs b = some B)
    (hn : countedSizeOk c n b count j z init ainit = true) (ht : tallyOk B j o t inc x y = true)
    (hcount : den μ cd (loopsOf μ cd bs) env g count ≤ k) : den μ cd (loopsOf μ cd bs) env g n ≤ k := by
  simp only [countedSizeOk, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨hl,hc',hz⟩,hi⟩,hai⟩,h0⟩ := hn
  rw [den_aloop μ cd _ env g (ctx_node hc hl) hc' (allBelowB_sound _ hi) (allBelowB_sound _ hai),
    turnedOf_at μ cd hb]
  refine Nat.le_trans (tally_turns μ cd _ ht _ _) ?_
  rw [nth_map _ init j z hz, isNum_sound hc h0, Nat.zero_add]
  exact hcount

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
      rw [den_wvar μ cd Lb _ body (ctx_node hc hvj), aenv_apply, ite_eq_right (by omega)] at hval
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
    viewOk (arrExit cg c b count init ainit) after.mem done.mem .leave (fun _ => aslotExit cg c b count init ainit size)

/-- EXIT, with regions, of a loop that ended in the state `σ'`: what lay
    on the stack in state `before`, where the loop was entered, is as it
    was. -/
theorem aexit_at {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {b count size r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {before done after : CState} {m0 m : Machine}
    (h : aexitOk cg c b count init ainit size before done after = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (aenv { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved } size σ' r') body done m) :
    AState μ cd L env g after m := by
  simp only [aexitOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (frame := .leave) (env := aenv { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved } size σ' r') (env' := env)
    rfl rfl (arrExit_sound hg hc hL) rfl hview (fun _ f a => aslotExit_sound
      (E' := { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved }) hg hc hL rfl f a _) mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  refine backTags_sound (env' := aenv { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved } size σ' r')
    (fun i t ht => ?_) (aslotExit_sound hg hc hL rfl) _ _ _ htags mst
  obtain ⟨v, hv, hR⟩ := rel_nth? _ _ i t hb.1.2.1 ht
  show TagOk μ cd L env g t (savedWords before m0 i)
  rw [savedStack ht]
  rw [nth_of_nth? _ i v hv]
  exact hR

/-- A loop can borrow a parked parameter across every turn when its
    projection is the very same parameter. Only successful exits count. -/
theorem fixed_turns (μ : Nat) (cd : Call) (L : Loops) {B : Body} {j x : Nat}
    (hj : j < B.next.length) (ho : nth? B.next j = some x)
    (hv : nodeAt B.nodes x = some (.wvar j)) (r : Nat) (σ σ' : St)
    (hd : turns μ cd L B r σ = .done σ') :
    nth σ'.words j = nth σ.words j := by
  induction r generalizing σ with
  | zero => cases Ended.done.inj hd; rfl
  | succ r ih =>
    let e := loopEnv B.next.length σ (r+1)
    have step : nth (B.next.map (den μ cd L e B.nodes)) j = nth σ.words j := by
      rw [nth_map _ _ j x ho, den_wvar μ cd L e B.nodes hv]
      exact ite_eq_right (Nat.ne_of_lt hj)
    let v := eval μ cd L e B.nodes
    let next : St := ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩
    have hs : nth next.words j = nth σ.words j := step
    have ways : turn μ cd L B (r+1) σ = .go next ∨ turn μ cd L B (r+1) σ = .stop next ∨
        ∃ d, turn μ cd L B (r+1) σ = .fail d := by
      unfold turn
      dsimp only
      split
      · exact .inr (.inr ⟨_, rfl⟩)
      · split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · exact .inr (.inl rfl)
    rcases ways with h | h | ⟨d,h⟩ <;> rw [turns, h] at hd
    · exact (ih next hd).trans hs
    · rw [← show next = σ' from Ended.done.inj hd]; exact hs
    · contradiction

def fixedSlot (c : Ctx) (init next : List Nat) (a e : Tag) : Bool :=
  match a, e with
  | .is o, .is x =>
    match c.node x with
    | some (.wvar j) => decide (j < next.length ∧ nth? next j = some x ∧ nth? init j = some o)
    | _ => false
  | _, _ => false

/-- A borrowed array is still the same parameter after every successful turn. -/
def borrowRoots (bs : List Body) (b : Nat) (B : Body) :=
  B.anext.map (retained bs 12 b B.nodes B.requires)

def fixedArray (c : Ctx) (init roots : List Nat) (a e : Nat) : Bool :=
  match c.node e with
  | some (.avar j) => decide (nth? roots j = some e ∧ nth? init j = some a)
  | _ => false

private theorem nth?_map_inv (f : Nat → Nat) : ∀ (xs : List Nat) (j x : Nat),
    nth? (xs.map f) j = some x → ∃ o, nth? xs j = some o ∧ f o = x
  | [], j, x, h => by simp [nth?] at h
  | y :: ys, 0, x, h => by exact ⟨y,rfl,Option.some.inj h⟩
  | y :: ys, j+1, x, h => nth?_map_inv f ys j x h

/-- Check only the caller stack slots still valid after relocating a frame.
    Saved memory words keep their original indices. -/
def aexitUsing (cg c : Ctx) (b count : Nat) (init ainit next : List Nat) (stack : List Tag) (before done after : CState) (borrows : List Nat := []) : Bool :=
  decide (after.pc = done.pc) &&
    backTags (aslotExit cg c b count init ainit next.length) stack after.tags done.tags &&
    viewOk (fun a e => arrExit cg c b count init ainit a e || fixedArray c ainit borrows a e) after.mem done.mem .leave
      (fun off a e => match e with
        | .kept i => decide (i = before.tags.length + off ∧ lookupWord before.mem off = some a)
        | _ => fixedSlot c init next a e || aslotExit cg c b count init ainit next.length a e)

theorem aexitUsing_at {cd : Call} {L : Loops} {env : Env} {g : List Node} {B : Body} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk B.nodes c) {init ainit : List Nat} {b count r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    (hd : turns μ cd Lb B (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {before done after : CState} {m0 m : Machine} {stack : List Tag}
    {borrows : List Nat}
    (h : aexitUsing cg c b count init ainit B.next stack before done after borrows = true)
    (hborr : ∀ j x, nth? borrows j = some x → c.node x = some (.avar j) →
      anth σ'.arrs j = anth (ainit.map (aden μ cd L env g)) j)
    (hs : ∀ i t, nth? stack i = some t → TagOk μ cd L env g t (savedWords before m0 i))
    (hw : ∀ off a, lookupWord before.mem off = some a → TagOk μ cd L env g a (loadWord m0.mem off))
    (hm : AState μ cd Lb (aenv { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved } B.next.length σ' r') B.nodes done m) :
    AState μ cd L env g after m := by
  let E := { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved }
  have restore : ∀ a e v, (fixedSlot c init B.next a e || aslotExit cg c b count init ainit B.next.length a e) = true →
      TagOk μ cd Lb (aenv E B.next.length σ' r') B.nodes e v → TagOk μ cd L env g a v := by
    intro a e v hr he
    rcases Bool.or_eq_true_iff.mp hr with hf | hh
    · unfold fixedSlot at hf
      split at hf
      · rename_i o x
        split at hf
        · rename_i j hx
          obtain ⟨hj,hn,hi⟩ := of_decide_eq_true hf
          have eq := fixed_turns μ cd Lb hj hn (ctx_node hc hx) _ _ _ hd
          have ht := he.1
          rw [den_wvar μ cd Lb _ B.nodes (ctx_node hc hx)] at ht
          change v = (if j = B.next.length then r' else nth σ'.words j) at ht
          rw [ite_eq_right (Nat.ne_of_lt hj), eq] at ht
          exact ⟨ht.trans (nth_map _ init j o hi), he.2⟩
        · contradiction
      · contradiction
    · exact aslotExit_sound (E' := E) hg hc hL rfl a e v hh he
  simp only [aexitUsing, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (frame := .leave) (env := aenv E B.next.length σ' r') (env' := env)
    rfl rfl (fun a e h => by
      rcases Bool.or_eq_true_iff.mp h with he | he
      · exact arrExit_sound hg hc hL a e he
      unfold fixedArray at he
      split at he
      · rename_i j hj
        obtain ⟨ho,hi⟩ := of_decide_eq_true he
        rw [aden_avar _ _ _ _ _ (ctx_node hc hj)]
        exact ((hborr j e ho hj).trans (anth_map _ ainit j a hi)).symm
      · contradiction) rfl hview (by
      intro off a e ht he
      split at ht
      · obtain ⟨rfl, hget⟩ := of_decide_eq_true ht
        have hv : loadWord m.mem off = savedWords before m0 (before.tags.length + off) := he.1
        simp [savedWords, Nat.not_lt_of_le (Nat.le_add_right before.tags.length off)] at hv
        rw [hv]
        exact hw _ _ hget
      · exact restore _ _ _ ht he) mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  refine backTags_sound (env' := aenv E B.next.length σ' r')
    hs (aslotExit_sound hg hc hL rfl) _ _ _ htags mst

def aexitParkOk (cg c : Ctx) (b count : Nat) (init ainit next : List Nat) (before done after : CState) (borrows : List Nat := []) : Bool :=
  aexitUsing cg c b count init ainit next before.tags before done after borrows

theorem aexitPark_at {cd : Call} {L : Loops} {env : Env} {g : List Node} {B : Body} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk B.nodes c) {init ainit : List Nat} {b count r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    (hd : turns μ cd Lb B (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {before done after : CState} {m0 m : Machine}
    (h : aexitParkOk cg c b count init ainit B.next before done after = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (aenv { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved } B.next.length σ' r') B.nodes done m) :
    AState μ cd L env g after m := by
  refine aexitUsing_at (B:=B) hg hc hL hd h (by intro j x hx; cases j <;> cases hx) ?_ (fun _ _ ht => mem_lookup _ _ _ _ hb.1.2.2 ht) hm
  intro i t ht
  obtain ⟨v, hv, hR⟩ := rel_nth? _ _ i t hb.1.2.1 ht
  show TagOk μ cd L env g t (savedWords before m0 i)
  rw [savedStack ht]
  rw [nth_of_nth? _ i v hv]
  exact hR

theorem aexitBorrow_at {cd : Call} {bs : List Body} {L : Loops} {env : Env} {g : List Node} {B : Body} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk B.nodes c) {init ainit : List Nat} {b count r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    (hd : turns μ cd (loopsBelow μ cd bs b) B (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {before done after : CState} {m0 m : Machine}
    (h : aexitParkOk cg c b count init ainit B.next before done after (borrowRoots bs b B) = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd (loopsBelow μ cd bs b) (aenv { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved } B.next.length σ' r') B.nodes done m) :
    AState μ cd L env g after m := by
  refine aexitUsing_at (B:=B) hg hc hL hd h ?_ ?_ (fun _ _ ht => mem_lookup _ _ _ _ hb.1.2.2 ht) hm
  · intro j x hx hv
    unfold borrowRoots at hx
    obtain ⟨o,ho,rfl⟩ := nth?_map_inv _ _ _ _ hx
    have keep := retain_turns μ cd (loopsBelow μ cd bs b) B ho (fun e hf => by
      rw [← retained_ok μ cd bs 12 b B.nodes B.requires o e hf, aden_avar _ _ _ _ _ (ctx_node hc hv)]) _ _ (by rw [hd]; rfl)
    rw [hd] at keep
    exact keep
  intro i t ht
  obtain ⟨v, hv, hR⟩ := rel_nth? _ _ i t hb.1.2.1 ht
  show TagOk μ cd L env g t (savedWords before m0 i)
  rw [savedStack ht]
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

theorem afailure_call (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) {x b : Nat}
    {init ainit : List Nat} {out : Out} (h : nodeAt g x = some (.call b init ainit out)) :
    (nodeAt g x).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) =
      (L.called b ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩).failure := by
  rw [h]
  rfl

theorem acall_done {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x b : Nat}
    {init ainit : List Nat} {out : Out} (hn : c.node x = some (.call b init ainit out)) {σ : St}
    (h : L.called b ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ) :
    Ran μ cd L env g x := by
  rw [Ran, afailure_call μ cd L env g (ctx_node hc hn), h]
  rfl

theorem acall_failed {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x b : Nat}
    {init ainit : List Nat} {out : Out} (hn : c.node x = some (.call b init ainit out)) {data : List Nat}
    (h : L.called b ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ =
      .failed data) : Failed μ cd L env g x data := by
  rw [Failed, afailure_call μ cd L env g (ctx_node hc hn), h]
  rfl

/-! ### A function laid where it is called

Each call reinterprets the incoming state in the argument environment
(`fenv`). On success the caller reads the resulting state through its
`call` nodes. On failure no return state is required. -/

/-- A function's parameters on arguments `args`, with the regions of `E`
    and the words of `stack` kept: its caller's, where it was entered. -/
def fenv (E : Env) (args : St) (stack : (Nat → Nat) × (Nat → List Nat)) : Env :=
  withRegs { E with kept := stack.1, saved := stack.2 } (callEnv args)

def aenterOk (μ : Nat) (cg c : Ctx) (args aargs : List Nat) (before first : CState) : Bool :=
  decide (first.pc = before.pc) &&
    enterTags (baseOr before.mem (aslotEntry μ cg c args aargs args.length none)) 0 first.tags before.tags &&
    viewOk (arrEntry c aargs) first.mem before.mem .enter (borrow before literalView)

/-- ENTER. The state before a function is its first state, on the
    arguments the call names; what its caller left on the stack is kept. -/
theorem aenter_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {args aargs : List Nat} {before first : CState} {m : Machine}
    (h : aenterOk μ cg c args aargs before first = true) (hm : AState μ cd L env g before m) :
    AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m, capture (aden μ cd L env g) env.saved)) body first m := by
  simp only [aenterOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (frame := .enter) (env := env) (env' := fenv env _ (savedWords before m, capture (aden μ cd L env g) env.saved)) rfl rfl
    (fun a b hab => arrEntry_sound (e := callEnv ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
      hc rfl a b hab) rfl hview (borrow_sound (m := m) rfl literalView_sound) mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  exact enterTags_sound (ks := savedWords before m)
    (env' := fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m, capture (aden μ cd L env g) env.saved)) rfl
    (baseOr_sound (env' := fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m, capture (aden μ cd L env g) env.saved))
      hr rfl (aslotEntry_sound
      (e := callEnv ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
      (E' := { env with kept := savedWords before m, saved := capture (aden μ cd L env g) env.saved }) (count := none) hg hc (fun j _ => rfl) rfl
      (fun cn hcn => by cases hcn) rfl))
    0 _ _ _ htags mst (fun i hi => by rw [Nat.zero_add]; exact ite_eq_left hi)

/-- A call of a body that asks nothing returns what its `next` and
    `anext` name. -/
theorem applied_free (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (hreq : B.requires = []) (args : St) :
    applied μ cd inner B args =
      .done ⟨B.next.map (den μ cd inner (callEnv args) B.nodes), B.anext.map (aden μ cd inner (callEnv args) B.nodes)⟩ := by
  simp only [applied, hreq, firstFailure]
  rfl

/-- Frame storage is irrelevant to the value of every callee requirement. -/
theorem applied_asked {μ : Nat} {cd : Call} {inner : Loops} {B : Body} {args : St} {E : Env}
    {stack : (Nat → Nat) × (Nat → List Nat)}
    {first : CState} {m : Machine} (_entry : AState μ cd inner (fenv E args stack) B.nodes first m)
    (h : Asked μ cd inner (fenv E args stack) B.nodes B.requires) :
    applied μ cd inner B args =
      .done ⟨B.next.map (den μ cd inner (callEnv args) B.nodes), B.anext.map (aden μ cd inner (callEnv args) B.nodes)⟩ := by
  have ho := outcomeOf_asked (outs := []) h
  simp only [outcomeOf, fenv, eval, evalFrom_regs] at ho
  simp only [applied, eval]
  split at ho <;> first | contradiction | rfl

theorem applied_refused {μ : Nat} {cd : Call} {inner : Loops} {B : Body} {args : St} {E : Env}
    {stack : (Nat → Nat) × (Nat → List Nat)} {data : List Nat}
    {first : CState} {m : Machine} (_entry : AState μ cd inner (fenv E args stack) B.nodes first m)
    (h : Refused μ cd inner (fenv E args stack) B.nodes B.requires data) :
    applied μ cd inner B args = .failed data := by
  have ho := outcomeOf_refused (outs := []) h
  simp only [outcomeOf, fenv, eval, evalFrom_regs] at ho
  simp only [applied, eval]
  split at ho
  · rename_i he
    cases ho
    rfl
  · contradiction

theorem acalledBelow_at (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {B : Body}
    (h : bodyAt bodies f = some B) :
    ∀ (n : Nat), f < n → ∀ (args : St),
      (loopsBelow μ cd bodies n).called f args = applied μ cd (loopsBelow μ cd bodies f) B args
  | 0, hf, _ => absurd hf (Nat.not_lt_zero _)
  | n + 1, hf, args => by
      by_cases hn : f = n
      · subst hn
        show (if f = f then _ else _) = _
        rw [ite_eq_left rfl, h]
      · have := acalledBelow_at μ cd h n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hf) hn) args
        show (if f = n then _ else _) = _
        rw [ite_eq_right hn]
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

def abackOk (μ : Nat) (cg c : Ctx) (f : Nat) (args aargs next anext : List Nat) (before last after : CState) (root : Nat → Nat := id) :
    Bool :=
  decide (after.pc = last.pc) &&
    backTags (aslotBack μ cg c f args aargs next anext) before.tags after.tags last.tags &&
    -- An unchanged array parameter remains available to its caller, even
    -- when the function returns only words.
    viewOk (fun a e => arrBack cg f args aargs anext a e || arrEntry c aargs (root e) a) after.mem last.mem .leave
      (fun off a e => match e with
        | .kept i => decide (i = before.tags.length + off ∧ lookupWord before.mem off = some a)
        | _ => literalView a e)

/-- BACK. The state a function ends in is its caller's state after the
    call: what it returns are the caller's `call` nodes, and what the
    caller left on the stack is as it was in state `before`. -/
theorem aback_with [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : let st : St := ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
      L.called f st = .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    {root : Nat → Nat}
    (same : ∀ E e, aden μ cd Lb E B.nodes (root e) = aden μ cd Lb E B.nodes e)
    (h : abackOk μ cg c f args aargs B.next B.anext before last after root = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved))
      B.nodes last m) :
    AState μ cd L env g after m := by
  simp only [abackOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, htags⟩, hview⟩ := h
  have hr := hm.2
  obtain ⟨⟨mpc, mst, mmem⟩, _⟩ := hm
  obtain ⟨h1, h2⟩ := view_ok (frame := .leave) (env := fenv env _ (savedWords before m0, capture (aden μ cd L env g) env.saved)) (env' := env) rfl rfl
    (fun a e h => (Bool.or_eq_true_iff.mp h).elim
      (arrBack_sound hg rfl hL a e)
      (fun he => (arrEntry_sound (e := callEnv ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
        hc rfl (root e) a he).symm.trans (same _ _))) rfl hview (by
      intro off a e ht he
      split at ht
      · obtain ⟨rfl, hget⟩ := of_decide_eq_true ht
        have hv : loadWord m.mem off = savedWords before m0 (before.tags.length + off) := he.1
        simp [savedWords, Nat.not_lt_of_le (Nat.le_add_right before.tags.length off)] at hv
        rw [hv]
        exact mem_lookup _ _ _ _ hb.1.2.2 hget
      · exact literalView_sound _ _ _ ht he) mmem hr
  refine ⟨⟨by rw [mpc, hpc], ?_, h1⟩, h2⟩
  refine backTags_sound (env' := fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved))
    (fun i t ht => ?_)
    (aslotBack_sound (E' := { env with kept := savedWords before m0, saved := capture (aden μ cd L env g) env.saved }) hg hc rfl hL rfl) _ _ _ htags mst
  obtain ⟨v, hv, hR⟩ := rel_nth? _ _ i t hb.1.2.1 ht
  show TagOk μ cd L env g t (savedWords before m0 i)
  rw [savedStack ht]
  rw [nth_of_nth? _ i v hv]
  exact hR

theorem aback_transfer_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : let st : St := ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
      L.called f st = .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved))
      B.nodes last m) :
    AState μ cd L env g after m :=
  aback_with hg hc hL (fun _ _ => rfl) h hb hm

-- A total helper specializes to the caller's arguments.
theorem aback_transfer [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : ∀ st, L.called f st =
      .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved))
      B.nodes last m) :
    AState μ cd L env g after m :=
  aback_transfer_done (B := B) hg hc (hL _) h hb hm

theorem abackBorrow_at_done [Modulus μ] {cd : Call} {bs : List Body} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : let st : St := ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
      L.called f st = .done ⟨B.next.map (den μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes), B.anext.map (aden μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after (retained bs 12 f B.nodes []) = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd (loopsBelow μ cd bs f) (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved))
      B.nodes last m) :
    AState μ cd L env g after m :=
  aback_with hg hc hL (fun E x => retained_ok μ cd bs 12 f B.nodes [] x E rfl) h hb hm

-- A total helper specializes to the caller's arguments.
theorem abackBorrow_at [Modulus μ] {cd : Call} {bs : List Body} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : ∀ st, L.called f st =
      .done ⟨B.next.map (den μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes), B.anext.map (aden μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after (retained bs 12 f B.nodes []) = true)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd (loopsBelow μ cd bs f) (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved))
      B.nodes last m) :
    AState μ cd L env g after m :=
  abackBorrow_at_done (bs := bs) (B := B) hg hc (hL _) h hb hm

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
theorem lt_cap {cd : Call} {L : Loops} {env : Env} {g : List Node} {x n c C : Nat}
    (hx : nodeAt g x = some (.op .lt [n, c])) (hb : allBelowB x [n, c] = true) (hc : nodeAt g c = some (.num C))
    (h : Chosen (den μ cd L env g x) true) : den μ cd L env g n ≤ C - 1 := by
  have e := den_op μ cd L env g hx (allBelowB_sound _ hb)
  simp only [List.map, Op.eval] at e
  rw [den_num μ cd L env g hc] at e
  have h' : den μ cd L env g x ≠ 0 := h
  by_cases hlt : den μ cd L env g n < C
  · omega
  · rw [e, ite_eq_right hlt] at h'
    exact absurd rfl h'

theorem lt_bound {cd : Call} {L : Loops} {env : Env} {g : List Node} {x n c C : Nat}
    (hx : nodeAt g x = some (.op .lt [n, c])) (hb : allBelowB x [n, c] = true) (hc : nodeAt g c = some (.num C))
    (hC : C ≤ 2 ^ 32) (h : Chosen (den μ cd L env g x) true) : den μ cd L env g n < 2 ^ 32 := by
  have e := den_op μ cd L env g hx (allBelowB_sound _ hb)
  simp only [List.map, Op.eval] at e
  rw [den_num μ cd L env g hc] at e
  have h' : den μ cd L env g x ≠ 0 := h
  by_cases hlt : den μ cd L env g n < C
  · omega
  · rw [e, ite_eq_right hlt] at h'
    exact absurd rfl h'

/-- The false arm of C < n certifies the inclusive allocation guard n <= C. -/
theorem le_cap {cd : Call} {L : Loops} {env : Env} {g : List Node} {x n c C : Nat}
    (hx : nodeAt g x = some (.op .lt [c, n])) (hb : allBelowB x [c, n] = true) (hc : nodeAt g c = some (.num C))
    (h : Chosen (den μ cd L env g x) false) : den μ cd L env g n ≤ C := by
  have e := den_op μ cd L env g hx (allBelowB_sound _ hb)
  simp only [List.map, Op.eval] at e
  rw [den_num μ cd L env g hc] at e
  have h' : den μ cd L env g x = 0 := h
  by_cases hlt : C < den μ cd L env g n
  · rw [e, ite_eq_left hlt] at h'
    contradiction
  · omega

theorem le_bound {cd : Call} {L : Loops} {env : Env} {g : List Node} {x n c C : Nat}
    (hx : nodeAt g x = some (.op .lt [c, n])) (hb : allBelowB x [c, n] = true) (hc : nodeAt g c = some (.num C))
    (hC : C < 2 ^ 32) (h : Chosen (den μ cd L env g x) false) : den μ cd L env g n < 2 ^ 32 := by
  have e := den_op μ cd L env g hx (allBelowB_sound _ hb)
  simp only [List.map, Op.eval] at e
  rw [den_num μ cd L env g hc] at e
  have h' : den μ cd L env g x = 0 := h
  by_cases hlt : C < den μ cd L env g n
  · rw [e, ite_eq_left hlt] at h'
    contradiction
  · omega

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

/-- Node `x` is the ISZERO of node `m`. -/
def flipOk (c : Ctx) (x m : Nat) : Bool :=
  match c.node x with
  | some (.op .iszero [m']) => Nat.beq m' m && decide (m < x)
  | _ => false

/-- A test that came out one way: the node it is the ISZERO of came out
    the other. A path that tested `ISZERO (LT a b)` knows of the LT.
    The way is a Boolean of its own, so that the statement is matched
    against what is asked without computing. -/
theorem flip_known {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x m : Nat}
    (h : flipOk c x m = true) {nz nz' : Bool} (hx : Chosen (den μ cd L env g x) nz) (e : (!nz) = nz') :
    Chosen (den μ cd L env g m) nz' := by
  subst e
  unfold flipOk at h
  split at h
  · rename_i m' hnode
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have e1 : m' = m := Nat.eq_of_beq_eq_true h.1
    subst e1
    have e := den_op μ cd L env g (ctx_node hc hnode) (⟨h.2, trivial⟩ : allBelow x [m'])
    simp only [List.map, Op.eval] at e
    cases nz with
    | true =>
      have h1 : den μ cd L env g x ≠ 0 := hx
      show den μ cd L env g m' = 0
      by_cases hz : den μ cd L env g m' = 0
      · exact hz
      · rw [e, ite_eq_right hz] at h1
        exact absurd rfl h1
    | false =>
      have h1 : den μ cd L env g x = 0 := hx
      show den μ cd L env g m' ≠ 0
      intro hz
      rw [e, ite_eq_left hz] at h1
      cases h1
  · cases h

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

/-- Array node `o` on a path that knows `K`: an `aite` whose test is
    settled is its side. -/
def aunder (c : Ctx) (K : List (Nat × Bool)) : Nat → Nat → Nat
  | 0, o => o
  | fuel + 1, o =>
    match c.node o with
    | some (.aite t a b) =>
      if t < o ∧ a < o ∧ b < o then
        match signOf c K fuel t with
        | some true => aunder c K fuel a
        | some false => aunder c K fuel b
        | none => if a = b then aunder c K fuel a else o
      else o
    | _ => o

theorem aunder_sound {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} (hK : Known μ cd Lb env body K) :
    ∀ (fuel o : Nat), aden μ cd Lb env body (aunder c K fuel o) = aden μ cd Lb env body o
  | 0, _ => rfl
  | fuel + 1, o => by
      simp only [aunder]
      split
      · rename_i t a b hn
        split
        · rename_i hlt
          have e := aden_aite μ cd Lb env body (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2
          split
          · rename_i ht
            have h1 : den μ cd Lb env body t ≠ 0 := signOf_sound hc hK fuel t ht
            rw [e, ite_eq_right h1]
            exact aunder_sound hc hK fuel a
          · rename_i ht
            have h0 : den μ cd Lb env body t = 0 := signOf_sound hc hK fuel t ht
            rw [e, ite_eq_left h0]
            exact aunder_sound hc hK fuel b
          · split
            · subst b
              simp only [e, ite_self]
              exact aunder_sound hc hK fuel a
            · rfl
        · rfl
      · rfl

/-- State `s` read as `t` on a path that knows `K`, its regions too: a
    region holds an array that is the same there, so a store a branch
    made is the kernel's store under that branch's test. -/
def areadOk (μ : Nat) (c : Ctx) (K : List (Nat × Bool)) (fuel : Nat) (s t : CState) : Bool :=
  stateView (slotUnder μ c K fuel) (fun a b => Nat.beq (aunder c K fuel a) (aunder c K fuel b)) t s

theorem aread_regions [Modulus μ] {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {env : Env}
    {K : List (Nat × Bool)} {fuel : Nat} {s t : CState} {m : Machine}
    (h : areadOk μ c K fuel s t = true) (hK : Known μ cd Lb env body K)
    (hm : AState μ cd Lb env body s m) : AState μ cd Lb env body t m :=
  state_view (env := env) (env' := env) rfl rfl rfl (fun f a v hr ha => slotUnder_sound hc hK f a v hr ha)
    (fun a b hab => by
      have e := Nat.eq_of_beq_eq_true hab
      rw [← aunder_sound hc hK fuel a, e, aunder_sound hc hK fuel b]) h hm

/-! ### Bounds through a loop

A loop has bounds of its own (`inv`), about its parameters, the turns
left, the lengths of its arrays, numbers, and values the view around it
fixes (`ghost i`, quantity `i` of `ghosts`, read there). They are owed
where the loop is entered (`entryOk`) and where a turn ends, of the next
turn's parameters (`roundOwes`); a turn's segments are owed from them, and
what they say of the state the loop ends in is known after it
(`exitOk`). `floop_leaves` is `aloop_leaves` with them. -/

/-- A quantity of a body one turn later, as a quantity of this turn: a
    parameter is what the turn makes of it, an array's length that of
    what the turn makes of the array. Not the turns left. -/
def qtyTurn (c : Ctx) (next anext : List Nat) (size : Nat) : Qty → Option Qty
  | .lit k => some (.lit k)
  | .ghost i => some (.ghost i)
  | .node v =>
    (match c.node v with
      | some (.wvar j) =>
        if j < size then
          match nth? next j with
          | some o => some (.node o)
          | none => none
        else none
      | _ => none)
  | .len a =>
    (match c.node a with
      | some (.avar i) =>
        (match nth? anext i with
          | some o => some (.len o)
          | none => none)
      | _ => none)

/-- The quantity is the turns left. -/
def isCtr (c : Ctx) (size : Nat) : Qty → Bool
  | .node v =>
    (match c.node v with
      | some (.wvar j) => Nat.beq j size
      | _ => false)
  | _ => false

/-- A sum one turn later, as a sum of this turn and a number over: the
    turns left are one less, so each time they are counted is one over. -/
def tsTurn (c : Ctx) (next anext : List Nat) (size : Nat) : List (Qty × Nat) → Option (List (Qty × Nat) × Nat)
  | [] => some ([], 0)
  | (q, a) :: ts =>
    match tsTurn c next anext size ts with
    | none => none
    | some (ts', d) =>
      cond (isCtr c size q) (some ((q, a) :: ts', d + a))
        (match qtyTurn c next anext size q with
          | some q' => some ((q', a) :: ts', d)
          | none => none)

/-- A bound one turn later, as a bound of this turn. -/
def boundTurn (c : Ctx) (next anext : List Nat) (size : Nat) : Bound → Option Bound
  | .le l r =>
    (match tsTurn c next anext size l.ts, tsTurn c next anext size r.ts with
      | some (lt, ld), some (rt, rd) => some (.le ⟨lt, l.k + rd⟩ ⟨rt, r.k + ld⟩)
      | _, _ => none)
  | .sign _ _ => none

theorem qtyTurn_val {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat} {σ : St}
    {ρ : Nat → Nat} {q q' : Qty} (h : qtyTurn c B.next B.anext size q = some q') :
    Qty.val μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ q =
      Qty.val μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ q' := by
  cases q with
  | lit k =>
    simp only [qtyTurn] at h
    cases h
    rfl
  | ghost i =>
    simp only [qtyTurn] at h
    cases h
    rfl
  | node v =>
    simp only [qtyTurn] at h
    split at h
    · rename_i j hn
      split at h
      · rename_i hj
        split at h
        · rename_i o hnext
          cases h
          show den μ cd Lb _ B.nodes v = den μ cd Lb _ B.nodes o
          rw [den_wvar μ cd Lb _ B.nodes (ctx_node hc hn), aenv_apply, ite_eq_right (by omega)]
          show nth (B.next.map (den μ cd Lb (loopEnv size σ (r + 1)) B.nodes)) j = _
          rw [nth_map _ B.next j o hnext]
          exact (den_regs μ cd Lb E _ B.nodes o).symm
        · cases h
      · cases h
    · cases h
  | len a =>
    simp only [qtyTurn] at h
    split at h
    · rename_i i hn
      split at h
      · rename_i o hnext
        cases h
        have e : arrTurn c B.anext a o = true := by simp [arrTurn, hn, hnext]
        show (aden μ cd Lb _ B.nodes a).length = (aden μ cd Lb _ B.nodes o).length
        rw [arrTurn_sound hc a o e]
      · cases h
    · cases h

theorem isCtr_val {cd : Call} {body : List Node} {c : Ctx} (hc : CtxOk body c) {E : Env} {size r : Nat} {σ : St}
    {ρ : Nat → Nat} {q : Qty} (h : isCtr c size q = true) :
    Qty.val μ cd Lb (aenv E size σ r) body ρ q = r := by
  cases q with
  | node v =>
    simp only [isCtr] at h
    split at h
    · rename_i j hn
      have e : j = size := Nat.eq_of_beq_eq_true h
      show den μ cd Lb _ body v = r
      rw [den_wvar μ cd Lb _ body (ctx_node hc hn), aenv_apply, ite_eq_left e]
    · cases h
  | lit k => cases h
  | ghost i => cases h
  | len a => cases h

theorem tsTurn_val {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat} {σ : St}
    {ρ : Nat → Nat} : ∀ (ts ts' : List (Qty × Nat)) (d : Nat), tsTurn c B.next B.anext size ts = some (ts', d) →
      sumVal (Qty.val μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ) ts' =
        sumVal (Qty.val μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ) ts + d
  | [], ts', d, h => by
      simp only [tsTurn] at h
      cases h
      rfl
  | (q, a) :: ts, ts', d, h => by
      simp only [tsTurn] at h
      split at h
      · cases h
      · rename_i t1 d1 ht
        have ih := tsTurn_val (cd := cd) hc (E := E) (r := r) (σ := σ) (ρ := ρ) ts t1 d1 ht
        cases hctr : isCtr c size q with
        | true =>
          rw [hctr] at h
          cases h
          have e1 := isCtr_val (μ := μ) (Lb := Lb) (cd := cd) hc (E := E) (r := r + 1) (σ := σ) (ρ := ρ) hctr
          have e2 := isCtr_val (μ := μ) (Lb := Lb) (cd := cd) hc (E := E) (r := r)
            (σ := aturn μ cd Lb B size (r + 1) σ) (ρ := ρ) hctr
          simp only [sumVal, ih, e1, e2, Nat.mul_succ]
          omega
        | false =>
          rw [hctr] at h
          split at h
          · rename_i q' hq
            cases h
            have e := qtyTurn_val (μ := μ) (Lb := Lb) (cd := cd) hc (E := E) (r := r) (σ := σ) (ρ := ρ) hq
            simp only [sumVal, ih, e]
            omega
          · cases h

/-- A bound of this turn that is one of the next turn's: where the first
    holds now, the second holds a turn later. -/
theorem boundTurn_sound {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat}
    {σ : St} {ρ : Nat → Nat} {b b' : Bound} (h : boundTurn c B.next B.anext size b = some b')
    (hb : b'.Holds μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ) :
    b.Holds μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ := by
  cases b with
  | sign x nz => cases h
  | le l r' =>
    simp only [boundTurn] at h
    split at h
    · rename_i lt ld rt rd hl hr
      cases h
      have e1 := tsTurn_val (μ := μ) (Lb := Lb) (cd := cd) hc (E := E) (r := r) (σ := σ) (ρ := ρ) _ _ _ hl
      have e2 := tsTurn_val (μ := μ) (Lb := Lb) (cd := cd) hc (E := E) (r := r) (σ := σ) (ρ := ρ) _ _ _ hr
      simp only [Bound.Holds, Side.val] at hb ⊢
      omega
    · cases h

/-- Each bound of `inv`, of the next turn, is owed by this turn's. -/
def owedAll (known : List Bound) (tr : Bound → Option Bound) : List Bound → List (List (Nat × Nat)) → Bool
  | [], [] => true
  | b :: bs, u :: us =>
    (match tr b with
      | some (.le l r) => follows known u l r
      | _ => false) && owedAll known tr bs us
  | _, _ => false

/-- ROUND. Where a turn ends, the loop's bounds hold of the next turn:
    owed from the bounds `hyps` of this one and its path. -/
def roundOwes (c : Ctx) (K : List (Nat × Bool)) (next anext : List Nat) (size : Nat) (hyps : List Bound)
    (whys : List Why) (inv : List Bound) (uses : List (List (Nat × Nat))) : Bool :=
  match owes c K (some size) hyps whys with
  | some known => owedAll known (boundTurn c next anext size) inv uses
  | none => false

theorem owedAll_sound {v : Qty → Nat} {known : List Bound} (hk : ∀ l r, Bound.le l r ∈ known → l.val v ≤ r.val v)
    {tr : Bound → Option Bound} {P : Bound → Prop}
    (htr : ∀ b l r, tr b = some (.le l r) → l.val v ≤ r.val v → P b) :
    ∀ (bs : List Bound) (us : List (List (Nat × Nat))), owedAll known tr bs us = true → ∀ b, b ∈ bs → P b
  | [], _, _, _, hm => by cases hm
  | _ :: _, [], h, _, _ => by simp [owedAll] at h
  | b :: bs, u :: us, h, b', hm => by
      simp only [owedAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with e | hm'
      · subst e
        have h1 := h.1
        split at h1
        · rename_i l r ht
          exact htr _ l r ht (follows_le v known hk h1)
        · cases h1
      · exact owedAll_sound hk htr bs us h.2 b' hm'

theorem aenv_turns (E : Env) (size : Nat) (σ : St) (r : Nat) :
    ∀ sz, some size = some sz → 1 ≤ aenv E size σ (r + 1) sz := by
  intro sz h
  cases h
  rw [aenv_apply, ite_eq_left rfl]
  omega

theorem round_sound {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat} {σ : St}
    {ρ : Nat → Nat} {K : List (Nat × Bool)} {hyps inv : List Bound} {whys : List Why}
    {uses : List (List (Nat × Nat))} (h : roundOwes c K B.next B.anext size hyps whys inv uses = true)
    (hK : Known μ cd Lb (aenv E size σ (r + 1)) B.nodes K)
    (hH : BoundsHold μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ hyps) :
    BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv := by
  unfold roundOwes at h
  split at h
  · rename_i known ho
    have hkn := owes_sound hc hK (aenv_turns E size σ r) whys hyps known hH ho
    exact owedAll_sound (BoundsHold.le hkn)
      (fun b l r' ht hle => boundTurn_sound hc ht hle) inv uses h
  · cases h

/-- Bounds concern logical word and array values only. They are still
    valid when an array moves, once its contents have been reestablished. -/
theorem BoundsHold.relayout {cd : Call} {E : Env} {size r : Nat} {σ : St} {g : List Node}
    {ρ : Nat → Nat} {bs : List Bound}
    (h : BoundsHold μ cd Lb (aenv E size σ r) g ρ bs) (E' : Env) :
    BoundsHold μ cd Lb (aenv E' size σ r) g ρ bs := by
  have eq : Qty.val μ cd Lb (aenv E' size σ r) g ρ = Qty.val μ cd Lb (aenv E size σ r) g ρ := by
    funext q
    cases q <;> simp only [Qty.val, aenv, den_regs, aden_regs]
  intro b hb
  have ok := h b hb
  cases b with
  | le l r => simp only [Bound.Holds, eq]; exact ok
  | sign x nz => simp only [Bound.Holds, aenv, den_regs] at ok ⊢; exact ok

/-- Loop induction with a layout indexed by the state and countdown. The
    continuation needs a complete head (or exit) in the new layout.
    In particular a changed capacity cannot be justified by matching
    stack tags alone. A failing turn does not owe a new layout. -/
theorem floop_layout [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} (layout : St → Nat → Env)
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit : CState} {wF : List Nat} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    (hfork : aforkOk μ c nF head size taken exit wF = true)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine),
      let next := aturn μ cd Lb B size (r + 1) σ
      let nextEnv := aenv (layout next r) size next r
      AState μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B.nodes taken m →
      BoundsHold μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B.nodes ρ inv →
      (∀ m', TurnResult μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb nextEnv B.nodes head m' →
        BoundsHold μ cd Lb (aenv (layout σ (r + 1)) size next r) B.nodes ρ inv → Q m') →
      (∀ m', TurnResult μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb nextEnv B.nodes exit m' →
        BoundsHold μ cd Lb (aenv (layout σ (r + 1)) size next r) B.nodes ρ inv → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv (layout σ (r + 1)) size σ (r + 1)) B reqs (some data) → X data) → Q m) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv (layout σ r) size σ r) B.nodes head m →
      BoundsHold μ cd Lb (aenv (layout σ r) size σ r) B.nodes ρ inv →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv (layout σ' r') size σ' r') B.nodes exit m' →
        BoundsHold μ cd Lb (aenv (layout σ' r') size σ' r') B.nodes ρ inv → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m
  | 0, σ, m, hm, hI, k, _ => by
      refine afork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k σ 0 m' rfl hm' hI)
      simp [aenv_apply] at hne
  | r + 1, σ, m, hm, hI, k, kf => by
      subst hsize
      refine afork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz' => ?_)
      · refine hbody r σ m' hm' hI (fun m'' hh hs hm'' hI' => ?_) (fun m'' hh hs hm'' hI' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (aturn_goes hreq hh hs)
          exact floop_layout hc hQ layout hreq rfl hfork hbody r _ m'' hm'' (hI'.relayout _)
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (aturn_stops hreq hh hs)) hm'' (hI'.relayout _)
        · exact kf data (turns_fail μ cd Lb _ r _ data (aturn_fails hreq hf))
      · simp [aenv_apply] at hz'

/-- LEAVES, with regions and bounds: `aloop_leaves`, where the loop's
    bounds `inv` hold at its head, a turn is run with them and owes them
    of the next, and the state the loop ends in has them. -/
theorem floop_leaves [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    (hfork : aforkOk μ c nF head size taken exit wF = true)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      BoundsHold μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ inv →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv → Q m') →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs (some data) → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size head back = true) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ r) B.nodes head m →
      BoundsHold μ cd Lb (aenv E size σ r) B.nodes ρ inv →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' →
        BoundsHold μ cd Lb (aenv E size σ' r') B.nodes ρ inv → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m := by
  refine floop_layout hc hQ (fun _ _ => E) hreq hsize hfork ?_
  intro r σ m
  dsimp only
  intro ht hi go stop fail
  exact hbody r σ m ht hi
    (fun m' ok more hb bounds => go m' ok more (astep_transfer hc hstep hb) bounds)
    stop fail

/-- Keep a logical property of the carried arrays alongside the arithmetic bounds.
    Only a continuing turn needs to preserve the extra property. -/
theorem floop_preserving [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {wF : List Nat} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    (hfork : aforkOk μ c nF head size taken exit wF = true)
    (I : St → Prop)
    (keep : ∀ r σ τ, turn μ cd Lb B r σ = .go τ → I σ → I τ)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine), I σ →
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      BoundsHold μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ inv →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv → Q m') →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs (some data) → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size head back = true) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ r) B.nodes head m → I σ →
      BoundsHold μ cd Lb (aenv E size σ r) B.nodes ρ inv →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' →
        BoundsHold μ cd Lb (aenv E size σ' r') B.nodes ρ inv → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m
  | 0, σ, m, hm, _, hi, k, _ => by
      refine afork_to hc hQ hfork hm (fun hne => ?_) (fun _ m' hm' => k σ 0 m' rfl hm' hi)
      simp [aenv_apply] at hne
  | r + 1, σ, m, hm, hI, hi, k, kf => by
      subst hsize
      refine afork_to hc hQ hfork hm (fun _ m' hm' => ?_) (fun hz' => ?_)
      · refine hbody r σ m' hI hm' hi (fun m'' hh hs hm'' hi' => ?_) (fun m'' hh hs hm'' hi' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (aturn_goes hreq hh hs)
          exact floop_preserving hc hQ hreq rfl hfork I keep hbody hstep r _ m'' (astep_transfer hc hstep hm'')
            (keep _ _ _ (aturn_goes hreq hh hs) hI) hi'
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (aturn_stops hreq hh hs)) hm'' hi'
        · exact kf data (turns_fail μ cd Lb _ r _ data (aturn_fails hreq hf))
      · simp [aenv_apply] at hz'

/-! ### Bounds into a loop or a function, and out of one -/

/-- The values a body's bounds take from the view around it: quantity
    `i` of `ghosts`, read there. -/
def ghostVals (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (ρ : Nat → Nat) (ghosts : List Qty) :
    Nat → Nat :=
  fun i =>
    match nth? ghosts i with
    | some q => q.val μ cd L env g ρ
    | none => 0

/-- A quantity of a body where it starts, as a quantity of the view
    around it: a parameter is the node it starts as, the turns left the
    count, an array's length that of the array it starts as. -/
def qtyEntry (c : Ctx) (init ainit : List Nat) (size : Nat) (count : Option Nat) (ghosts : List Qty) :
    Qty → Option Qty
  | .lit k => some (.lit k)
  | .ghost i => nth? ghosts i
  | .node v =>
    (match c.node v with
      | some (.wvar j) =>
        if j < size then
          match nth? init j with
          | some o => some (.node o)
          | none => none
        else if j = size then
          match count with
          | some cn => some (.node cn)
          | none => none
        else none
      | _ => none)
  | .len a =>
    (match c.node a with
      | some (.avar i) =>
        (match nth? ainit i with
          | some o => some (.len o)
          | none => none)
      | _ => none)

def tsEntry (tr : Qty → Option Qty) : List (Qty × Nat) → Option (List (Qty × Nat))
  | [] => some []
  | (q, a) :: ts =>
    match tr q, tsEntry tr ts with
    | some q', some ts' => some ((q', a) :: ts')
    | _, _ => none

def boundEntry (tr : Qty → Option Qty) : Bound → Option Bound
  | .le l r =>
    (match tsEntry tr l.ts, tsEntry tr r.ts with
      | some lt, some rt => some (.le ⟨lt, l.k⟩ ⟨rt, r.k⟩)
      | _, _ => none)
  | .sign _ _ => none

theorem tsEntry_val {tr : Qty → Option Qty} {v v' : Qty → Nat} (htr : ∀ q q', tr q = some q' → v' q = v q') :
    ∀ (ts ts' : List (Qty × Nat)), tsEntry tr ts = some ts' → sumVal v ts' = sumVal v' ts
  | [], ts', h => by
      simp only [tsEntry] at h
      cases h
      rfl
  | (q, a) :: ts, ts', h => by
      simp only [tsEntry] at h
      split at h
      · rename_i q' t1 hq ht
        cases h
        simp only [sumVal, tsEntry_val htr ts t1 ht, htr q q' hq]
      · cases h

theorem qtyEntry_val {cd : Call} {L : Loops} {env : Env} {g body : List Node} {c : Ctx} (hc : CtxOk body c)
    {init ainit : List Nat} {size : Nat} {count : Option Nat} {ghosts : List Qty} {ρ : Nat → Nat} {e : Env}
    (hw : ∀ j, j < size → e j = nth (init.map (den μ cd L env g)) j)
    (ha : e.arr = fun i => anth (ainit.map (aden μ cd L env g)) i)
    (hcount : ∀ cn, count = some cn → e size = den μ cd L env g cn)
    (q q' : Qty) (h : qtyEntry c init ainit size count ghosts q = some q') :
    Qty.val μ cd Lb e body (ghostVals μ cd L env g ρ ghosts) q = Qty.val μ cd L env g ρ q' := by
  cases q with
  | lit k =>
    simp only [qtyEntry] at h
    cases h
    rfl
  | ghost i =>
    simp only [qtyEntry] at h
    show (match nth? ghosts i with
      | some q => q.val μ cd L env g ρ
      | none => 0) = _
    rw [h]
  | node v =>
    simp only [qtyEntry] at h
    split at h
    · rename_i j hn
      have e1 := den_wvar μ cd Lb e body (ctx_node hc hn)
      split at h
      · rename_i hj
        split at h
        · rename_i o hx
          cases h
          show den μ cd Lb e body v = den μ cd L env g o
          rw [e1, hw j hj, nth_map _ init j o hx]
        · cases h
      · split at h
        · rename_i hj
          split at h
          · rename_i cn
            cases h
            show den μ cd Lb e body v = den μ cd L env g cn
            rw [e1, hj, hcount cn rfl]
          · cases h
        · cases h
    · cases h
  | len a =>
    simp only [qtyEntry] at h
    split at h
    · rename_i i hn
      split at h
      · rename_i o hx
        cases h
        show (aden μ cd Lb e body a).length = (aden μ cd L env g o).length
        rw [aden_avar μ cd Lb e body (ctx_node hc hn), ha]
        show (anth (ainit.map (aden μ cd L env g)) i).length = _
        rw [anth_map _ ainit i o hx]
      · cases h
    · cases h

/-- ENTRY of bounds. Each bound of a body, read where the body starts,
    is owed by the bounds of the view around it. -/
def entryOwes (cg : Ctx) (K : List (Nat × Bool)) (ctr : Option Nat) (hyps : List Bound) (whys : List Why)
    (c : Ctx) (init ainit : List Nat) (size : Nat) (count : Option Nat) (ghosts : List Qty) (inv : List Bound)
    (uses : List (List (Nat × Nat))) : Bool :=
  match owes cg K ctr hyps whys with
  | some known => owedAll known (boundEntry (qtyEntry c init ainit size count ghosts)) inv uses
  | none => false

theorem entry_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    (hc : CtxOk body c) {K : List (Nat × Bool)} {ctr : Option Nat} {hyps inv : List Bound} {whys : List Why}
    {init ainit : List Nat} {size : Nat} {count : Option Nat} {ghosts : List Qty} {uses : List (List (Nat × Nat))}
    {ρ : Nat → Nat} (h : entryOwes cg K ctr hyps whys c init ainit size count ghosts inv uses = true)
    (hK : Known μ cd L env g K) (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz)
    (hH : BoundsHold μ cd L env g ρ hyps) {e : Env}
    (hw : ∀ j, j < size → e j = nth (init.map (den μ cd L env g)) j)
    (ha : e.arr = fun i => anth (ainit.map (aden μ cd L env g)) i)
    (hcount : ∀ cn, count = some cn → e size = den μ cd L env g cn) :
    BoundsHold μ cd Lb e body (ghostVals μ cd L env g ρ ghosts) inv := by
  unfold entryOwes at h
  split at h
  · rename_i known ho
    have hkn := owes_sound hg hK hctr whys hyps known hH ho
    refine owedAll_sound (BoundsHold.le hkn) (fun b l r ht hle => ?_) inv uses h
    cases b with
    | sign x nz => cases ht
    | le bl br =>
      simp only [boundEntry] at ht
      split at ht
      · rename_i lt rt hl hr
        cases ht
        have e1 := tsEntry_val (qtyEntry_val (μ := μ) (Lb := Lb) (ρ := ρ) hc hw ha hcount) _ _ hl
        have e2 := tsEntry_val (qtyEntry_val (μ := μ) (Lb := Lb) (ρ := ρ) hc hw ha hcount) _ _ hr
        simp only [Bound.Holds, Side.val] at hle ⊢
        omega
      · cases ht
  · cases h

/-- The loop's bounds where it is entered, in the view `aentry_transfer`
    gives its head. -/
theorem entry_bounds {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    (hc : CtxOk body c) {K : List (Nat × Bool)} {ctr : Option Nat} {hyps inv : List Bound} {whys : List Why}
    {init ainit : List Nat} {size count : Nat} {ghosts : List Qty} {uses : List (List (Nat × Nat))}
    {ρ : Nat → Nat} (h : entryOwes cg K ctr hyps whys c init ainit size (some count) ghosts inv uses = true)
    (hK : Known μ cd L env g K) (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz)
    (hH : BoundsHold μ cd L env g ρ hyps) (E : Env) :
    BoundsHold μ cd Lb
      (aenv E size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)) body
      (ghostVals μ cd L env g ρ ghosts) inv :=
  entry_sound hg hc h hK hctr hH
    (fun j hj => by
      show (if j = size then _ else _) = _
      rw [ite_eq_right (by omega)])
    rfl
    (fun cn hcn => by
      cases hcn
      show (if size = size then _ else _) = _
      rw [ite_eq_left rfl])

/-- A function's bounds where it is entered, in the view
    `aenter_transfer` gives its first state. -/
theorem enter_bounds {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    (hc : CtxOk body c) {K : List (Nat × Bool)} {ctr : Option Nat} {hyps inv : List Bound} {whys : List Why}
    {args aargs : List Nat} {ghosts : List Qty} {uses : List (List (Nat × Nat))}
    {ρ : Nat → Nat} (h : entryOwes cg K ctr hyps whys c args aargs args.length none ghosts inv uses = true)
    (hK : Known μ cd L env g K) (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz)
    (hH : BoundsHold μ cd L env g ρ hyps) (stack : (Nat → Nat) × (Nat → List Nat)) :
    BoundsHold μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack) body
      (ghostVals μ cd L env g ρ ghosts) inv :=
  entry_sound hg hc h hK hctr hH (fun _ _ => rfl) rfl (fun cn hcn => by cases hcn)

/-- `enter_bounds` with the stack the function was entered with, which
    is all `he` is read for. -/
theorem enter_bounds_at {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    (hc : CtxOk body c) {K : List (Nat × Bool)} {ctr : Option Nat} {hyps inv : List Bound} {whys : List Why}
    {args aargs : List Nat} {ghosts : List Qty} {uses : List (List (Nat × Nat))}
    {ρ : Nat → Nat} (h : entryOwes cg K ctr hyps whys c args aargs args.length none ghosts inv uses = true)
    (hK : Known μ cd L env g K) (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz)
    (hH : BoundsHold μ cd L env g ρ hyps) {stack : (Nat → Nat) × (Nat → List Nat)} {first : CState} {m : Machine}
    (_ : AState μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack) body first m) :
    BoundsHold μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack) body
      (ghostVals μ cd L env g ρ ghosts) inv :=
  enter_bounds hg hc h hK hctr hH stack

/-- A quantity after a loop or a function, `qa`, against one of its body
    where it ends, `qe`. -/
def qtyOut (wrel arel : Nat → Nat → Bool) (ghosts : List Qty) (qa qe : Qty) : Bool :=
  match qe with
  | .lit k =>
    (match qa with
      | .lit k' => Nat.beq k' k
      | _ => false)
  | .node vj =>
    (match qa with
      | .node o => wrel o vj
      | _ => false)
  | .len y =>
    (match qa with
      | .len x => arel x y
      | _ => false)
  | .ghost i =>
    (match nth? ghosts i with
      | some q => q.same qa
      | none => false)

def tsOut (rel : Qty → Qty → Bool) : List (Qty × Nat) → List (Qty × Nat) → Bool
  | [], [] => true
  | (qa, a) :: as, (qe, e) :: es => Nat.beq a e && rel qa qe && tsOut rel as es
  | _, _ => false

def boundOut (rel : Qty → Qty → Bool) : Bound → Bound → Bool
  | .le la ra, .le le re =>
    tsOut rel la.ts le.ts && Nat.beq la.k le.k && tsOut rel ra.ts re.ts && Nat.beq ra.k re.k
  | _, _ => false

/-- Each bound of `outs` is a bound of the body where it ends, of
    `vias`, and that one owed there. -/
def outOk (rel : Qty → Qty → Bool) (known : List Bound) :
    List Bound → List Bound → List (List (Nat × Nat)) → Bool
  | [], [], [] => true
  | o :: os, b :: bs, u :: us =>
    boundOut rel o b &&
      (match b with
        | .le l r => follows known u l r
        | .sign _ _ => false) && outOk rel known os bs us
  | _, _, _ => false

theorem tsOut_val {rel : Qty → Qty → Bool} {va ve : Qty → Nat} (hrel : ∀ qa qe, rel qa qe = true → va qa = ve qe) :
    ∀ (as es : List (Qty × Nat)), tsOut rel as es = true → sumVal va as = sumVal ve es
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tsOut] at h
  | _ :: _, [], h => by simp [tsOut] at h
  | (qa, a) :: as, (qe, e) :: es, h => by
      simp only [tsOut, Bool.and_eq_true] at h
      have e1 : a = e := Nat.eq_of_beq_eq_true h.1.1
      subst e1
      simp only [sumVal, tsOut_val hrel as es h.2, hrel qa qe h.1.2]

theorem outOk_sound {rel : Qty → Qty → Bool} {va ve : Qty → Nat} (hrel : ∀ qa qe, rel qa qe = true → va qa = ve qe)
    {known : List Bound} (hk : ∀ l r, Bound.le l r ∈ known → l.val ve ≤ r.val ve) :
    ∀ (outs vias : List Bound) (uses : List (List (Nat × Nat))), outOk rel known outs vias uses = true →
      ∀ l r, Bound.le l r ∈ outs → l.val va ≤ r.val va
  | [], _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, h, _, _, _ => by simp [outOk] at h
  | _ :: _, _ :: _, [], h, _, _, _ => by simp [outOk] at h
  | o :: os, b :: bs, u :: us, h, l, r, hm => by
      simp only [outOk, Bool.and_eq_true] at h
      obtain ⟨⟨hbo, hf⟩, hrest⟩ := h
      rcases List.mem_cons.mp hm with e | hm'
      · subst e
        cases b with
        | sign x nz => simp [boundOut] at hbo
        | le bl br =>
          simp only [boundOut, Bool.and_eq_true] at hbo
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hbo
          have e1 := tsOut_val hrel _ _ h1
          have e2 := tsOut_val hrel _ _ h3
          have e3 : l.k = bl.k := Nat.eq_of_beq_eq_true h2
          have e4 : r.k = br.k := Nat.eq_of_beq_eq_true h4
          have := follows_le ve known hk hf
          simp only [Side.val] at this ⊢
          omega
      · exact outOk_sound hrel hk os bs us hrest l r hm'

/-- No bound of `outs` says of a node that it is zero or not. -/
def allLe : List Bound → Bool
  | [] => true
  | .le _ _ :: bs => allLe bs
  | .sign _ _ :: _ => false

theorem allLe_holds {cd : Call} {L : Loops} {env : Env} {g : List Node} {ρ : Nat → Nat} :
    ∀ (bs : List Bound), allLe bs = true →
      (∀ l r, Bound.le l r ∈ bs → l.val (Qty.val μ cd L env g ρ) ≤ r.val (Qty.val μ cd L env g ρ)) →
      BoundsHold μ cd L env g ρ bs
  | [], _, _ => bounds_nil
  | .sign _ _ :: _, h, _ => by simp [allLe] at h
  | .le l r :: bs, h, hk => by
      intro b hm
      rcases List.mem_cons.mp hm with e | hm'
      · subst e
        exact hk l r List.mem_cons_self
      · exact allLe_holds bs (by simpa [allLe] using h) (fun l' r' hm'' => hk l' r' (List.mem_cons_of_mem _ hm'')) b hm'

/-- Node `o` after a loop against node `vj` of its body: the kernel's
    `loop` node for the parameter `vj` is. -/
def wordExit (cg c : Ctx) (b count : Nat) (init ainit : List Nat) (size : Nat) (o vj : Nat) : Bool :=
  match cg.node o, c.node vj with
  | some (.loop b' count' init' ainit' (.word j')), some (.wvar j) =>
    decide (b' = b ∧ count' = count ∧ init' = init ∧ ainit' = ainit ∧ j' = j ∧ j < size ∧ count < o) &&
      allBelowB o init && allBelowB o ainit
  | _, _ => false

theorem wordExit_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {b count size r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {E' : Env} (o vj : Nat) (h : wordExit cg c b count init ainit size o vj = true) :
    den μ cd L env g o = den μ cd Lb (aenv E' size σ' r') body vj := by
  unfold wordExit at h
  split at h
  · rename_i b' count' init' ainit' j' j ho hvj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, hlt, hco⟩, hbi⟩, hba⟩ := h
    rw [den_wvar μ cd Lb _ body (ctx_node hc hvj), aenv_apply, ite_eq_right (by omega),
      den_aloop μ cd L env g (ctx_node hg ho) hco (allBelowB_sound _ hbi) (allBelowB_sound _ hba), hL]
    rfl
  · cases h

theorem qtyOut_sound {wrel arel : Nat → Nat → Bool} {ghosts : List Qty} {cd : Call} {L L' : Loops}
    {env env' : Env} {g g' : List Node} {ρ : Nat → Nat} {μ' : Nat}
    (hw : ∀ o vj, wrel o vj = true → den μ cd L env g o = den μ' cd L' env' g' vj)
    (ha : ∀ x y, arel x y = true → aden μ cd L env g x = aden μ' cd L' env' g' y)
    (qa qe : Qty) (h : qtyOut wrel arel ghosts qa qe = true) :
    Qty.val μ cd L env g ρ qa = Qty.val μ' cd L' env' g' (ghostVals μ cd L env g ρ ghosts) qe := by
  cases qe with
  | lit k =>
    cases qa with
    | lit k' =>
      have : k' = k := Nat.eq_of_beq_eq_true h
      subst this
      rfl
    | node _ => cases h
    | len _ => cases h
    | ghost _ => cases h
  | node vj =>
    cases qa with
    | node o => exact hw o vj h
    | lit _ => cases h
    | len _ => cases h
    | ghost _ => cases h
  | len y =>
    cases qa with
    | len x =>
      show (aden μ cd L env g x).length = (aden μ' cd L' env' g' y).length
      rw [ha x y h]
    | lit _ => cases h
    | node _ => cases h
    | ghost _ => cases h
  | ghost i =>
    simp only [qtyOut] at h
    show _ = (match nth? ghosts i with
      | some q => q.val μ cd L env g ρ
      | none => 0)
    split at h
    · rename_i q hq
      rw [Qty.same_eq h]
    · cases h

/-- EXIT of bounds. Each bound of `outs`, about the loop's `loop` nodes,
    is one its body has where the loop ends: owed there from the loop's
    own. -/
def exitOwes (cg c : Ctx) (b count : Nat) (init ainit : List Nat) (size : Nat) (ghosts : List Qty)
    (inv : List Bound) (whys : List Why) (outs vias : List Bound) (uses : List (List (Nat × Nat))) : Bool :=
  allLe outs &&
    (match owes c [] none inv whys with
      | some known =>
        outOk (qtyOut (wordExit cg c b count init ainit size) (arrExit cg c b count init ainit) ghosts) known outs
          vias uses
      | none => false)

theorem exit_bounds {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) {init ainit : List Nat} {b count size r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {ghosts : List Qty} {inv outs vias : List Bound} {whys : List Why} {uses : List (List (Nat × Nat))}
    {ρ : Nat → Nat} {E' : Env}
    (h : exitOwes cg c b count init ainit size ghosts inv whys outs vias uses = true)
    (hI : BoundsHold μ cd Lb (aenv E' size σ' r') body (ghostVals μ cd L env g ρ ghosts) inv) :
    BoundsHold μ cd L env g ρ outs := by
  simp only [exitOwes, Bool.and_eq_true] at h
  obtain ⟨hall, h⟩ := h
  split at h
  · rename_i known ho
    have hkn := owes_sound hc (K := []) (ctr := none) trivial (fun sz hsz => by cases hsz) whys inv known hI ho
    exact allLe_holds outs hall (outOk_sound
      (qtyOut_sound (ρ := ρ) (wordExit_sound hg hc hL (E' := E')) (arrExit_sound hg hc hL (E' := E')))
      (BoundsHold.le hkn) outs vias uses h)
  · cases h

/-- Node `o` after a call against node `x` of the function: the caller's
    `call` node for the result `x` is. -/
def wordBack (cg : Ctx) (f : Nat) (args aargs next : List Nat) (o x : Nat) : Bool :=
  match cg.node o with
  | some (.call f' args' aargs' (.word j)) =>
    decide (f' = f ∧ args' = args ∧ aargs' = aargs ∧ nth? next j = some x) && allBelowB o args && allBelowB o aargs
  | _ => false

theorem wordBack_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg : Ctx} (hg : CtxOk g cg)
    {B : Body} {f : Nat} {args aargs : List Nat} {E : Env} {st : St}
    (hst : st = ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩)
    (hL : L.called f st =
      .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    (o x : Nat) (h : wordBack cg f args aargs B.next o x = true) :
    den μ cd L env g o = den μ cd Lb (withRegs E (callEnv st)) B.nodes x := by
  unfold wordBack at h
  split at h
  · rename_i f' args' aargs' j ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl, rfl, hnx⟩, hbi⟩, hba⟩ := h
    rw [den_acall μ cd L env g (ctx_node hg ho) (allBelowB_sound _ hbi) (allBelowB_sound _ hba), ← hst, hL,
      den_regs]
    exact nth_map _ B.next j x hnx
  · cases h

/-- BACK of bounds. Each bound of `outs`, about the caller's `call`
    nodes, is one the function has where it ends: owed there from the
    function's own on the path `K` it ends by. -/
def backOwes (cg c : Ctx) (K : List (Nat × Bool)) (f : Nat) (args aargs next anext : List Nat) (ghosts : List Qty)
    (inv : List Bound) (whys : List Why) (outs vias : List Bound) (uses : List (List (Nat × Nat))) : Bool :=
  allLe outs &&
    (match owes c K none inv whys with
      | some known =>
        outOk (qtyOut (wordBack cg f args aargs next) (arrBack cg f args aargs anext) ghosts) known outs vias
          uses
      | none => false)

theorem back_bounds_done {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : let st : St := ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
      L.called f st = .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {K : List (Nat × Bool)} {ghosts : List Qty} {inv outs vias : List Bound} {whys : List Why}
    {uses : List (List (Nat × Nat))} {ρ : Nat → Nat} {stack : (Nat → Nat) × (Nat → List Nat)}
    (h : backOwes cg c K f args aargs B.next B.anext ghosts inv whys outs vias uses = true)
    (hK : Known μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack) B.nodes K)
    (hI : BoundsHold μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack)
      B.nodes (ghostVals μ cd L env g ρ ghosts) inv) :
    BoundsHold μ cd L env g ρ outs := by
  simp only [backOwes, Bool.and_eq_true] at h
  obtain ⟨hall, h⟩ := h
  split at h
  · rename_i known ho
    have hkn := owes_sound hc (ctr := none) hK (fun sz hsz => by cases hsz) whys inv known hI ho
    exact allLe_holds outs hall (outOk_sound
      (qtyOut_sound (ρ := ρ) (wordBack_sound hg rfl hL (E := { env with kept := stack.1, saved := stack.2 }))
        (arrBack_sound hg rfl hL (E := { env with kept := stack.1, saved := stack.2 })))
      (BoundsHold.le hkn) outs vias uses h)
  · cases h

-- A total helper specializes to the caller's arguments.
theorem back_bounds {cd : Call} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : ∀ st, L.called f st =
      .done ⟨B.next.map (den μ cd Lb (callEnv st) B.nodes), B.anext.map (aden μ cd Lb (callEnv st) B.nodes)⟩)
    {K : List (Nat × Bool)} {ghosts : List Qty} {inv outs vias : List Bound} {whys : List Why}
    {uses : List (List (Nat × Nat))} {ρ : Nat → Nat} {stack : (Nat → Nat) × (Nat → List Nat)}
    (h : backOwes cg c K f args aargs B.next B.anext ghosts inv whys outs vias uses = true)
    (hK : Known μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack) B.nodes K)
    (hI : BoundsHold μ cd Lb (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ stack)
      B.nodes (ghostVals μ cd L env g ρ ghosts) inv) :
    BoundsHold μ cd L env g ρ outs :=
  back_bounds_done (B := B) hg hc (hL _) h hK hI

/-! ### A loop whose first test suffices to bound its turns -/

/-- A loop decreasing y can use a literal zero for x. No node for
    that zero need exist in the caller's view. -/
def guardQty (c : Ctx) (x : Nat) : Qty :=
  match c.node x with
  | some (.num 0) => .lit 0
  | _ => .node x

theorem guardQty_val {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {ρ : Nat → Nat} (x : Nat) :
    Qty.val μ cd L env g ρ (guardQty c x) = den μ cd L env g x := by
  unfold guardQty
  split
  · rename_i hn
    exact (den_num μ cd L env g (ctx_node hc hn)).symm
  · rfl

def gapSide (a x : Qty) (k : Nat) : Side :=
  match x with
  | .lit 0 => ⟨[(a, 1)], k⟩
  | _ => ⟨[(a, 1), (x, 1)], k⟩

theorem gapSide_val {cd : Call} {L : Loops} {env : Env} {g : List Node} {ρ : Nat → Nat}
    (a x : Qty) (k : Nat) :
    (gapSide a x k).val (Qty.val μ cd L env g ρ) =
      a.val μ cd L env g ρ + x.val μ cd L env g ρ + k := by
  unfold gapSide
  split <;> simp [Side.val, sumVal, Qty.val]

/-- BZ. Establish y ≤ x + count in the view entering the loop. -/
def gapEntry (cg : Ctx) (K : List (Nat × Bool)) (ctr : Option Nat) (hyps : List Bound) (whys : List Why)
    (c : Ctx) (init ainit : List Nat) (size count x y : Nat) (uses : List (Nat × Nat)) : Bool :=
  match qtyEntry c init ainit size (some count) [] (guardQty c x), qtyEntry c init ainit size (some count) [] (.node y) with
  | some a, some b => owesLe cg K ctr hyps whys uses (.one b) (gapSide (.node count) a 0)
  | _, _ => false

theorem gapEntry_sound {cd : Call} {L : Loops} {env : Env} {g body : List Node} {cg c : Ctx} (hg : CtxOk g cg)
    (hc : CtxOk body c) {K : List (Nat × Bool)} {ctr : Option Nat} {hyps : List Bound} {whys : List Why}
    {init ainit : List Nat} {size count x y : Nat} {uses : List (Nat × Nat)} {ρ : Nat → Nat}
    (h : gapEntry cg K ctr hyps whys c init ainit size count x y uses = true)
    (hK : Known μ cd L env g K) (hctr : ∀ sz, ctr = some sz → 1 ≤ env sz)
    (hH : BoundsHold μ cd L env g ρ hyps) (E : Env) :
    let e := aenv E size ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ (den μ cd L env g count)
    den μ cd Lb e body y ≤ den μ cd Lb e body x + den μ cd L env g count := by
  intro e
  unfold gapEntry at h
  split at h
  · rename_i a b ha hb
    have hle := owesLe_sound hg h hK hctr hH
    rw [Side.one_val, gapSide_val] at hle
    have val := qtyEntry_val (μ := μ) (Lb := Lb) (ρ := ρ) (e := e) (init := init) (ainit := ainit)
      (count := some count) (ghosts := []) (size := size) (cd := cd) (L := L) (env := env) (g := g)
      hc (fun j hj => by unfold e; rw [aenv_apply, ite_eq_right (by omega)]) rfl
      (fun cn he => by cases he; unfold e; rw [aenv_apply, ite_eq_left rfl])
    rw [← val _ _ ha, ← val _ _ hb, guardQty_val hc] at hle
    simp only [Qty.val] at hle
    omega
  · cases h

/-- BP. On a continuing turn the gap decreases by at least one,
    expressed without subtraction or word arithmetic. -/
def gapStep (c : Ctx) (K : List (Nat × Bool)) (next anext : List Nat) (size : Nat)
    (hyps : List Bound) (whys : List Why) (x y : Nat) (uses : List (Nat × Nat)) : Bool :=
  match qtyTurn c next anext size (guardQty c x), qtyTurn c next anext size (.node y) with
  | some a, some b => owesLe c K (some size) hyps whys uses (gapSide b (guardQty c x) 1) (gapSide (.node y) a 0)
  | _, _ => false

theorem gapStep_sound {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c) {E : Env} {size r : Nat} {σ : St}
    {ρ : Nat → Nat} {K : List (Nat × Bool)} {hyps : List Bound} {whys : List Why}
    {x y : Nat} {uses : List (Nat × Nat)} (h : gapStep c K B.next B.anext size hyps whys x y uses = true)
    (hK : Known μ cd Lb (aenv E size σ (r + 1)) B.nodes K)
    (hH : BoundsHold μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ hyps)
    (hgap : den μ cd Lb (aenv E size σ (r + 1)) B.nodes y ≤ den μ cd Lb (aenv E size σ (r + 1)) B.nodes x + (r + 1)) :
    let e := aenv E size (aturn μ cd Lb B size (r + 1) σ) r
    den μ cd Lb e B.nodes y ≤ den μ cd Lb e B.nodes x + r := by
  unfold gapStep at h
  split at h
  · rename_i a b ha hb
    have hle := owesLe_sound hc h hK (aenv_turns E size σ r) hH
    rw [gapSide_val, gapSide_val, ← qtyTurn_val hc ha, ← qtyTurn_val hc hb,
      guardQty_val hc, guardQty_val hc] at hle
    simp only [Qty.val] at hle
    dsimp only
    omega
  · cases h

/-- On a failed guard check every output, even one the caller drops.
    The turn must stop without changing any word or array. -/
def firstExitOk (c : Ctx) (lt fuel : Nat) (next anext : List Nat) (stop : Option Nat) (leave : Bool := false) : Bool :=
  let K := [(lt, leave)]
  next.zipIdx.all (fun (o, j) => decide (c.node (under c K fuel o) = some (.wvar j))) &&
    anext.zipIdx.all (fun (o, j) => decide (c.node (aunder c K fuel o) = some (.avar j))) &&
    (match stop with
      | some s => signOf c K fuel s == some true
      | none => false)

private theorem nth_word : ∀ (l : List Nat) (i : Nat) (h : i < l.length), nth l i = l[i]
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_word l i (by simpa using h)

private theorem nth_array : ∀ (l : List (List Nat)) (i : Nat) (h : i < l.length), anth l i = l[i]
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_array l i (by simpa using h)

theorem firstExit_sound {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {leave : Bool} {E : Env} {r lt fuel : Nat} {σ : St} {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires))
    (h : firstExitOk c lt fuel B.next B.anext B.stop leave = true)
    (hlen : σ.words.length = B.next.length ∧ σ.arrs.length = B.anext.length)
    (hf : Chosen (den μ cd Lb (aenv E B.next.length σ r) B.nodes lt) leave)
    (hh : TurnResult μ cd Lb (aenv E B.next.length σ r) B reqs none) :
    turn μ cd Lb B r σ = .stop σ := by
  have hK : Known μ cd Lb (aenv E B.next.length σ r) B.nodes [(lt, leave)] := ⟨hf, trivial⟩
  simp only [firstExitOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, ha⟩, hs⟩ := h
  have stop : Stops μ cd Lb (aenv E B.next.length σ r) B.nodes B.stop true := by
    split at hs
    · rename_i s hst
      rw [hst]
      exact signOf_sound hc hK fuel s (by simpa using hs)
    · cases hs
  rw [aturn_stops hreq hh stop]
  suffices aturn μ cd Lb B B.next.length r σ = σ by rw [this]
  have words : B.next.map (den μ cd Lb (loopEnv B.next.length σ r) B.nodes) = σ.words := by
    apply List.ext_getElem (by rw [List.length_map, hlen.1])
    intro j hj hj'
    have hjn : j < B.next.length := by simpa using hj
    have hn := hw (B.next[j], j) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hjn))
    rw [List.getElem_map, ← den_regs μ cd Lb E]
    change den μ cd Lb (aenv E B.next.length σ r) B.nodes B.next[j] = _
    rw [← under_sound hc hK fuel,
      den_wvar μ cd Lb _ _ (ctx_node hc hn), aenv_apply, ite_eq_right (Nat.ne_of_lt hjn), nth_word _ _ hj']
  have arrays : B.anext.map (aden μ cd Lb (loopEnv B.next.length σ r) B.nodes) = σ.arrs := by
    apply List.ext_getElem (by rw [List.length_map, hlen.2])
    intro j hj hj'
    have hjn : j < B.anext.length := by simpa using hj
    have hn := ha (B.anext[j], j) (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hjn))
    rw [List.getElem_map, ← aden_regs μ cd Lb E]
    change aden μ cd Lb (aenv E B.next.length σ r) B.nodes B.anext[j] = _
    rw [← aunder_sound hc hK fuel,
      aden_avar μ cd Lb _ _ (ctx_node hc hn), aenv_arr, nth_array _ _ hj']
  unfold aturn
  rw [words, arrays]

deriving instance DecidableEq for Qty, Side, Bound

/-- A head branches on LT or on ISZERO (EQ x y). In the latter case
    the invariant must also rule out overshooting y. The path facts
    use the original comparison, including for the first exit. -/
def headGuardOk (c : Ctx) (inv : List Bound) (t x y z : Nat) (go : Bool) (w : List Nat) : Bool :=
  if go then guardOk c t x y && decide (z = t ∧ w = [t])
  else flipOk c z t && decide (c.node t = some (.op .eq [x,y]) ∧ x < t ∧ y < t ∧
    Bound.le (.one (.node x)) (.one (.node y)) ∈ inv ∧ w = [t,z])

theorem headGuard_chosen {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {inv : List Bound} {t x y z : Nat} {go nz : Bool} {w : List Nat}
    (h : headGuardOk c inv t x y z go w = true) (hz : Chosen (den μ cd L env g z) nz) :
    Chosen (den μ cd L env g t) (if nz then go else !go) := by
  cases go <;> simp only [headGuardOk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  · exact flip_known hc h.1 hz (by cases nz <;> rfl)
  · rw [h.2.1] at hz
    cases nz <;> exact hz

theorem headGuard_closed {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {inv : List Bound} {t x y z : Nat} {go : Bool} {w : List Nat} {ρ : Nat → Nat}
    (h : headGuardOk c inv t x y z go w = true) (hi : BoundsHold μ cd L env g ρ inv)
    (gap : den μ cd L env g y ≤ den μ cd L env g x + 0)
    (ht : Chosen (den μ cd L env g t) go) : False := by
  cases go <;> simp only [headGuardOk, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  · obtain ⟨_, hn, hx, hy, hm, _⟩ := h
    have hxy := hi.le _ _ hm
    simp only [Side.one_val, Qty.val] at hxy
    have e := den_op μ cd L env g (ctx_node hc hn) (⟨hx, hy, trivial⟩ : allBelow t [x,y])
    simp only [List.map, Op.eval, ite_eq_left (Nat.le_antisymm hxy gap)] at e
    exact Nat.one_ne_zero (e.symm.trans ht)
  · exact guard_closed hc h.1 gap ht

/-- When both operands are literals, the scalar checker folds LT to a
    literal. A guarded store needs the stronger region interpretation.
    Invoke the existing region rule on exactly the decoded comparison. -/
def literalGuard (μ : Nat) (c : Ctx) (s : CState) (x a : Nat) : Option CState := do
  let some (.lt, d) := c.instr s.pc | none
  let .lit _ :: .lit _ :: _ := s.tags | none
  let (t,[]) ← carr μ c .lt (s.pc+d) s [x,a] | none
  return t

theorem literalGuard_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {s t : CState} {x a : Nat} (h : decide (literalGuard μ c s x a = some t) = true)
    {m : Machine} (hs : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  replace h := of_decide_eq_true h
  unfold literalGuard at h
  split at h <;> try contradiction
  rename_i d hi
  split at h <;> try contradiction
  cases he : carr μ c .lt (s.pc+d) s [x,a] with
  | none => simp [he] at h
  | some p =>
    obtain ⟨u,ws⟩ := p
    cases ws <;> simp [he] at h
    subst u
    obtain ⟨m',hm,hu⟩ := carr_next hc hs.1.2.1 hs.1.2.2 hs.2 he
    refine hQ m m' ?_ (k m' hu)
    unfold step
    rw [hs.1.1, instr_decode hc hi]
    exact hm

/-- Add the byte stride to a previously scaled index. Every operation
    wraps in the word ring, including the source index increment. -/
def nextOff (c : Ctx) (x : Nat) (s : CState) : Option CState :=
  match c.instr s.pc, s.tags, c.node x with
  | some (.add, n), .lit d :: .off i :: ts, some (.op .add [j,k]) =>
    match c.node k with
    | some (.num r) =>
      if j = i ∧ j < x ∧ k < x ∧ d = 32 * r % W then
        some ⟨s.pc+n, .off x :: ts, s.mem⟩
      else none
    | _ => none
  | _, _, _ => none

theorem nextOff_to {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {s t : CState} {x : Nat} (h : decide (nextOff c x s = some t) = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  replace h := of_decide_eq_true h
  unfold nextOff at h
  split at h <;> try contradiction
  rename_i n d i ts j a hi ht hn
  split at h <;> try contradiction
  rename_i r hr
  split at h <;> try contradiction
  rename_i e
  obtain ⟨rfl,hj,ha,rfl⟩ := e
  cases h
  obtain ⟨⟨pc,hs,mem⟩,reg⟩ := hm
  rw [ht] at hs
  obtain ⟨sl,he,hs⟩ := rel_lit hs
  obtain ⟨v,tl,hv,hv',rest⟩ := rel_cons hs
  change v = 32 * den μ cd L env g j % W at hv'
  refine hQ m ⟨s.pc+n, (32*r%W + v)%W :: tl, m.mem⟩
    (by simp [step,pc,instr_decode hc hi,execI,he,hv]) (k _ ⟨⟨rfl,⟨?_,rest⟩,mem⟩,reg⟩)
  have hx := den_op μ cd L env g (ctx_node hc hn) (⟨hj,ha,trivial⟩ : allBelow x [j,a])
  change _ = 32 * den μ cd L env g x % W
  simp only [hx,List.map,Op.eval,den_num μ cd L env g (ctx_node hc hr),hv',
    Nat.mul_mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mul_add,Nat.add_comm]

/-- XOR is interchangeable with inequality only at a branch. No tag
    identifying its word with the boolean result escapes this rule. -/
def xorJump (μ : Nat) (c : Ctx) (z : Nat) (s : CState) : Option (CState × CState) :=
  match c.instr s.pc, s.tags, c.node z with
  | some (.xor,n), a :: b :: ts, some (.op .iszero [t]) =>
    match c.node t, c.instr (s.pc+n) with
    | some (.op .eq [x,y]), some (.push d,p) =>
      match c.instr (s.pc+n+p) with
      | some (.jumpi,q) =>
        if t < z ∧ x < t ∧ y < t ∧ exactIs μ c a x = true ∧ exactIs μ c b y = true ∧ c.dest d = true then
          some (⟨d,ts,s.mem⟩,⟨s.pc+n+p+q,ts,s.mem⟩)
        else none
      | _ => none
    | _, _ => none
  | _, _, _ => none

private theorem xor_zero (a b : Nat) : Nat.xor a b = 0 ↔ a = b := by
  constructor
  · intro e
    have h := congrArg (fun u => u ^^^ b) e
    simpa [Nat.xor_assoc] using h
  · rintro rfl
    exact Nat.xor_self _

theorem xorJump_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {z : Nat} {s taken fall : CState}
    (h : xorJump μ c z s = some (taken,fall))
    {m : Machine} (hm : AState μ cd L env g s m)
    (kT : Chosen (den μ cd L env g z) true → ∀ m', AState μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g z) false → ∀ m', AState μ cd L env g fall m' → Q m') : Q m := by
  unfold xorJump at h
  split at h <;> try contradiction
  rename_i n a b ts t hi ht hz
  split at h <;> try contradiction
  rename_i x y d p he hp
  split at h <;> try contradiction
  rename_i q hq
  split at h <;> try contradiction
  rename_i e
  obtain ⟨lt,lx,ly,ex,ey,hd⟩ := e
  cases h
  obtain ⟨⟨pc,hs,mem⟩,reg⟩ := hm
  rw [ht] at hs
  obtain ⟨u,sl,hu,ha,hs⟩ := rel_cons hs
  obtain ⟨v,tl,hv,hb,rest⟩ := rel_cons hs
  have eq := den_op μ cd L env g (ctx_node hc he) (⟨lx,ly,trivial⟩ : allBelow t [x,y])
  have neg := den_op μ cd L env g (ctx_node hc hz) (⟨lt,trivial⟩ : allBelow z [t])
  simp only [List.map, Op.eval, eq, ← (exactIs_sound hc ha ex).1, ← (exactIs_sound hc hb ey).1] at neg
  refine hQ m ⟨s.pc+n, Nat.xor u v :: tl, m.mem⟩
    (by simp [step,pc,instr_decode hc hi,execI,hu,hv]) ?_
  refine hQ _ ⟨s.pc+n+p, d :: Nat.xor u v :: tl, m.mem⟩
    (by simp [step,instr_decode hc hp,execI]) ?_
  by_cases hzero : u ^^^ v = 0
  · exact hQ _ ⟨s.pc+n+p+q,tl,m.mem⟩ (by simp [step,instr_decode hc hq,execI,hzero])
      (kF (by simp [Chosen,neg,(xor_zero u v).mp hzero]) _ ⟨⟨rfl,rest,mem⟩,reg⟩)
  · exact hQ _ ⟨d,tl,m.mem⟩ (by simp [step,instr_decode hc hq,execI,hzero,dest_sound hc hd])
      (kT (by simp [Chosen,neg,mt (xor_zero u v).mpr hzero]) _ ⟨⟨rfl,rest,mem⟩,reg⟩)

/-- Recover the source arms after reversing the jump or cancelling
    two negations. This only relates zero tests, never word values. -/
def shortJump (μ : Nat) (c : Ctx) (z : Nat) (s : CState) : Option (CState × CState) :=
  match xorJump μ c z s with
  | some r => some r
  | none =>
    match zeroOf c z with
    | some x =>
      match cforkVal μ c x s with
      | some (f,t) => some (t,f)
      | none =>
        match zeroOf c x with
        | some y => cforkVal μ c y s
        | none => none
    | none => none

theorem shortJump_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {z : Nat} {s taken fall : CState}
    (h : decide (shortJump μ c z s = some (taken,fall)) = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (kT : Chosen (den μ cd L env g z) true → ∀ m', AState μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g z) false → ∀ m', AState μ cd L env g fall m' → Q m') : Q m := by
  replace h := of_decide_eq_true h
  unfold shortJump at h
  split at h
  · rename_i r he
    cases h
    exact xorJump_to hc hQ he hm kT kF
  split at h <;> try contradiction
  rename_i x hx
  split at h
  · rename_i f t ht
    cases h
    exact aforkVal_to hc hQ (n := 0) (w := []) (x := x) (taken := fall) (fall := taken)
      (by simp [aforkValOk,arun,ht]) hm
      (fun e => kF (zeroOf_chosen hc hx e)) (fun e => kT (zeroOf_chosen hc hx e))
  split at h <;> try contradiction
  rename_i y hy
  exact aforkVal_to hc hQ (n := 0) (w := []) (x := y) (taken := taken) (fall := fall)
    (by simp [aforkValOk,arun,h]) hm
    (fun e => kT (zeroOf_chosen hc hx (zeroOf_chosen hc hy e)))
    (fun e => kF (zeroOf_chosen hc hx (zeroOf_chosen hc hy e)))

def headForkOk (μ : Nat) (c : Ctx) (n : Nat) (a : CState) (z : Nat) (taken fall : CState) (w : List Nat) : Bool :=
  aforkValOk μ c n a z taken fall w ||
    match arun μ c n a [] with
    | .at s => decide (xorJump μ c z s = some (taken,fall))
    | _ => false

theorem headFork_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n z : Nat} {a taken fall : CState} {w : List Nat}
    (h : headForkOk μ c n a z taken fall w = true)
    {m : Machine} (hm : AState μ cd L env g a m)
    (kT : Chosen (den μ cd L env g z) true → ∀ m', AState μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g z) false → ∀ m', AState μ cd L env g fall m' → Q m') : Q m := by
  unfold headForkOk at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact aforkVal_to hc hQ h hm kT kF
  split at h <;> try contradiction
  rename_i s hr
  exact arun_to hc hQ (b := s) (fun _ hs => xorJump_to hc hQ (of_decide_eq_true h) hs kT kF) n a [] m hm hr

/-- The natural counter occurs only in the source and the invariant.
    At zero the head must fall through. With turns left that same edge
    must implement a full stopping turn, including its requirements. -/
theorem floop_stop_test [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {lt x y fuel : Nat} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    {z : Nat} {go : Bool} {w : List Nat}
    (hguard : headGuardOk c inv lt x y z go w = true)
    (hfork : headForkOk μ c nF head z taken exit w = true)
    (hfirst : firstExitOk c lt fuel B.next B.anext B.stop (!go) = true)
    (hheld : ∀ (r : Nat) (σ : St), Chosen (den μ cd Lb (aenv E size σ (r + 1)) B.nodes lt) (!go) →
      TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none)
    (hbody : ∀ (r : Nat) (σ : St) (m : Machine),
      Chosen (den μ cd Lb (aenv E size σ (r + 1)) B.nodes lt) go →
      den μ cd Lb (aenv E size σ (r + 1)) B.nodes y ≤ den μ cd Lb (aenv E size σ (r + 1)) B.nodes x + (r + 1) →
      AState μ cd Lb (aenv E size σ (r + 1)) B.nodes taken m →
      BoundsHold μ cd Lb (aenv E size σ (r + 1)) B.nodes ρ inv →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop false →
        AState μ cd Lb (aenv E size σ (r + 1)) B.nodes back m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv ∧
          (let e := aenv E size (aturn μ cd Lb B size (r + 1) σ) r
           den μ cd Lb e B.nodes y ≤ den μ cd Lb e B.nodes x + r) → Q m') →
      (∀ m', TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs none →
        Stops μ cd Lb (aenv E size σ (r + 1)) B.nodes B.stop true →
        AState μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes exit m' →
        BoundsHold μ cd Lb (aenv E size (aturn μ cd Lb B size (r + 1) σ) r) B.nodes ρ inv → Q m') →
      (∀ data, TurnResult μ cd Lb (aenv E size σ (r + 1)) B reqs (some data) → X data) → Q m)
    (hstep : astepOk μ c B.next B.anext size head back = true) :
    ∀ (r : Nat) (σ : St) (m : Machine),
      AState μ cd Lb (aenv E size σ r) B.nodes head m →
      BoundsHold μ cd Lb (aenv E size σ r) B.nodes ρ inv →
      den μ cd Lb (aenv E size σ r) B.nodes y ≤ den μ cd Lb (aenv E size σ r) B.nodes x + r →
      σ.words.length = B.next.length ∧ σ.arrs.length = B.anext.length →
      (∀ σ' r' m', turns μ cd Lb B r σ = .done σ' → AState μ cd Lb (aenv E size σ' r') B.nodes exit m' →
        BoundsHold μ cd Lb (aenv E size σ' r') B.nodes ρ inv → Q m') →
      (∀ data, turns μ cd Lb B r σ = .failed data → X data) →
      Q m
  | 0, σ, m, hm, hI, gap, _, k, _ => by
      refine headFork_to hc hQ hfork hm (fun ht => False.elim (headGuard_closed hc hguard hI gap (headGuard_chosen hc hguard ht))) (fun _ m' hm' => k σ 0 m' rfl hm' hI)
  | r + 1, σ, m, hm, hI, gap, hlen, k, kf => by
      subst hsize
      refine headFork_to hc hQ hfork hm (fun ht m' hm' => ?_) (fun hf m' hm' => ?_)
      · refine hbody r σ m' (headGuard_chosen hc hguard ht) gap hm' hI (fun m'' hh hs hm'' hI' => ?_) (fun m'' hh hs hm'' hI' => ?_) (fun data hf => ?_)
        · have ht := turns_go μ cd Lb _ r _ _ (aturn_goes hreq hh hs)
          exact floop_stop_test hc hQ hreq rfl hguard hfork hfirst hheld hbody hstep r _ m'' (astep_transfer hc hstep hm'') hI'.1 hI'.2
            (by simp [aturn])
            (fun σ' r' m' hd => k σ' r' m' (by rw [ht]; exact hd)) (fun data hd => kf data (by rw [ht]; exact hd))
        · exact k _ r m'' (turns_stop μ cd Lb _ r _ _ (aturn_stops hreq hh hs)) hm'' hI'
        · exact kf data (turns_fail μ cd Lb _ r _ data (aturn_fails hreq hf))
      · exact k σ (r + 1) m' (turns_stop μ cd Lb _ r _ _
          (firstExit_sound hc hreq hfirst hlen (headGuard_chosen hc hguard hf) (hheld r σ (headGuard_chosen hc hguard hf)))) hm' hI

/-- Earlier certificates use the ordinary conditional jump. -/
abbrev floop_stop_head [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {lt x y fuel : Nat} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    {z : Nat} {go : Bool} {w : List Nat}
    (hguard : headGuardOk c inv lt x y z go w = true)
    (hfork : aforkValOk μ c nF head z taken exit w = true) :=
  floop_stop_test (μ := μ) (fuel := fuel) (Lb := Lb) (X := X) (E := E) (back := back) (inv := inv) (ρ := ρ)
    hc hQ hreq hsize hguard (nF := nF) (head := head) (taken := taken) (exit := exit)
    (by simp [headForkOk, hfork])

/-- Specialization for existing LT certificates. -/
abbrev floop_stop_only [Modulus μ] {cd : Call} {B : Body} {c : Ctx} (hc : CtxOk B.nodes c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {X : List Nat → Prop} {E : Env}
    {reqs : List (Nat × List Nat)} (hreq : B.requires = turnReqs reqs (nestedReq B.requires)) {size nF : Nat}
    {head taken exit back : CState} {lt x y fuel : Nat} {inv : List Bound} {ρ : Nat → Nat}
    (hsize : B.next.length = size)
    (hguard : guardOk c lt x y = true)
    (hfork : aforkValOk μ c nF head lt taken exit [lt] = true)
    (hfirst : firstExitOk c lt fuel B.next B.anext B.stop = true) :=
  floop_stop_head (Lb := Lb) (X := X) (E := E) (back := back) (inv := inv) (ρ := ρ)
    hc hQ hreq hsize (lt := lt) (x := x) (y := y) (z := lt) (go := true)
    (by simp [headGuardOk, hguard]) hfork hfirst

end Adder.Kernel

namespace Adder.Kernel

/-- Ordered requirements observe register and array values only. -/
theorem ordered_relayout {μ : Nat} {cd : Call} {L : Loops} {E F : Env}
    {n σ r g} (qs : List Req) :
    (Asked μ cd L (aenv E n σ r) g qs ↔ Asked μ cd L (aenv F n σ r) g qs) ∧
    ∀ d, Refused μ cd L (aenv E n σ r) g qs d ↔ Refused μ cd L (aenv F n σ r) g qs d := by
  induction qs with
  | nil => exact ⟨Iff.rfl,fun _ => Iff.rfl⟩
  | cons q qs ih =>
    have ed : den μ cd L (aenv E n σ r) g = den μ cd L (aenv F n σ r) g :=
      funext fun i => (den_regs μ cd L E (loopEnv n σ r) g i).trans (den_regs μ cd L F _ g i).symm
    have ev : eval μ cd L (aenv E n σ r) g = eval μ cd L (aenv F n σ r) g := by
      simp only [aenv,eval,evalFrom_regs]
    cases q <;> simp only [Asked,Refused,ih.1,ih.2,ed,Ran,Failed,ev,and_self,iff_self,implies_true]

end Adder.Kernel
