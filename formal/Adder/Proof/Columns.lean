/-
The packed-turn proofs expose descriptors in physical order, then
scalars. The scheduler can omit, repeat or permute those columns. It
can also park columns below the heap. A schedule is a view, never a
claim that a SWAP or MSTORE was executed. The predecessor must prove
the actual stack and loads match the columns it selects.
-/
import Adder.Proof.Reopen

namespace Adder.Kernel.WordCopy

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node}

def selects {α : Type} [DecidableEq α] (xs : List α) (cols : List Nat) (ys : List α) :=
  all2 (fun i y => decide (nth? xs i = some y)) cols ys

private theorem select_rel {α β : Type} [DecidableEq α] [DecidableEq β] {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : Rel R xs ys) {cols : List Nat} {ts : List α} {vs : List β}
    (ht : selects xs cols ts = true) (hv : selects ys cols vs = true) : Rel R ts vs := by
  induction cols generalizing ts vs with
  | nil => cases ts <;> cases vs <;> simp_all [selects,all2,Rel]
  | cons i cols ih =>
    cases ts with
    | nil => cases ht
    | cons t ts =>
      cases vs with
      | nil => cases hv
      | cons v vs =>
        simp only [selects,all2,Bool.and_eq_true,decide_eq_true_eq] at ht hv
        obtain ⟨z,hz,ok⟩ := rel_nth? _ _ _ _ h ht.1
        rw [hv.1] at hz
        cases hz
        exact ⟨ok,ih ht.2 hv.2⟩

def parked (ps : List (Nat × Tag)) := ps.map fun (o,t) => Seg.word o t

theorem remember {ws : List Seg} {m : Memory} {ps : List (Nat × Tag)}
    (saved : Rel (TagOk μ cd L env g) (ps.map Prod.snd) (ps.map fun p => loadWord m p.1))
    (mem : MemOk μ cd L env g ws m) (regs : RegsOk μ cd L env g ws m) :
    MemOk μ cd L env g (parked ps ++ ws) m ∧ RegsOk μ cd L env g (parked ps ++ ws) m := by
  induction ps with
  | nil => exact ⟨mem,regs⟩
  | cons p ps ih =>
    obtain ⟨hm,hr⟩ := ih saved.2
    exact ⟨fun a ha => holds_same saved.1 (hm a ha),
      regsOk_grew ⟨[Seg.word p.1 p.2],rfl,by simp [Seg.plain,Seg.word],fun _ _ => rfl⟩ hr⟩

def columnsOk (lo : Nat) (stack spills : List Nat) (ps : List (Nat × Tag)) (s u : CState) : Bool :=
  decide (s.pc = u.pc ∧ u.mem = parked ps ++ s.mem) &&
  ps.all (fun p => decide (p.1 + 32 ≤ lo)) &&
  selects s.tags stack u.tags && selects s.tags spills (ps.map Prod.snd)

theorem columns_ok {lo : Nat} {stack spills : List Nat} {ps : List (Nat × Tag)}
    {s u : CState} {m : Machine} {vs : List Nat}
    (check : columnsOk lo stack spills ps s u = true)
    (head : AState μ cd L env g s m)
    (onStack : selects m.stack stack vs = true)
    (inMemory : selects m.stack spills (ps.map fun p => loadWord m.mem p.1) = true) :
    AState μ cd L env g u {m with stack := vs} := by
  simp only [columnsOk,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨pc,mem⟩,_⟩,st⟩,sp⟩ := check
  obtain ⟨⟨atPc,values,hm⟩,hr⟩ := head
  obtain ⟨hm',hr'⟩ := remember (ps := ps) (select_rel values sp inMemory) hm hr
  rw [← mem] at hm' hr'
  exact ⟨⟨atPc.trans pc,select_rel values st onStack,hm'⟩,hr'⟩


/-- The compiler knows the physical order of descriptors and the
    permutation at the header before it knows any concrete payload.
    Accept either certified relocation strategy at this interface. -/
inductive Placement (m u : Memory) (lo : Nat) (ps : List Nat) (xs : List (List Nat)) : Prop where
  | slide : downward lo ps xs = true → Moves 0 m u lo ps xs → Placement m u lo ps xs
  | stage (src : Nat) (t : Memory) : lo ≤ src → Below 0 src ps xs → src + size xs < W →
    Moves 0 m t src ps xs → Moves 0 t u lo (pointers src xs) xs → Placement m u lo ps xs

theorem placed_head {B : Body} {c : Ctx} {ids stack vs ps cols spills : List Nat} {tags : List Tag}
    {pc n r lo : Nat} {σ next : St} {m u : Memory} {slots : List (Nat × Tag)} {head : CState}
    (hc : CtxOk B.nodes c) (bind : handoff c B.anext ids = true)
    (reserved : 32 ≤ lo) (small : lo < 2^64) (few : 2 * ids.length < 2^64)
    (sched : columnsOk lo cols spills slots ⟨pc,fields tags 0 ids,segments lo 0 ids⟩ head = true)
    (step : aturn μ cd L B n (r+1) σ = next)
    (tail : ∀ k, 2*W ≤ k → m k = 0)
    (data : Holds m ps next.arrs) (moved : Placement m u lo ps next.arrs)
    (bounded : ∀ a ∈ next.arrs, a.length < 2^32)
    (live : Rel (TagOk μ cd L (aenv (laid lo (nth (caps next.arrs))) n next r) B.nodes) tags stack)
    (stk : selects (descriptors stack lo next.arrs) cols vs = true)
    (mem : selects (descriptors stack lo next.arrs) spills (slots.map fun p => loadWord u p.1) = true) :
    AState μ cd L (aenv (laid lo (nth (caps next.arrs))) n next r) B.nodes head ⟨pc,vs,u⟩ := by
  subst next
  apply columns_ok (m := ⟨pc,descriptors stack lo (aturn μ cd L B n (r+1) σ).arrs,u⟩) sched _ stk mem
  cases moved with
  | slide ok moves =>
    have h := slide_turn (μ := μ) (cd := cd) (L := L) (B := B) (σ := σ) (n := n) (r := r)
      (pc := pc) (tags := tags) (stack := stack) (ps := ps) (u := u) (outs := B.anext)
      hc bind reserved (Nat.zero_le lo) small few tail
    dsimp only at h
    rw [handoff_ok (μ := μ) (cd := cd) (L := L) (B := B) (σ := σ) (n := n) (r := r) hc bind] at h
    exact h data ok moves bounded live
  | stage src t down safe fit first second =>
    exact reclaim_turn (B := B) (σ := σ) hc bind reserved (Nat.zero_le lo) down small few tail
      data safe fit first second bounded live

/-- Preserve the caller's allocation prefix and replace the moving
    suffix, including its headers. The old suffix is no longer named. -/
def packedLayout (env : Env) (lo j : Nat) (xs : List (List Nat)) : Env :=
  let cap i := if i < j then env.cap i else nth (caps xs) (i-j)
  {env with base := layBase lo cap, cap := cap}

theorem packedLayout_base {j lo : Nat} (fit : Fit env j lo) (xs : List (List Nat)) :
    ∀ i, i ≤ j → (packedLayout env lo j xs).base i = env.base i
  | 0, _ => fit.base0.symm
  | i+1, h => by
    change (packedLayout env lo j xs).base i + 32 * (packedLayout env lo j xs).cap i = _
    rw [fit.adj i, packedLayout_base fit xs i (by omega)]
    simp only [packedLayout, ite_eq_left (show i < j by omega)]

theorem packedLayout_shape (j lo : Nat) (xs : List (List Nat)) :
    Shape (packedLayout env lo j xs) j xs := by
  let E := packedLayout env lo j xs
  suffices ∀ ys i, (∀ q, E.cap (i+q) = nth (caps ys) q) → Shape E i ys from
    this xs j (fun q => by simp [E,packedLayout]; omega)
  intro ys
  induction ys with
  | nil => exact fun _ _ => trivial
  | cons a ys ih =>
    intro i h
    exact ⟨h 0,h 1,ih (i+2) (fun q => by rw [Nat.add_assoc, Nat.add_comm 2, h]; rfl)⟩

/-- The caller's prefix is fixed in both phases of a moving loop.
    The loop proof supplies the logical invariant at each successful
    back edge, independently of the number of moving descriptors. -/
def Moving (A E : Env) (j lo : Nat) (logical : Prop) :=
  Fit E j lo ∧ E.base j + 32 < 2^64*(j+1) ∧
  E.kept = A.kept ∧ E.saved = A.saved ∧
  (∀ i, i ≤ j → E.base i = A.base i) ∧ (∀ i, i < j → E.cap i = A.cap i) ∧ logical

theorem moving_pack {A F : Env} {j lo : Nat} {logical : Prop} (x : List Nat) (xs : List (List Nat))
    (hf : Fit F j lo) (room : F.base j + 32 < 2^64*(j+1))
    (kept : F.kept = A.kept) (saved : F.saved = A.saved)
    (base : ∀ i, i ≤ j → F.base i = A.base i) (cap : ∀ i, i < j → F.cap i = A.cap i)
    (h : logical) : Moving A (packedLayout F lo j (x::xs)) j lo logical := by
  let P := packedLayout F lo j (x::xs)
  have addr : P.base j = F.base j := packedLayout_base hf _ _ (Nat.le_refl _)
  have one := (packedLayout_shape (env := F) j lo (x::xs)).1
  have bound : P.base j + 32 < 2^64*(j+1) := by rw [addr]; exact room
  have fits : Fit P j lo := by
    refine ⟨hf.lo32,rfl,fun _ => rfl,hf.few,?_,?_⟩
    · rw [one]; decide
    · rw [one,Nat.mul_one]; exact bound
  refine ⟨fits,bound,kept,saved,?_,?_,h⟩
  · exact fun i hi => (packedLayout_base hf _ i hi).trans (base i hi)
  · intro i hi
    change (if i < j then F.cap i else _) = _
    rw [ite_eq_left hi,cap i hi]

theorem packedLayout_end {j lo : Nat} (fit : Fit env j lo) (xs : List (List Nat)) :
    (packedLayout env lo j xs).base (j + 2*xs.length) = env.base j + size xs := by
  let E := packedLayout env lo j xs
  have aux : ∀ ys i, Shape E i ys → E.base (i + 2*ys.length) = E.base i + size ys := by
    intro ys
    induction ys with
    | nil => intro i _; simp [size]
    | cons a ys ih =>
      intro i h
      have adj (k : Nat) : E.base (k+1) = E.base k + 32 * E.cap k := rfl
      rw [List.length_cons,show i+2*(ys.length+1)=i+2+2*ys.length by omega,
        ih _ h.2.2,adj (i+1),adj i,h.1,h.2.1,size,width]
      omega
  exact (aux xs j (packedLayout_shape j lo xs)).trans
    (congrArg (· + size xs) (packedLayout_base fit xs _ (Nat.le_refl _)))

theorem cleanTail {ws : List Seg} {m : Memory} (hr : RegsOk μ cd L env g ws m)
    (check : ws.all (coverOk [Slice.reserve]) = true) : ∀ k, 2*W ≤ k → m k = 0 := by
  apply hr.fresh
  intro w hw k hk
  obtain ⟨u,hu,h⟩ := cover_sub (env' := env) rfl rfl (fun i l => hr.fit w i l hw) (List.all_eq_true.mp check w hw) hk
  have eu := List.mem_singleton.mp hu
  subst u
  exact h.2

/-- Restore the stack and moving regions over an arbitrary allocation
    prefix. Only the explicitly rebound columns are exposed. -/
theorem packedSuffix {B : Body} {c : Ctx} {ids outs stack vs cols : List Nat}
    {tags : List Tag} {pc n r lo j : Nat} {σ : St} {u : Memory}
    {head : CState} {xs : List (List Nat)}
    (hc : CtxOk B.nodes c) (bind : bindArrays c B.anext ids outs = true)
    (fit : Fit env j lo) (few : j + 2 * ids.length < 2^64)
    (sched : columnsOk lo cols [] [] ⟨pc,fields tags j ids,segments lo j ids⟩ head = true)
    (tail : ∀ k, 2*W ≤ k → u k = 0)
    (values : outs.map (aden μ cd L (loopEnv n σ (r+1)) B.nodes) = xs)
    (data : Payloads u (pointers (env.base j) xs) xs)
    (bounded : ∀ a ∈ xs, a.length < 2^32)
    (room : env.base j + size xs < W)
    (actual : selects (descriptors stack (env.base j) xs) cols vs = true) :
    let next := aturn μ cd L B n (r+1) σ
    let E := aenv (packedLayout env lo j xs) n next r
    Rel (TagOk μ cd L E B.nodes) tags stack →
    AState μ cd L E B.nodes head ⟨pc,vs,u⟩ := by
  intro next E live
  have same : E.base j = env.base j := packedLayout_base fit xs _ (Nat.le_refl _)
  have vals : ids.map (aden μ cd L E B.nodes) = xs := by
    refine Eq.trans (List.map_congr_left ?_) ((bindArrays_ok hc bind).trans values)
    exact fun i _ => aden_regs μ cd L _ _ _ i
  have adj : ∀ i, E.base (i+1) = E.base i + 32 * E.cap i := fun _ => rfl
  have short : E.base j < 2^64 * (j+1) := by rw [same]; have := fit.fits; omega
  have shape : Shape E j xs := packedLayout_shape (env := withRegs env (loopEnv n next r)) j lo xs
  rw [← same] at data room actual
  obtain ⟨mem,regs⟩ := reopenPayloads (env := E) (lo := lo) (j := j)
    rfl fit.lo32 adj few short bounded shape vals data tail
  exact columns_ok (m := ⟨pc,descriptors stack (E.base j) xs,u⟩) sched
    ⟨⟨rfl,descriptors_ok adj room shape vals live,mem⟩,regs⟩ actual rfl


/-- Columns below the compaction floor have to survive both the physical
    writes and the logical change of iteration. A word in the copy
    routine's scratch window cannot be carried by this rule. -/
def fixedWord (boundary : Nat) : Tag → Bool
  | .addr i => decide (i ≤ boundary)
  | .lit _ | .kept _ | .is _ | .len _ | .word _ => true
  | _ => false

def fixedOk (μ : Nat) (c : Ctx) (next anext : List Nat) (n lo j cut : Nat)
    (old : List Seg) (ps : List (Nat × Nat)) (ts : List (Nat × Tag)) : Bool :=
  ps.all (fun (i,a) => decide (i < j) &&
    match regionAt i old 0 with
    | some (b,.arr x) => decide (b = lo) && arrTurn c anext a x
    | _ => false) &&
  ts.all (fun (o,t) => decide (o+32 ≤ cut) && fixedWord j t &&
    match lookupWord old o with
    | some b => keptOr (aslotTurn μ c next anext n [] 0) t b
    | none => false)

def fixedRegions (lo : Nat) (ps : List (Nat × Nat)) :=
  ps.map fun (i,a) => Seg.mk (.region i lo) 0 (.arr a) 0

private theorem fixedTag {xs : List (List Nat)} {lo j n r : Nat} {σ : St} {v : Nat}
    (fit : Fit env j lo) (t : Tag) (ht : fixedWord j t = true)
    (ok : TagOk μ cd L (aenv env n σ r) g t v) :
    TagOk μ cd L (aenv (packedLayout env lo j xs) n σ r) g t v := by
  have eqA : aden μ cd L (aenv (packedLayout env lo j xs) n σ r) g =
      aden μ cd L (aenv env n σ r) g := by
    funext a
    exact (aden_regs _ _ _ _ _ _ _).trans (aden_regs _ _ _ _ _ _ _).symm
  have eqD : den μ cd L (aenv (packedLayout env lo j xs) n σ r) g =
      den μ cd L (aenv env n σ r) g := by
    funext a
    exact (den_regs _ _ _ _ _ _ _).trans (den_regs _ _ _ _ _ _ _).symm
  cases t <;> simp only [fixedWord,decide_eq_true_eq] at ht <;> try contradiction
  all_goals try first | exact ok | (simp only [TagOk,eqA,eqD]; exact ok)
  rename_i i
  exact ⟨ok.1.trans (packedLayout_base fit xs i ht).symm,ok.2⟩

theorem fixedPrefix [Modulus μ] {B : Body} {c : Ctx} {xs : List (List Nat)} {lo j cut n r : Nat}
    {σ : St} {s head : CState} {m u : Machine} {ps : List (Nat × Nat)} {ts : List (Nat × Tag)}
    (hc : CtxOk B.nodes c) (fit : Fit env j lo)
    (test : fixedOk μ c B.next B.anext n lo j cut s.mem ps ts = true)
    (st : AState μ cd L (aenv env n σ (r+1)) B.nodes s m)
    (keep : ∀ i, i < cut → u.mem i = m.mem i)
    (live : ∀ i, lo ≤ i → i < env.base j → u.mem i = m.mem i) :
    let E := aenv (packedLayout env lo j xs) n (aturn μ cd L B n (r+1) σ) r
    AState μ cd L E B.nodes head u →
    AState μ cd L E B.nodes {head with mem := parked ts ++ (fixedRegions lo ps ++ head.mem)} u := by
  intro E hu
  simp only [fixedOk,Bool.and_eq_true,List.all_eq_true] at test
  obtain ⟨arrs,slots⟩ := test
  have saved : Rel (TagOk μ cd L E B.nodes) (ts.map Prod.snd) (ts.map fun p => loadWord u.mem p.1) := by
    clear arrs
    induction ts with
    | nil => trivial
    | cons p ts ih =>
      obtain ⟨⟨low,stable⟩,h⟩ := slots p (.head _)
      refine ⟨?_,ih (fun q hq => slots q (.tail _ hq))⟩
      split at h
      · rename_i b eq
        have read : loadWord u.mem p.1 = loadWord m.mem p.1 := by
          apply loadWord_congr
          intro i hi
          exact keep _ (by simp only [decide_eq_true_eq] at low; omega)
        dsimp only; rw [read]
        exact fixedTag fit _ stable (keptOr_sound (env' := aenv env n (aturn μ cd L B n (r+1) σ) r) (env := aenv env n σ (r+1)) rfl (aslotTurn_sound (σ := σ) (r := r) hc (K := []) trivial) _ _ _ h
          (mem_lookup _ _ _ _ st.1.2.2 eq))
      · contradiction
  have frames : MemOk μ cd L E B.nodes (fixedRegions lo ps ++ head.mem) u.mem ∧
      RegsOk μ cd L E B.nodes (fixedRegions lo ps ++ head.mem) u.mem := by
    induction ps with
    | nil => exact ⟨hu.1.2.2,hu.2⟩
    | cons p ps ih =>
      obtain ⟨i,a⟩ := p
      obtain ⟨mem,regs⟩ := ih (fun q hq => arrs q (.tail _ hq))
      obtain ⟨small,h⟩ := arrs (i,a) (.head _)
      have hi : i < j := of_decide_eq_true small
      split at h
      · rename_i b x eq
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        rw [h.1] at eq
        obtain ⟨w,hw,hp,_⟩ := regionAt_mem _ _ 0 _ _ eq
        have fi := st.2.fit _ _ _ hw hp
        have ei : E.base i = env.base i := packedLayout_base fit xs _ (by omega)
        have ci : E.cap i = env.cap i := ite_eq_left hi
        have ok : Fit E i lo := ⟨fi.lo32,rfl,fun _ => rfl,fi.few,by rw [ci]; exact fi.small,
          by rw [ei,ci]; exact fi.fits⟩
        refine ⟨memOk_region mem (fun _ _ => rfl),⟨?_,?_,?_⟩⟩
        · intro k b t found
          change regionAt k (⟨.region i lo,0,.arr a,0⟩ :: _) 0 = _ at found
          simp only [regionAt] at found
          cases e : Nat.beq i k with
          | false => rw [e] at found; exact regs.content _ _ _ found
          | true =>
            simp only [e,cond,Nat.zero_le,ite_true] at found
            cases found
            rw [← Nat.eq_of_beq_eq_true e]
            intro cell hc'
            cases hc'
            have val : aden μ cd L E B.nodes a = aden μ cd L (aenv env n σ (r+1)) B.nodes x :=
              (aden_regs _ _ _ _ _ _ _).trans ((aden_regs _ _ _ env _ _ _).symm.trans
                (arrTurn_sound hc _ _ h.2))
            obtain ⟨len,words⟩ := st.2.holds _ _ _ eq x rfl
            simp only [Cell.read,val,ei,ci]
            refine ⟨len,fun k hk => Eq.trans ?_ (words k hk)⟩
            apply loadWord_congr
            intro y hy
            have low : lo ≤ env.base i := fi.lo_le
            have endi := base_apart fit.adj hi
            exact live _ (by omega) (by omega)
        · intro w k l hw hp
          rcases List.mem_cons.mp hw with rfl | hw
          · cases hp; exact ok
          · exact regs.fit _ _ _ hw hp
        · exact fun F hF => regs.fresh F (fun w hw => hF w (.tail _ hw))
      · contradiction
  have h := remember (ps := ts) saved frames.1 frames.2
  exact ⟨⟨hu.1.1,hu.1.2.1,h.1⟩,h.2⟩
end Adder.Kernel.WordCopy

namespace Adder.Kernel.WordCopy

/-- Before the first move the argument descriptors can point anywhere
    in the caller's frame. After a successful turn they point into a
    packed suffix. Check both forks, including a zero-trip exit in the
    original layout. The turn chooses the new layout and must supply its
    entire invariant. A refusal is propagated in source order. -/
theorem relocating [Modulus μ] {cd : Call} {L : Loops} {B : Body} {c : Ctx}
    (hc : CtxOk B.nodes c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {X : List Nat → Prop} {reqs : List (Nat × List Nat)}
    (req : B.requires = turnReqs reqs (nestedReq B.requires)) (total : B.stop = none)
    {n steps : Nat} (arity : B.next.length = n)
    (head taken exit : Bool → CState) (I : Bool → Env → Nat → St → Prop)
    {wit : List Nat} (fork : ∀ moved, aforkOk μ c steps (head moved) n (taken moved) (exit moved) wit = true)
    (body : ∀ moved E r σ m,
      let e := aenv E n σ (r+1)
      let next := aturn μ cd L B n (r+1) σ
      I moved E (r+1) σ → AState μ cd L e B.nodes (taken moved) m →
      (∀ E' m', TurnResult μ cd L e B reqs none → I true E' r next →
        AState μ cd L (aenv E' n next r) B.nodes (head true) m' → Q m') →
      (∀ d, TurnResult μ cd L e B reqs (some d) → X d) → Q m) :
    ∀ r moved E σ m, I moved E r σ → AState μ cd L (aenv E n σ r) B.nodes (head moved) m →
    (∀ σ' moved' E' u, turns μ cd L B r σ = .done σ' → I moved' E' 0 σ' →
      AState μ cd L (aenv E' n σ' 0) B.nodes (exit moved') u → Q u) →
    (∀ d, turns μ cd L B r σ = .failed d → X d) → Q m := by
  subst n
  intro r
  induction r with
  | zero =>
    intro moved E σ m inv st done' _
    refine afork_to hc hq (fork moved) st (fun nz => ?_) (fun _ u hu => done' σ moved E u rfl inv hu)
    simp [aenv_apply] at nz
  | succ r ih =>
    intro moved E σ m inv st done' fail
    refine afork_to hc hq (fork moved) st (fun _ u hu => ?_) (fun zero => ?_)
    · refine body moved E r σ u inv hu ?_ (fun d h => fail d (turns_fail _ _ _ _ _ _ _ (aturn_fails req h)))
      intro E' m' asking inv' st'
      have goes := turns_go μ cd L B r σ _ (aturn_goes req asking (by rw [total]; trivial))
      refine ih true E' _ m' inv' st' ?_ ?_
      · exact fun σ' phase e' t h => done' σ' phase e' t (goes.trans h)
      · exact fun d h => fail d (goes.trans h)
    · simp [aenv_apply] at zero

end Adder.Kernel.WordCopy
