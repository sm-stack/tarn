/- What an entry can do, for claims about every call of a contract. Any
   calldata either reverts in the decoder or runs one handler, so a claim
   about the entry follows from one claim for each. Which handler runs is
   said by `route_encodeCall` and `route_miss` and, for calldata of which only
   the selector and the length are known, by `dispatch_hit` and `route_hit`. -/
import Tarn.Tx.ExternalProof
import Tarn.Tx.Answers
import Tarn.Tx.Link
import Tarn.Tx.Normalize

namespace Tarn.Tx.External
open Surface Prelude

private def Passes {α X : Type} (r : May α) (k : X → May α) : Prop :=
  (∃ e, r = .error e) ∨ ∃ x, r = k x

private theorem passes_bind {α X : Type} (x : May X) (k : X → May α) : Passes (x.bind k) k := by
  cases x
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

private theorem readParam_passes {α : Type} (cd : Call) (w i : Nat) (p : ABI.AbiParam)
    (k : p.Value → May α) : Passes (ABI.readParam cd w i p k) k := by
  have next {X : Type} (x : May X) (f : X → p.Value) : Passes (x.bind fun a => k (f a)) k :=
    (passes_bind x _).imp_right fun ⟨a,h⟩ => ⟨f a,h⟩
  cases p with
  | tail | bool | address | field => exact next _ _
  | tuple _ _ d => cases d; exact .inr ⟨_,rfl⟩; exact next _ _
  | uint256 | bytes32 | nat => exact .inr ⟨_,rfl⟩
  | int bits =>
    unfold ABI.readParam
    dsimp only
    split
    · exact next _ fun _ => IntN.read cd _
    · exact .inr ⟨_,rfl⟩

private theorem readParams_passes {α : Type} (cd : Call) (w : Nat) : ∀ (ps : List ABI.AbiParam) (i : Nat)
    (k : ABI.ParamsType ps → May α), Passes (ABI.readParams cd w ps i k) k
  | [], _, _ => .inr ⟨(),rfl⟩
  | p :: ps, i, k => by
    rcases readParam_passes cd w i p (fun x => ABI.readParams cd w ps (i+p.width) fun xs => k (x,xs)) with h | ⟨x,h⟩
    · exact .inl h
    · rcases readParams_passes cd w ps (i+p.width) (fun xs => k (x,xs)) with ⟨e,g⟩ | ⟨xs,g⟩
      · exact .inl ⟨e,h.trans g⟩
      · exact .inr ⟨(x,xs),h.trans g⟩

private theorem paidArm_passes (cd : Call) (m : Method) : Passes (ABI.paidArm cd m) (m.handler cd) := by
  unfold ABI.paidArm ABI.arm
  dsimp only
  repeat' split
  all_goals first | exact .inl ⟨_,rfl⟩ | exact readParams_passes ..

private theorem select_cases (cd : Call) (hit : Method → May Entry) (miss : May Entry) : ∀ ms : List Method,
    ABI.selectMethod cd hit miss ms = miss ∨ ∃ m ∈ ms, ABI.selectMethod cd hit miss ms = hit m
  | [] => .inl rfl
  | m :: ms => by
    unfold ABI.selectMethod
    split
    · exact .inr ⟨m,List.mem_cons_self ..,rfl⟩
    · exact (select_cases cd hit miss ms).imp_right fun ⟨x,mem,h⟩ => ⟨x,List.mem_cons_of_mem _ mem,h⟩

theorem dispatch_cases (ms : List Method) (cd : TxCall) (s : Own) :
    (∃ e, dispatch ms cd s = .reverts e) ∨
    ∃ m ∈ ms, ∃ xs, dispatch ms cd s = run (m.handler cd.toCall xs) cd s := by
  unfold dispatch ABI.dispatch
  dsimp only
  split
  · rcases select_cases cd.toCall (ABI.paidArm cd.toCall) (.error []) ms with h | ⟨m,mem,h⟩
    · rw [h]; exact .inl ⟨_,rfl⟩
    · rw [h]
      rcases paidArm_passes cd.toCall m with ⟨e,g⟩ | ⟨xs,g⟩
      · rw [g]; exact .inl ⟨e,rfl⟩
      · rw [g]; exact .inr ⟨m,mem,xs,rfl⟩
  · exact .inl ⟨_,rfl⟩

/-- A claim about every run of an entry follows from the claim about a
    revert, each method, `receive` and `fallback`. -/
theorem route_all {ms : List Method} {receive : Option Entry} {miss : Entry} {cd : TxCall} {s : Own}
    {P : Run → Prop} (fails : ∀ e, P (.reverts e))
    (methods : ∀ m ∈ ms, ∀ xs, P (run (m.handler cd.toCall xs) cd s))
    (empty : ∀ f, receive = some f → P (f cd s)) (other : P (miss cd s)) :
    P (route ms receive miss cd s) := by
  have rest : P ((if named ms cd.toCall then dispatch ms cd else miss cd) s) := by
    split
    · rcases dispatch_cases ms cd s with ⟨e,h⟩ | ⟨m,mem,xs,h⟩ <;> rw [h]
      · exact fails e
      · exact methods m mem xs
    · exact other
  cases receive with
  | none => exact rest
  | some f =>
    unfold route
    dsimp only
    split
    · exact empty f rfl
    · exact rest

/-! ### From a selector to its method

For calldata that is only known to name a method and to be long enough, with
whatever trails. `args` says what the decoder makes of it. For words it holds
by `rfl`, and `checked_address` rewrites an address. -/

theorem checked_address {x : Nat} (h : x < 2^160) : Prelude.checkedAddress x = .ok x := by
  simp [Prelude.checkedAddress,Prelude.checkedWord,wlt,show 1 <<< 160 = (2^160 : Nat) by decide,h]

/-- The entry runs the method that the selector names. -/
theorem dispatch_hit {ms : List Method} {m : Method} {f : Entry} {cd : TxCall} {s : Own}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (sel : Prelude.selector cd.toCall = m.selector.toNat)
    (pay : m.payable = true ∨ callValue cd.toCall = 0) (size : 4 + 32 * ABI.width m.params ≤ dataSize cd.toCall)
    (args : m.invoke cd.toCall = .ok f)
    (good : ∀ b ∈ ABI.overlaps cd.toCall (ABI.width m.params) m.params 0, b = 0 := by intro _ h; cases h) :
    dispatch ms cd s = f cd s := by
  unfold dispatch
  rw [ABI.paid_hit _ distinct mem sel pay size good,args]
  rfl

/-- The same with a `receive` or a `fallback`. -/
theorem route_hit {ms : List Method} {m : Method} {receive : Option Entry} {miss f : Entry} {cd : TxCall} {s : Own}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (sel : Prelude.selector cd.toCall = m.selector.toNat)
    (pay : m.payable = true ∨ callValue cd.toCall = 0) (size : 4 + 32 * ABI.width m.params ≤ dataSize cd.toCall)
    (args : m.invoke cd.toCall = .ok f)
    (good : ∀ b ∈ ABI.overlaps cd.toCall (ABI.width m.params) m.params 0, b = 0 := by intro _ h; cases h) :
    route ms receive miss cd s = f cd s := by
  have hit : named ms cd.toCall = true := by
    simp only [named,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq]
    exact ⟨by omega,m,mem,sel⟩
  have some : dataSize cd.toCall ≠ 0 := by omega
  rw [← dispatch_hit distinct mem sel pay size args good]
  cases receive <;> simp only [route,hit,some,ite_true,ite_false]

/-- Without either, calldata that names no method reverts, as if `fallback` did. -/
theorem dispatch_route (ms : List Method) : dispatch ms = route ms none (throw []) := by
  funext cd s
  unfold route
  dsimp only
  split
  · rfl
  rename_i no
  unfold dispatch ABI.dispatch
  dsimp only
  split
  case isFalse => rfl
  rename_i enough
  have miss : ∀ l : List Method, named l cd.toCall = false →
      ABI.selectMethod cd.toCall (ABI.paidArm cd.toCall) (.error []) l = .error [] := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons m l ih =>
      intro no
      simp only [named,enough,decide_true,Bool.true_and,List.any_cons,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
      rw [ABI.selectMethod]
      have other : Prelude.selector cd.toCall ≠ m.selector.toNat := no.1
      simp only [weq,other,ite_false]
      exact ih (by simpa only [named,enough,decide_true,Bool.true_and] using no.2)
  rw [miss ms (Bool.eq_false_iff.mpr no)]
  rfl

/-- A handler that rejects value runs or reverts. -/
theorem unpaid_all {f : Entry} {cd : TxCall} {s : Own} {P : Run → Prop}
    (fails : P (.reverts [])) (runs : P (f cd s)) : P (unpaid f cd s) := by
  have eq : unpaid f cd s = if callValue cd.toCall = 0 then f cd s else .reverts [] := by
    unfold unpaid Core.callValue
    change Run.bind ((Core.req (decide (callValue cd.toCall = 0)) [] : Tx Unit) cd s) (fun _ => f cd) = _
    rw [req_apply]
    by_cases free : callValue cd.toCall = 0 <;> simp only [free,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,Run.bind]
  rw [eq]
  split
  · exact runs
  · exact fails

/-! ### From a call in Solidity's encoding to a postcondition

`model` is what `Verified.bytecode` says of this call, so a runtime with an
image or immutable words after it fits too. `ok` says that the arguments
encode, `pay` that the method takes the value. Every answer that `allowed`
leaves is covered, and nothing is said of the others. -/

/-- The runtime, called with the encoding of `vs`, runs a tree whose every
    allowed path ends in `post`, if the method with those arguments does. -/
theorem encodedCall_wp {ms : List Method} {m : Method} {vs : List SolidityABI.AbiValue}
    {code : List Nat} {allowed : Allowed} {post : Resolved → Prop}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (ok : ABI.Canonical m vs)
    (cd : TxCall) (pre : Own) (pay : m.payable = true ∨ cd.value = 0)
    (model : Runs (input m vs cd) pre code (dispatch ms (input m vs cd) pre))
    (spec : Run.wp allowed (invoked m vs cd (input m vs cd) pre) post) :
    ∃ r, Runs (input m vs cd) pre code r ∧ Run.wp allowed r post :=
  ⟨_,runs_encodeCall distinct mem ok cd pre pay model,spec⟩

/-- The same for an entry with a `receive` or a `fallback`. -/
theorem encodedRoute_wp {ms : List Method} {m : Method} {vs : List SolidityABI.AbiValue}
    {code : List Nat} {receive : Option Entry} {miss : Entry} {allowed : Allowed}
    {post : Resolved → Prop}
    (distinct : ABI.Distinct ms) (mem : m ∈ ms) (ok : ABI.Canonical m vs)
    (cd : TxCall) (pre : Own) (pay : m.payable = true ∨ cd.value = 0)
    (model : Runs (input m vs cd) pre code (route ms receive miss (input m vs cd) pre))
    (spec : Run.wp allowed (invoked m vs cd (input m vs cd) pre) post) :
    ∃ r, Runs (input m vs cd) pre code r ∧ Run.wp allowed r post :=
  ⟨_,runs_route distinct mem ok cd pre pay model,spec⟩

/-- What `invoked` runs for a method of `tx_dispatch`: the handler with the
    arguments decoded. -/
theorem invoked_method (sel : BitVec 32) (pay : Bool) (ps : List Scalar)
    (k : ABI.ParamsType (ps.map param) → Entry) (vs : List SolidityABI.AbiValue) (cd : TxCall) :
    invoked (method sel pay ps k) vs cd = k (ABI.decodeArgs (ps.map param) vs) := rfl

end Tarn.Tx.External

namespace Tarn.Tx

/-- What a query reads as (`Query.preserves`) in the terms of `Run.wp`. It
    ends in the state it started from, whatever it was answered. -/
theorem Reads.keeps {s : Own} {r : Run} (h : Reads s r) (allowed : Allowed) :
    r.allAsks (fun q t => q.sharesStorage = false ∧ t = s) ∧ r.wp allowed (Leaves (· = s)) := by
  induction r with
  | ask q t k ih =>
    obtain ⟨same,kind,rest⟩ := h
    refine ⟨⟨⟨?_,same⟩,fun a => (ih a (rest a)).1⟩,fun a _ => (ih a (rest a)).2⟩
    cases q <;> first | rfl | exact absurd kind (by simp [Question.reads])
  | pure _ _ => exact ⟨trivial,h⟩
  | reverts | halts => exact ⟨trivial,trivial⟩
  | raw | destroys => cases h

/-! ### What a source asks

`Run.allAsks` for an action of any type, with one rule for each step. -/

/-- Every question the action asks satisfies `P`. -/
def Tx.Asks {α : Type} (P : Question → Prop) (x : Tx α) : Prop :=
  ∀ cd s, go (x cd s)
where go : RunWith α → Prop
  | .ask q _ k => P q ∧ ∀ a, go (k a)
  | _ => True

namespace Tx.Asks
variable {α β : Type} {P : Question → Prop}

theorem bind {x : Tx α} {k : α → Tx β} (hx : Asks P x) (hk : ∀ a, Asks P (k a)) : Asks P (x >>= k) := by
  intro cd s
  rw [Tx.bind_apply]
  have h := hx cd s
  generalize x cd s = r at h
  induction r with
  | ask q s f ih => exact ⟨h.1,fun a => ih a (h.2 a)⟩
  | pure a s => exact hk a cd s
  | _ => trivial

theorem ofRun {x : Tx (List Nat)} (h : Asks P x) (cd : TxCall) (s : Own) :
    Run.allAsks (fun q _ => P q) (x cd s) := by
  have h := h cd s
  generalize x cd s = r at h
  induction r with
  | ask q s f ih => exact ⟨h.1,fun a => ih a (h.2 a)⟩
  | _ => trivial

/-- An action that asks nothing. -/
theorem none {x : Tx α} (h : ∀ cd s q t k, x cd s ≠ .ask q t k) : Asks P x := by
  intro cd s
  have h := h cd s
  generalize x cd s = r at h
  cases r <;> first | trivial | exact absurd rfl (h _ _ _)

theorem pure (a : α) : Asks P (Pure.pure a : Tx α) := none (by intros; exact nofun)
theorem fail (e : List Nat) : Asks P (throw e : Tx α) := none (by intros; exact nofun)
theorem req (b : Bool) : Asks P (Core.req b [] : Tx Unit) := none (by
  intro cd s; rw [req_apply]; cases b <;> exact nofun)
theorem write (f : Own → Own) : Asks P (Tx.write f) := none (by
  intro cd s; unfold Tx.write; split <;> exact nofun)
theorem view (x : View α) : Asks P x.toTx := none (by
  intro cd s; unfold View.toTx; split <;> exact nofun)
theorem branch {p : Prop} [Decidable p] {x y : Tx α} (hx : Asks P x) (hy : Asks P y) :
    Asks P (if p then x else y) := by split <;> assumption
theorem add (a b : U256) : Asks P (a + b : Tx U256) := none (by
  intro cd s q t k
  change ((if wadd a.val b.val < a.val then throw _ else Pure.pure _) : Tx U256) cd s ≠ _ 
  split <;> exact nofun)
theorem sub (a b : U256) : Asks P (a - b : Tx U256) := none (by
  intro cd s q t k
  change ((if a.val < b.val then throw _ else Pure.pure _) : Tx U256) cd s ≠ _
  split <;> exact nofun)
theorem succeed (r : Bool × List Nat) : Asks P (Tx.succeed r) := branch (pure _) (none (by intros; exact nofun))

theorem call {a v g : Nat} {i : List Nat} (h : P (.call (a % 2^160) v g i)) : Asks P (Tx.call a v g i) := by
  intro cd s
  unfold Tx.call
  split
  · trivial
  · refine ⟨h,fun a => ?_⟩
    cases a <;> trivial

theorem installed (r : Nat × List Nat) : Asks P (Tx.installed r) := branch (none (by intros; exact nofun)) (pure _)

theorem create {v : Nat} {salt : Option Nat} {i : List Nat} (h : P (.create v salt i)) : Asks P (Tx.create v salt i) := by
  intro cd s
  unfold Tx.create
  split
  · trivial
  · refine ⟨h,fun a => ?_⟩
    cases a <;> trivial

end Tx.Asks

end Tarn.Tx
