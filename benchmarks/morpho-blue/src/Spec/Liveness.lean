-- SPDX-License-Identifier: GPL-2.0-or-later
import Spec.Steps

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

namespace Proof
end Proof
open MorphoSpec.Proof

/-! ### Who may do what -/

/-- The five methods of the owner revert for everybody else, in any state and
    whatever the arguments are. -/
theorem Proof.owner_only (cd : TxCall) (s : Own) (other : Address.ofWord cd.sender ≠ ownerOf s) :
    (∀ who, setOwner who cd s = .reverts (stringPayload "not owner")) ∧
    (∀ who, setFeeRecipient who cd s = .reverts (stringPayload "not owner")) ∧
    (∀ irm, enableIrm irm cd s = .reverts (stringPayload "not owner")) ∧
    (∀ lltv, enableLltv lltv cd s = .reverts (stringPayload "not owner")) ∧
    ∀ p fee, setFee p fee cd s = .reverts (stringPayload "not owner") := by
  have no : onlyOwner cd s = .reverts (stringPayload "not owner") := by
    change (Core.req (decide (Address.ofWord cd.sender = ownerOf s)) _ : Tx Unit) cd s = _
    rw [decide_eq_false other]
    unfold Core.req
    rfl
  exact ⟨fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ => Ran.stopped no,
    fun _ _ => Ran.stopped no⟩

section
variable {α β : Type} {allowed : Allowed} {P : Own → Prop} {cd : TxCall} {s : Own} {x : Tx α}

/-- What follows an action holds whatever state the action leaves. -/
private theorem after {k : α → Tx (List Nat)} (h : ∀ a t, Run.wp allowed (k a cd t) (Returned P)) :
    Run.wp allowed ((x >>= k) cd s) (Returned P) := by
  rw [Tx.bind_apply]
  generalize x cd s = r
  induction r with
  | pure a t => exact h a t
  | ask q t f ih => exact fun a _ => ih a
  | _ => trivial
private theorem reading [q : OnlyReads x] {k : α → Tx (List Nat)} (h : ∀ a, Run.wp allowed (k a cd s) (Returned P)) :
    Run.wp allowed ((x >>= k) cd s) (Returned P) := by
  rw [Tx.bind_apply]
  rcases q.ends cd s with ⟨a,_,e⟩ | ⟨e,e'⟩ | e
  · rw [e]; exact h a
  · rw [e']; trivial
  · rw [e]; trivial
private theorem checking {b : Bool} {e : List Nat} {k : Unit → Tx (List Nat)}
    (h : b = true → Run.wp allowed (k () cd s) (Returned P)) : Run.wp allowed ((Core.req b e >>= k) cd s)
        (Returned P) :=
  Run.wp_req.mpr ⟨h,fun _ => trivial⟩
end

/-- Nobody takes from an account that does not trust the caller: the three
    methods that do never return, whatever they are told and asked. -/
theorem Proof.strangers (allowed : Allowed) (cd : TxCall) (s : Own) (who : Address) (no : ¬ Trusted cd s who) :
    (∀ p assets shares to, Run.wp allowed (withdraw p assets shares who to cd s) (Returned fun _ => False)) ∧
    (∀ p assets shares to, Run.wp allowed (borrow p assets shares who to cd s) (Returned fun _ => False)) ∧
    ∀ p assets to, Run.wp allowed ((withdrawCollateral p assets who to >>= fun _ => pure []) cd s)
        (Returned fun _ => False) := by
  have refused {k : Unit → Tx (List Nat)} : Run.wp allowed ((caller >>= fun c =>
      senderAuthorized (Address.ofWord c) who >>= k) cd s) (Returned fun _ => False) := by
    have ne : ¬ Address.ofWord cd.sender = who := fun e => no (.inl e)
    refine Run.wp_caller.mpr ?_
    unfold senderAuthorized
    rw [ite_eq_right ne]
    refine Run.wp_bind.mpr ?_
    change Run.wp allowed ((Core.req (decide (s.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) %
        W = 1)) _ >>= k) cd s) _
    exact checking fun h => absurd (.inr (of_decide_eq_true h)) no
  refine ⟨fun p a n to => ?_,fun p a n to => ?_,fun p a to => ?_⟩
  · unfold withdraw MarketParams.id
    simp only [Tx.bind_assoc]
    exact reading fun _ => reading fun _ => reading fun _ => reading fun _ => reading fun _ => reading fun _ =>
        reading fun _ => refused
  · unfold borrow MarketParams.id
    simp only [Tx.bind_assoc]
    exact reading fun _ => reading fun _ => reading fun _ => reading fun _ => reading fun _ => reading fun _ =>
        reading fun _ => refused
  · unfold withdrawCollateral MarketParams.id
    simp only [Tx.bind_assoc]
    exact reading fun _ => reading fun _ => reading fun _ => reading fun _ => reading fun _ => reading fun _ =>
        reading fun _ => refused

/-! ### Health -/

private theorem wp_replyWord {allowed : Allowed} {cd : TxCall} {s : Own} {d : List Nat} {off : Nat}
    {k : U256 → Tx (List Nat)} {post : Resolved → Prop} :
    Run.wp allowed ((replyWord d off >>= k) cd s) post ↔
      (off + 32 ≤ d.length → Run.wp allowed (k ⟨replyAt d off,replyAt_lt _ _⟩ cd s) post) ∧
      (¬ off + 32 ≤ d.length → post .halts) := by
  rw [Tx.bind_apply]
  unfold replyWord
  split <;> simp only [*, forall_const, false_implies, true_and, and_true, not_true_eq_false,
      not_false_eq_true] <;> rfl

section
variable {cd : TxCall} {s : Own} {p : MarketParams} {m q price : Nat} {P : Own → Prop}

theorem yields_toAssetsUp {x a n : U256} :
    Yields (toAssetsUp x a n) fun c => c.val = (x.val * (a.val + 1) + (n.val + 1000000 - 1)) / (n.val + 1000000) :=
  Yields.add.bind fun _ e => Yields.add.bind fun _ f => by
    rename_i y z
    have := Yields.mulDivUp (a := x) (b := y) (c := z)
    rw [e, f] at this
    exact this

/-- The word that an action gives, under what is known of it. -/
private theorem given {α : Type} {allowed : Allowed} {x : Tx α} {φ : α → Prop} {k : α → Tx (List Nat)} (g : Yields x φ)
    (h : ∀ a, φ a → Run.wp allowed (k a cd s) (Returned P)) : Run.wp allowed ((x >>= k) cd s) (Returned P) := by
  rw [Tx.bind_apply]
  rcases g cd s with ⟨a,f,e⟩ | ⟨e,e'⟩ | e
  · rw [e]; exact h a f
  · rw [e']; trivial
  · rw [e]; trivial

/-- The oracle's answer is the price. -/
private theorem priced {k : U256 → Tx (List Nat)} (lt : price < W)
    (h : Run.wp (Quoted p.oracle price) (k ⟨price,lt⟩ cd s) (Returned P)) :
    Run.wp (Quoted p.oracle price) ((liftM (IOracle.price p.oracle) >>= k) cd s) (Returned P) := by
  intro ⟨ok,d⟩ ⟨_,ans⟩
  have ans := ans (Nat.mod_eq_of_lt p.oracle.bound)
  cases ok
  · trivial
  have ans : replyAt d 0 = price := ans rfl
  have steps : (Query.succeed (true,d) >>= fun _ => Query.replySize d >>= fun size =>
      Core.req (decide (32 ≤ size)) [] >>= fun _ => Query.replyWord d 0 >>= fun w => (pure w : Query U256)) cd s =
      (Core.req (decide (32 ≤ d.length % W)) [] >>= fun _ => Query.replyWord d 0 >>= fun w =>
          (pure w : Query U256)) cd s := rfl
  change Run.wp _ (Run.bind (Asking.run s ((Query.succeed (true,d) >>= fun _ => Query.replySize d >>= fun size =>
    Core.req (decide (32 ≤ size)) [] >>= fun _ => Query.replyWord d 0 >>= fun w => (pure w : Query U256)) cd s)) _) _
  rw [steps]
  unfold Core.req
  by_cases size : 32 ≤ d.length % W
  · have fits : 0 + 32 ≤ d.length := Nat.le_trans size (Nat.mod_le ..)
    rw [decide_eq_true size]
    change Run.wp _ (Run.bind (Asking.run s (Asking.bind (if 0 + 32 ≤ d.length then .ok (⟨replyAt d 0,
        replyAt_lt _ _⟩ : U256) else .halts)
      fun w => .ok w)) _) _
    rw [ite_eq_left fits]
    change Run.wp _ (k (⟨replyAt d 0,replyAt_lt _ _⟩ : U256) cd s) _
    subst ans
    exact h
  · rw [decide_eq_false size]
    trivial

/-- What `healthyAt` answers. -/
private theorem judged {allowed : Allowed} {k : Bool → Tx (List Nat)} {shares unit : U256}
    (e : shares.val = borrowShares s q)
    (h : Run.wp allowed (k (decide (debt s m q ≤ limit s q unit.val p.lltv.val)) cd s) (Returned P)) :
    Run.wp allowed ((healthyAt p ⟨m⟩ ⟨q⟩ shares unit >>= k) cd s) (Returned P) := by
  unfold healthyAt
  simp only [Tx.bind_assoc]
  refine Ran.wp (v := ⟨borrowAssets s m,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩) rfl ?_
  refine Ran.wp (v := ⟨borrowTotal s m,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩) rfl ?_
  refine given yields_toAssetsUp fun owed e1 => ?_
  refine Ran.wp (v := ⟨collateral s q,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩) rfl ?_
  refine given Yields.mulDivDown fun value e2 => given Yields.mulDivDown fun most e3 => ?_
  have same : decide (owed ≤ most) = decide (debt s m q ≤ limit s q unit.val p.lltv.val) := by
    have a : owed.val = debt s m q := by rw [e1, e]; rfl
    have b : most.val = limit s q unit.val p.lltv.val := by rw [e3, e2]; rfl
    exact decide_eq_decide.mpr (by rw [← a, ← b]; exact Iff.rfl)
  rw [Tx.pure_bind, same]
  exact h
end

section
variable {cd : TxCall} {s : Own} {p : MarketParams} {who : Address}
theorem at_id : p.id cd s = .pure (Word256.ofNat (idOf cd p)) s := by
  unfold MarketParams.id Core.hashPacked; rfl
theorem at_market : (liftM (Morpho.market.at (Word256.ofNat (idOf cd p))) : Tx _) cd s = .pure
    ⟨marketAt cd (idOf cd p)⟩ s := by
  change RunWith.pure (⟨marketAt cd (Word256.ofNat (idOf cd p) : Bytes32).val⟩ : At Market) s = _
  rw [word]
private theorem at_position : (liftM (Morpho.position.at (Word256.ofNat (idOf cd p)) who) : Tx _) cd s =
    .pure ⟨positionAt cd (idOf cd p) who.val⟩ s := by
  change RunWith.pure (⟨positionAt cd (Word256.ofNat (idOf cd p) : Bytes32).val who.val⟩ : At Position) s = _
  rw [word]
end

/-- Health is about the storage alone. -/
private theorem Healthy.of {s t : Own} {m q price lltv : Nat} (e : t.slot = s.slot) (h : Healthy s m q price lltv) :
    Healthy t m q price lltv := by
  unfold Healthy debt limit borrowShares borrowAssets borrowTotal collateral at *
  rw [e]; exact h

private theorem required {cd : TxCall} {s : Own} {p : MarketParams} {m q price : Nat} {P : Own → Prop}
    {k : Unit → Tx (List Nat)}
    (lt : price < W) (h : Healthy s m q price p.lltv.val → Run.wp (Quoted p.oracle price) (k () cd s) (Returned P)) :
    Run.wp (Quoted p.oracle price) ((requireHealthy p ⟨m⟩ ⟨q⟩ >>= k) cd s) (Returned P) := by
  unfold requireHealthy
  simp only [Tx.bind_assoc]
  refine Ran.wp (v := ⟨borrowShares s q,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩) rfl ?_
  split
  · simp only [Tx.bind_assoc]
    exact priced lt (judged rfl (checking fun ok => h (.inr (of_decide_eq_true ok))))
  · rename_i none
    exact h (.inl (congrArg Word256.val (Decidable.not_not.mp none)))

/-- What is left of a method once the account was found healthy: a payment. -/
private theorem paid {cd : TxCall} {s : Own} {token to : Address} {a : U256} {P : Own → Prop} {o : Address}
    {price : Nat}
    {out : List Nat} (h : ∀ t : Own, t.slot = s.slot → P t) :
    Run.wp (Quoted o price) ((safeTransfer token to a >>= fun _ => pure out) cd s) (Returned P) := by
  unfold safeTransfer
  simp only [Tx.bind_assoc]
  intro n _
  refine checking fun _ => ?_
  intro g _
  show Run.wp _ ((call _ _ _ _ >>= _) cd s) _
  refine Run.wp_call.mpr ⟨fun _ => trivial,fun _ => ⟨fun d _ => checking (fun no => nomatch no),
      fun d st added same => ?_⟩⟩
  exact checking fun _ => reading fun _ => h _ same.1

/-- Whoever borrows is healthy afterwards, or owes nothing. The callees are
    any that leave the storage of Morpho as it is, and the oracle's price is
    `price` during the call. -/
theorem Proof.borrow_healthy (cd : TxCall) (s : Own) (p : MarketParams) (a n : U256) (who to : Address) (price : Nat)
    (lt : price < W) :
    Run.wp (Quoted p.oracle price) (borrow p a n who to cd s) (Returned fun t =>
      Healthy t (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) := by
  have last (ta ts a n : U256) (t : Own) : Run.wp (Quoted p.oracle price)
      (borrowed ⟨marketAt cd (idOf cd p)⟩ (Word256.ofNat (idOf cd p)) p who to ta ts a n cd t) (Returned fun t =>
      Healthy t (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) := by
    unfold borrowed
    refine Ran.wp (v := ⟨positionAt cd (idOf cd p) who.val⟩) at_position ?_
    refine after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ =>
      after fun _ _ => after fun _ _ => after fun _ u => ?_
    refine required lt fun ok => reading fun _ => reading fun _ => checking fun _ => reading fun _ => ?_
    unfold Borrow.emit
    refine Run.wp_emit.mpr ⟨fun _ => trivial,fun _ => paid fun t e => ok.of e⟩
  unfold borrow
  refine Ran.wp (v := Word256.ofNat (idOf cd p)) at_id ?_
  refine Ran.wp (v := ⟨marketAt cd (idOf cd p)⟩) at_market ?_
  refine after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ =>
    after fun _ _ => after fun _ _ => after fun _ _ => ?_
  split <;> exact after fun _ _ => last ..

theorem Proof.withdrawCollateral_healthy (cd : TxCall) (s : Own) (p : MarketParams) (a : U256) (who to : Address)
    (price : Nat)
    (lt : price < W) :
    Run.wp (Quoted p.oracle price) ((withdrawCollateral p a who to >>= fun _ => pure []) cd s) (Returned fun t =>
      Healthy t (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) := by
  unfold withdrawCollateral
  simp only [Tx.bind_assoc]
  refine Ran.wp (v := Word256.ofNat (idOf cd p)) at_id ?_
  refine Ran.wp (v := ⟨marketAt cd (idOf cd p)⟩) at_market ?_
  refine after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ => after fun _ _ =>
      after fun _ _ => ?_
  refine Ran.wp (v := ⟨positionAt cd (idOf cd p) who.val⟩) at_position ?_
  refine after fun _ _ => after fun _ _ => after fun _ _ => after fun _ u => ?_
  refine required lt fun ok => reading fun _ => ?_
  unfold WithdrawCollateral.emit
  exact Run.wp_emit.mpr ⟨fun _ => trivial,fun _ => paid fun t e => ok.of e⟩

/-! ### In the block of the last accrual -/

/-- Then a method has no interest to add. -/
private theorem accrue_none {cd : TxCall} {s : Own} {p : MarketParams} {id : Bytes32} {m : Nat}
    (same : Current cd s m) :
    accrue p id ⟨m⟩ cd s = .pure () s := by
  have t : now cd s = .pure ⟨lastUpdate s m,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩ s := by
    change RunWith.pure (⟨wadd (cd.blockCtx.timestamp % W) 0,_⟩ : U256) s = _
    have e : wadd (cd.blockCtx.timestamp % W) 0 = lastUpdate s m := by
      rw [same]; unfold wadd; rw [Nat.add_zero]; exact Nat.mod_mod _ _
    simp only [e]
  have g : (liftM (Market.lastUpdate.getAt ⟨m⟩) : Tx U256) cd s =
    .pure ⟨lastUpdate s m,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩ s := rfl
  have none (x : U256) : (liftM (x - x) : Tx U256) cd s = .pure 0 s := by
    rw [Link.sub_checked, Checked.sub_eq, ite_eq_left (Nat.le_refl _)]
    have : (⟨x.val - x.val,Checked.sub_lt x x⟩ : U256) = 0 := by simp only [Nat.sub_self]; rfl
    rw [this]; rfl
  have next {α β : Type} {x : Tx α} {f : α → Tx β} {v : α} (e : x cd s = .pure v s) : (x >>= f) cd s = f v cd s := by
    rw [Tx.bind_apply, e]; rfl
  unfold accrue
  rw [next t, next g, next (none _), ite_eq_right (fun ne => ne rfl)]
  rfl

/-- Nobody liquidates a healthy account: in a block where interest was
    accrued already, `liquidate` never returns. Interest that is still to be
    added may make the account unhealthy first. -/
theorem Proof.healthy_stays (cd : TxCall) (s : Own) (p : MarketParams) (who : Address) (a n : U256) (d : CallBytes)
    (price : Nat)
    (lt : price < W) (same : Current cd s (marketAt cd (idOf cd p)))
    (ok : Healthy s (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) :
    Run.wp (Quoted p.oracle price) (liquidate p who a n d cd s) (Returned fun _ => False) := by
  unfold liquidate
  refine Ran.wp at_id (Ran.wp at_market (reading fun _ => checking fun _ => checking fun _ =>
      Ran.wp (accrue_none same) ?_))
  refine priced lt (Ran.wp at_position ?_)
  refine Ran.wp (v := ⟨borrowShares s (positionAt cd (idOf cd p) who.val),Nat.lt_of_le_of_lt Nat.and_le_right
      (by decide)⟩) rfl ?_
  refine judged rfl (checking fun no => ?_)
  have no : ¬ debt s (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) ≤
      limit s (positionAt cd (idOf cd p) who.val) price p.lltv.val := fun le => by
    rw [decide_eq_true le] at no; cases no
  rcases ok with none | ok
  · refine absurd ?_ no
    unfold debt
    rw [none, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_le _
  · exact absurd ok no

/-! ### What goes through

A token that does what it is asked: it has code, a call of it answers with the
word 1, and it leaves the storage of Morpho as it is. An oracle that answers
with `price`. -/

/-- There are such answers, so what is proved of them says something. -/
theorem Proof.pays_answers (oracle : Address) (price : Nat) (lt : price < W) (s : Own) :
    (∀ to, ∃ n, Pays oracle price (.codeSize to) s n) ∧
    (∀ to v g i, ∃ r, Pays oracle price (.call to v g i) s r) ∧
    ∀ to g i, ∃ r, Pays oracle price (.static to g i) s r := by
  have word (n : Nat) (h : n < W) : (bytesOf 32 n).length = 32 ∧ replyAt (bytesOf 32 n) 0 = n := by
    have read := wordAt_words [] [n] 0 (by exact Nat.zero_lt_one)
    rw [List.append_nil, wordsBytes, wordsBytes, List.append_nil] at read
    exact ⟨Kernel.bytesOf_length 32 n,read.trans (Nat.mod_eq_of_lt h)⟩
  exact ⟨fun _ => ⟨(1 : Nat),rfl,show 1 % W ≠ 0 by decide⟩,fun _ _ _ _ => ⟨.ok (bytesOf 32 1) s.store [],rfl,
      word 1 (by decide)⟩,
    fun _ _ _ => ⟨(true,bytesOf 32 price),rfl,fun _ => ⟨rfl,word price lt⟩⟩⟩

section
variable {o : Address} {price : Nat} {cd : TxCall} {s : Own} {token to : Address} {a : U256} {post : Resolved → Prop}
  {k : Unit → Tx (List Nat)}

private theorem answered_one {d no : List Nat} (h : d.length = 32 ∧ replyAt d 0 = 1) : answered d no cd
    s = .pure () s := by
  obtain ⟨len,one⟩ := h
  unfold answered
  have size : replySize d cd s = .pure (32 % W) s := by unfold replySize; rw [len]
  have word : replyWord d 0 cd s = .pure 1 s := by
    unfold replyWord
    rw [ite_eq_left (by rw [len]; decide)]
    have : (⟨replyAt d 0,replyAt_lt _ _⟩ : U256) = 1 := by simp only [one]; rfl
    rw [this]
  rw [Tx.bind_apply, size]
  change ((Core.req (decide (32 ≤ 32 % W)) [] >>= fun _ => replyWord d 0 >>= fun w =>
      Core.req (decide (w.val ≤ 1)) [] >>= fun _ =>
    Core.req (decide (w.val = 1)) no) : Tx Unit) cd s = _
  unfold Core.req
  change ((replyWord d 0 >>= fun w => _) : Tx Unit) cd s = _
  rw [Tx.bind_apply, word]
  rfl

/-- A payment goes through. -/
private theorem goes_out (h : ∀ t : Own, t.slot = s.slot → Run.wp (Pays o price) (k () cd t) post) :
    Run.wp (Pays o price) ((safeTransfer token to a >>= k) cd s) post := by
  unfold safeTransfer
  simp only [Tx.bind_assoc]
  intro n ⟨_,code⟩
  refine Run.wp_req.mpr ⟨fun _ => ?_,fun no => absurd (of_decide_eq_false no) (not_not_intro code)⟩
  intro g _
  show Run.wp _ ((call _ _ _ _ >>= _) cd s) _
  refine Run.wp_call.mpr ⟨fun h => absurd h.2 (Nat.lt_irrefl 0),fun _ =>
      ⟨fun d no => no.2.elim,fun d st added ok => ?_⟩⟩
  refine Run.wp_req.mpr ⟨fun _ => ?_,fun no => nomatch no⟩
  exact Ran.wp (answered_one ok.2) (h _ ok.1)
private theorem goes_in (h : ∀ t : Own, t.slot = s.slot → Run.wp (Pays o price) (k () cd t) post) :
    Run.wp (Pays o price) ((safeTransferFrom token to a >>= k) cd s) post := by
  unfold safeTransferFrom
  simp only [Tx.bind_assoc]
  intro n ⟨_,code⟩
  refine Run.wp_req.mpr ⟨fun _ => ?_,fun no => absurd (of_decide_eq_false no) (not_not_intro code)⟩
  refine Run.wp_address.mpr ?_
  intro g _
  show Run.wp _ ((call _ _ _ _ >>= _) cd s) _
  refine Run.wp_call.mpr ⟨fun h => absurd h.2 (Nat.lt_irrefl 0),fun _ =>
      ⟨fun d no => no.2.elim,fun d st added ok => ?_⟩⟩
  refine Run.wp_req.mpr ⟨fun _ => ?_,fun no => nomatch no⟩
  exact Ran.wp (answered_one ok.2) (h _ ok.1)
end

/-! Actions whose outcome is known, one by one. -/
section
variable {cd : TxCall} {s : Own} {a b c : U256} {β : Type} {post : Resolved → Prop} {allowed : Allowed}

theorem top_lt {n : Nat} (h : n ≤ TOP) : n < W := Nat.lt_of_le_of_lt h (by decide)

private theorem ran_add128 (h : a.val + b.val ≤ TOP) : add128 a b cd s = .pure ⟨a.val + b.val,top_lt h⟩ s := by
  unfold add128
  rw [Ran.next (Ran.add (top_lt h))]
  exact Ran.next (Ran.passes (decide_eq_true h))
private theorem ran_toUint128 (h : a.val ≤ TOP) : toUint128 a cd s = .pure a s := by
  unfold toUint128
  exact Ran.next (Ran.passes (decide_eq_true h))
private theorem ran_down (h : a.val * b.val < W) (d : c.val ≠ 0) :
    mulDivDown a b c cd s = .pure ⟨a.val * b.val / c.val,Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩ s :=
  Ran.mulDivDown h d
private theorem ran_up (h : a.val * b.val + (c.val - 1) < W) (d : c.val ≠ 0) :
    mulDivUp a b c cd s = .pure ⟨(a.val * b.val + (c.val - 1)) / c.val,
        Nat.lt_of_le_of_lt (Nat.div_le_self ..) h⟩ s := Ran.mulDivUp h d
private theorem ran_floor : zeroFloorSub a b cd s = .pure ⟨a.val - b.val,Checked.sub_lt a b⟩ s := by
  unfold zeroFloorSub
  split
  · rename_i h; exact Ran.sub (Nat.le_of_lt h)
  · rename_i h
    have e : (⟨a.val - b.val,Checked.sub_lt a b⟩ : U256) = 0 := by
      simp only [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]; rfl
    rw [e]; rfl
end

/-- A field of a market or of a position as a word. -/
private abbrev half (n : Nat) (h : n ≤ TOP) : U256 := ⟨n,top_lt h⟩
theorem supplyAssets_le (s : Own) (m : Nat) : supplyAssets s m ≤ TOP := Nat.and_le_right
theorem supplyTotal_le (s : Own) (m : Nat) : supplyTotal s m ≤ TOP := Nat.and_le_right
theorem borrowAssets_le (s : Own) (m : Nat) : borrowAssets s m ≤ TOP := Nat.and_le_right
theorem borrowTotal_le (s : Own) (m : Nat) : borrowTotal s m ≤ TOP := Nat.and_le_right

private theorem ran_borrowAssets {cd : TxCall} {s : Own}
    {m : Nat} : (liftM (Market.totalBorrowAssets.getAt ⟨m⟩) : Tx U256) cd s =
    .pure (half _ (borrowAssets_le s m)) s := rfl
private theorem ran_supplyAssets {cd : TxCall} {s : Own}
    {m : Nat} : (liftM (Market.totalSupplyAssets.getAt ⟨m⟩) : Tx U256) cd s =
    .pure (half _ (supplyAssets_le s m)) s := rfl
private theorem borrowAssets_kept {s : Own} {m k v : Nat}
    (ne : wadd m 1 ≠ k) : borrowAssets (s.sstore k v) m = borrowAssets s m := by
  unfold borrowAssets
  rw [show (s.sstore k v).slot (Market.totalBorrowAssets m) = _ from ite_eq_right ne]
private theorem supplyAssets_kept {s : Own} {m k v : Nat}
    (ne : m ≠ k) : supplyAssets (s.sstore k v) m = supplyAssets s m := by
  unfold supplyAssets
  rw [show (s.sstore k v).slot (Market.totalSupplyAssets m) = _ from ite_eq_right ne]

/-- A supply goes through once the market exists and the totals have room for
    it. The account gets what the assets buy, and the market gets both. For a
    block where interest was accrued already, and without a callback. -/
theorem Proof.supply_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who : Address) (d : CallBytes)
    (o : Address) (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let minted := sharesFor s m assets.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → who.val ≠ 0 → d.len = 0 →
    assets.val * (supplyTotal s m + 1000000) < W → supplyAssets s m + assets.val ≤ TOP →
        supplyTotal s m + minted ≤ TOP →
    supplyShares s q + minted < W →
    Run.wp (Pays o price) (supply p assets 0 who d cd s) fun r => ∃ t, r = .returns [assets.val,minted] t ∧
      supplyAssets t m = supplyAssets s m + assets.val ∧ supplyTotal t m = supplyTotal s m + minted ∧
      supplyShares t q = supplyShares s q + minted ∧ borrowAssets t m = borrowAssets s m := by
  intro m q minted apart live made same some_ to none fits0 fits1 fits2 fits3
  have t0 := supplyAssets_le s m
  have t1 := supplyTotal_le s m
  have room : TOP + 1000000 < W := by decide
  unfold supply
  refine Ran.wp at_id (Ran.wp at_market ?_)
  refine Ran.wp (v := ⟨lastUpdate s m,top_lt Nat.and_le_right⟩) rfl ?_
  refine Ran.wp (Ran.passes (decide_eq_true fun e => made (congrArg Word256.val e))) ?_
  refine Ran.wp (Ran.passes ?_) (Ran.wp (Ran.passes (decide_eq_true fun e => to (congrArg Address.val e))) ?_)
  · rw [decide_eq_false (fun e => some_ (congrArg Word256.val e))]; decide
  refine Ran.wp (accrue_none same) ?_
  refine Ran.wp (v := half _ t0) rfl (Ran.wp (v := half _ t1) rfl ?_)
  rw [ite_eq_left (fun e => some_ (congrArg Word256.val e))]
  refine Ran.wp (v := ⟨minted,top_lt (by omega)⟩) (t := s) ?_ ?_
  · unfold toSharesDown
    rw [Ran.next (Ran.add (show supplyTotal s m + 1000000 < W by omega)),
        Ran.next (Ran.add (show supplyAssets s m + 1 < W by omega)),
      ran_down fits0 (Nat.succ_ne_zero _)]
    rfl
  rw [Tx.pure_bind]
  unfold supplied
  dsimp only [Market.totalSupplyShares.setAt, Market.totalSupplyAssets.setAt, tx_field]
  refine Ran.wp at_position (Ran.wp (v := ⟨supplyShares s q,Nat.mod_lt _ (by decide)⟩) rfl (Ran.wp (Ran.add fits3)
      (Ran.wp (Ran.store live) ?_)))
  refine Ran.wp (ran_toUint128 (show minted ≤ TOP by omega)) (Ran.wp (ran_add128 fits2)
    (Ran.wp (Ran.pack live fits2) ?_))
  refine Ran.wp (ran_toUint128 (show assets.val ≤ TOP by omega)) (Ran.wp (ran_add128 fits1)
    (Ran.wp (Ran.pack live fits1) ?_))
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (Ran.log live) ?_)
  rw [ite_eq_right (not_not_intro none)]
  refine goes_in fun t e => ⟨t,rfl,?_⟩
  have hm : marketAt cd (idOf cd p) = m := rfl
  have hq : positionAt cd (idOf cd p) who.val = q := rfl
  simp only [hm, hq] at e
  clear_value m q
  simp only [Apart, tx_apart] at apart
  unfold supplyAssets supplyTotal supplyShares borrowAssets
  simp only [e, apart, fits1, fits2, fits3, tx_storage, tx_frame]
  exact ⟨rfl,rfl,rfl⟩

private theorem trusted {cd : TxCall} {s : Own} {who : Address} (ok : Trusted cd s who) :
    senderAuthorized (Address.ofWord cd.sender) who cd s = .pure () s := by
  unfold senderAuthorized
  split
  · exact Ran.next (v := true) rfl |>.trans (Ran.passes rfl)
  · rename_i ne
    refine (Ran.next (v := decide (s.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1))
        rfl).trans ?_
    exact Ran.passes (decide_eq_true (ok.resolve_left ne))

private theorem ran_sharesUp {cd : TxCall} {s : Own} {a ta ts : U256} (h1 : ta.val ≤ TOP) (h2 : ts.val ≤ TOP)
    (h : a.val * (ts.val + 1000000) + ta.val < W) (lt : sharesOf ta.val ts.val a.val < W) :
    toSharesUp a ta ts cd s = .pure ⟨sharesOf ta.val ts.val a.val,lt⟩ s := by
  have room : TOP + 1000000 < W := by decide
  unfold toSharesUp
  rw [Ran.next (Ran.add (show ts.val + 1000000 < W by omega)), Ran.next (Ran.add (show ta.val + 1 < W by omega)),
    ran_up (show a.val * (ts.val + 1000000) + (ta.val + 1 - 1) < W from h) (Nat.succ_ne_zero _)]
  rfl

/-- A withdrawal goes through for who may make it, up to what the account has
    and what nobody has borrowed. -/
theorem Proof.withdraw_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
    (o : Address) (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let burned := sharesOf (supplyAssets s m) (supplyTotal s m) assets.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → to.val ≠ 0 → Trusted cd s who →
    assets.val * (supplyTotal s m + 1000000) + supplyAssets s m < W →
    burned ≤ supplyShares s q → burned ≤ supplyTotal s m → borrowAssets s m + assets.val ≤ supplyAssets s m →
    Run.wp (Pays o price) (withdraw p assets 0 who to cd s) fun r => ∃ t, r = .returns [assets.val,burned] t ∧
      supplyAssets t m = supplyAssets s m - assets.val ∧ supplyTotal t m = supplyTotal s m - burned ∧
      supplyShares t q = supplyShares s q - burned ∧ borrowAssets t m = borrowAssets s m := by
  intro m q burned apart live made same some_ to_ may fits0 has all free
  have t0 := supplyAssets_le s m
  have t1 := supplyTotal_le s m
  have top := top_lt (n := burned) (by omega)
  unfold withdraw
  refine Ran.wp at_id (Ran.wp at_market ?_)
  refine Ran.wp (v := ⟨lastUpdate s m,top_lt Nat.and_le_right⟩) rfl ?_
  refine Ran.wp (Ran.passes (decide_eq_true fun e => made (congrArg Word256.val e))) ?_
  refine Ran.wp (Ran.passes ?_) (Ran.wp (Ran.passes (decide_eq_true fun e => to_ (congrArg Address.val e))) ?_)
  · rw [decide_eq_false (fun e => some_ (congrArg Word256.val e))]; decide
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (trusted may) (Ran.wp (accrue_none same) ?_))
  refine Ran.wp (v := half _ t0) rfl (Ran.wp (v := half _ t1) rfl ?_)
  rw [ite_eq_left (fun e => some_ (congrArg Word256.val e))]
  refine Ran.wp (ran_sharesUp (by exact t0) (by exact t1) (by exact fits0) (by exact top)) ?_
  rw [Tx.pure_bind]
  unfold withdrawn
  dsimp only [Market.totalSupplyShares.setAt, Market.totalSupplyAssets.setAt, tx_field]
  refine Ran.wp at_position (Ran.wp (v := ⟨supplyShares s q,Nat.mod_lt _ (by decide)⟩) rfl
      (Ran.wp (Ran.sub (by exact has)) (Ran.wp (Ran.store live) ?_)))
  refine Ran.wp (ran_toUint128 (show burned ≤ TOP by omega)) (Ran.wp (Ran.sub (by exact all))
      (Ran.wp (Ran.pack live (by show supplyTotal s m - burned ≤ TOP; omega)) ?_))
  refine Ran.wp (ran_toUint128 (show assets.val ≤ TOP by omega))
      (Ran.wp (Ran.sub (show assets.val ≤ supplyAssets s m by omega))
    (Ran.wp (Ran.pack live (by show supplyAssets s m - assets.val ≤ TOP; omega)) ?_))
  have hm : marketAt cd (idOf cd p) = m := rfl
  have hq : positionAt cd (idOf cd p) who.val = q := rfl
  have apart' := apart
  simp only [Apart, tx_apart] at apart'
  refine Ran.wp ran_borrowAssets (Ran.wp (Ran.passes (decide_eq_true ?_)) ?_)
  · show borrowAssets (((s.sstore q _).sstore m _).sstore m _) m ≤ supplyAssets s m - assets.val
    rw [borrowAssets_kept apart'.1.1.2, borrowAssets_kept apart'.1.1.2, borrowAssets_kept apart'.2.1.2.1.1]
    omega
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (Ran.log live) (goes_out fun t e => ⟨t,rfl,?_⟩))
  have l1 : supplyAssets s m - assets.val ≤ TOP := by omega
  have l2 : supplyTotal s m - sharesOf (supplyAssets s m) (supplyTotal s m) assets.val ≤ TOP := Nat.le_trans
      (Nat.sub_le ..) t1
  have l3 : supplyShares s q - burned < W := Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ (by decide))
  clear apart'
  simp only [hm, hq] at e
  clear_value m q
  simp only [Apart, tx_apart] at apart
  unfold supplyAssets supplyTotal supplyShares borrowAssets
  simp only [e, apart, l1, l2, tx_storage, tx_frame]
  exact ⟨rfl,rfl,Nat.mod_eq_of_lt l3⟩

/-- A repayment goes through for anybody, up to what the account owes. -/
theorem Proof.repay_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who : Address) (d : CallBytes)
    (o : Address) (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let cleared := assets.val * (borrowTotal s m + 1000000) / (borrowAssets s m + 1)
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → who.val ≠ 0 → d.len = 0 →
    assets.val * (borrowTotal s m + 1000000) < W → cleared ≤ borrowShares s q → cleared ≤ borrowTotal s m →
    Run.wp (Pays o price) (repay p assets 0 who d cd s) fun r => ∃ t, r = .returns [assets.val,cleared] t ∧
      borrowAssets t m = borrowAssets s m - assets.val ∧ borrowTotal t m = borrowTotal s m - cleared ∧
      borrowShares t q = borrowShares s q - cleared ∧ supplyAssets t m = supplyAssets s m := by
  intro m q cleared apart live made same some_ to none fits0 has all
  have t0 := borrowAssets_le s m
  have t1 := borrowTotal_le s m
  have t2 : borrowShares s q ≤ TOP := Nat.and_le_right
  have room : TOP + 1000000 < W := by decide
  have l0 : cleared ≤ TOP := Nat.le_trans all t1
  have l1 : borrowAssets s m - assets.val ≤ TOP := Nat.le_trans (Nat.sub_le ..) t0
  have l2 : borrowTotal s m - cleared ≤ TOP := Nat.le_trans (Nat.sub_le ..) t1
  have l3 : borrowShares s q - cleared ≤ TOP := Nat.le_trans (Nat.sub_le ..) t2
  have hm : marketAt cd (idOf cd p) = m := rfl
  have hq : positionAt cd (idOf cd p) who.val = q := rfl
  unfold repay
  refine Ran.wp at_id (Ran.wp at_market ?_)
  refine Ran.wp (v := ⟨lastUpdate s m,top_lt Nat.and_le_right⟩) rfl ?_
  refine Ran.wp (Ran.passes (decide_eq_true fun e => made (congrArg Word256.val e))) ?_
  refine Ran.wp (Ran.passes ?_) (Ran.wp (Ran.passes (decide_eq_true fun e => to (congrArg Address.val e))) ?_)
  · rw [decide_eq_false (fun e => some_ (congrArg Word256.val e))]; decide
  refine Ran.wp (accrue_none same) ?_
  refine Ran.wp ran_borrowAssets (Ran.wp (v := half _ t1) rfl ?_)
  rw [ite_eq_left (fun e => some_ (congrArg Word256.val e))]
  refine Ran.wp (v := ⟨cleared,top_lt l0⟩) (t := s) ?_ ?_
  · unfold toSharesDown
    rw [Ran.next (Ran.add (show borrowTotal s m + 1000000 < W by omega)),
        Ran.next (Ran.add (show borrowAssets s m + 1 < W by omega)),
      ran_down fits0 (Nat.succ_ne_zero _)]
    rfl
  rw [Tx.pure_bind]
  unfold repaid
  dsimp only [Position.borrowShares.setAt, Market.totalBorrowShares.setAt, Market.totalBorrowAssets.setAt, tx_field]
  refine Ran.wp at_position (Ran.wp (ran_toUint128 (by exact l0)) (Ran.wp (v := half _ t2) rfl
      (Ran.wp (Ran.sub (by exact has)) ?_)))
  refine Ran.wp (Ran.pack live (by exact l3)) (Ran.wp (Ran.sub (by exact all)) ?_)
  refine Ran.wp (Ran.pack live (by exact l2)) ?_
  refine Ran.wp (v := ⟨borrowAssets s m - assets.val,top_lt l1⟩) (t := _) (by exact ran_floor) ?_
  refine Ran.wp (Ran.pack live (by exact l1)) ?_
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (Ran.log live) ?_)
  rw [ite_eq_right (not_not_intro none)]
  refine goes_in fun t e => ⟨t,rfl,?_⟩
  simp only [hm, hq] at e
  clear_value m q
  simp only [Apart, tx_apart] at apart
  unfold supplyAssets borrowTotal borrowShares borrowAssets
  simp only [e, apart, l1, l2, l3, tx_storage, tx_frame]
  exact ⟨rfl,rfl,rfl⟩

/-- The owner hands Morpho to somebody else. This asks no contract anything, so
    the run itself is known. -/
theorem Proof.setOwner_returns (cd : TxCall) (s : Own) (new : Address) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : new ≠ ownerOf s) :
    ∃ t, setOwner new cd s = .pure () t ∧ ownerOf t = new := by
  unfold setOwner onlyOwner
  simp only [Tx.bind_assoc]
  rw [Ran.next (v := cd.sender) (t := s) rfl, Ran.next (v := ownerOf s) (t := s) rfl,
    Ran.next (Ran.passes (decide_eq_true by_)), Ran.next (v := ownerOf s) (t := s) rfl,
    Ran.next (Ran.passes (decide_eq_true other))]
  refine ⟨_,(Ran.next (Ran.store live)).trans (Ran.log live),?_⟩
  simp only [ownerOf, tx_frame]

theorem Proof.setOwner_goes (allowed : Allowed) (cd : TxCall) (s : Own) (new : Address) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : new ≠ ownerOf s) :
    Run.wp allowed ((setOwner new >>= fun _ => pure []) cd s) fun r =>
      ∃ t, r = .returns [] t ∧ ownerOf t = new := by
  obtain ⟨t,e,is⟩ := setOwner_returns cd s new live by_ other
  exact Ran.wp e ⟨t,rfl,is⟩

private theorem at_params {cd : TxCall} {s : Own} {p : MarketParams} :
    (liftM (Morpho.idToMarketParams.at (Word256.ofNat (idOf cd p))) : Tx _) cd s = .pure
        ⟨hashPair cd (idOf cd p) 8⟩ s := by
  change RunWith.pure (⟨hashPair cd (Word256.ofNat (idOf cd p) : Bytes32).val 8⟩ : At Params) s = _
  rw [word]
private theorem of_small {n : Nat} (h : n < W) : (Word256.ofNat n : U256) = ⟨n,h⟩ := by
  have e : n % 2^256 = n := Nat.mod_eq_of_lt h
  unfold Word256.ofNat
  congr
theorem irm_zero {a : Address} (h : a.val = 0) : a = 0 := by
  cases a; cases h; rfl

/-- Anybody can make a market without a rate model that the owner has allowed.
    It starts empty, as `fresh` says. -/
theorem Proof.createMarket_goes (allowed : Allowed) (cd : TxCall) (s : Own) (p : MarketParams) :
    let m := marketAt cd (idOf cd p)
    let q := hashPair cd (idOf cd p) 8
    [m, wadd m 1, wadd m 2, q, wadd q 1, wadd q 2, wadd q 3, wadd q 4].Pairwise (· ≠ ·) → cd.static = false →
    p.irm.val = 0 → s.slot (hashPair cd p.irm.val 4) % W = 1 → s.slot (hashPair cd p.lltv.val 5) % W = 1 →
    lastUpdate s m = 0 →
    Run.wp allowed ((createMarket p >>= fun _ => pure []) cd s) fun r => ∃ t, r = .returns [] t ∧
      lastUpdate t m = cd.blockCtx.timestamp % W % 2^128 ∧ s.slot m = t.slot m ∧
          s.slot (wadd m 1) = t.slot (wadd m 1) ∧
      (Address.ofWord (t.slot q % W)) = p.loanToken := by
  intro m q apart live irm on1 on2 new
  have hm : marketAt cd (idOf cd p) = m := rfl
  have hq : hashPair cd (idOf cd p) 8 = q := rfl
  unfold createMarket
  simp only [Tx.bind_assoc]
  dsimp only [Params.loanToken.setAt, Params.collateralToken.setAt, Params.oracle.setAt, Params.irm.setAt,
    Params.lltv.setAt, Market.lastUpdate.setAt, tx_field]
  refine Ran.wp at_id (Ran.wp (v := decide (s.slot (hashPair cd p.irm.val 4) % W = 1)) rfl
      (Ran.wp (Ran.passes (decide_eq_true on1)) ?_))
  refine Ran.wp (v := decide (s.slot (hashPair cd p.lltv.val 5) % W = 1)) rfl
    (Ran.wp (Ran.passes (decide_eq_true on2)) ?_)
  refine Ran.wp at_market (Ran.wp (v := ⟨lastUpdate s m,top_lt Nat.and_le_right⟩) rfl ?_)
  refine Ran.wp (Ran.passes (decide_eq_true ?_)) ?_
  · show (⟨lastUpdate s m,_⟩ : U256) = 0
    simp only [new]; rfl
  have low : wand (cd.blockCtx.timestamp % W) (2^128-1) = cd.blockCtx.timestamp % W % 2^128 := and_low 128 _
  have small : cd.blockCtx.timestamp % W % 2^128 ≤ TOP := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  refine Ran.wp (v := ⟨cd.blockCtx.timestamp % W % 2^128,top_lt small⟩) (t := s) ?_
      (Ran.wp (Ran.pack live (by exact small)) (Ran.wp at_params ?_))
  · change RunWith.pure (Word256.ofNat (wand (cd.blockCtx.timestamp % W) (2^128-1)) : U256) s = _
    rw [low]
    have : (Word256.ofNat (cd.blockCtx.timestamp % W % 2^128) : U256) = ⟨cd.blockCtx.timestamp % W % 2^128,
        top_lt small⟩ := by
      exact of_small _
    rw [this]
  refine Ran.wp (Ran.store live) (Ran.wp (Ran.store live) (Ran.wp (Ran.store live) (Ran.wp (Ran.store live)
    (Ran.wp (Ran.store live)
    (Ran.wp (Ran.log live) ?_)))))
  rw [ite_eq_right (not_not_intro (irm_zero irm))]
  refine ⟨_,rfl,?_⟩
  simp only [hm, hq]
  clear_value m q
  simp only [tx_apart] at apart
  unfold lastUpdate
  simp only [apart, small, tx_storage, tx_frame]

/-- The oracle answers. -/
private theorem priced' {cd : TxCall} {s : Own} {o : Address} {price : Nat} {k : U256 → Tx (List Nat)}
    {post : Resolved → Prop}
    (lt : price < W) (h : Run.wp (Pays o price) (k ⟨price,lt⟩ cd s) post) :
    Run.wp (Pays o price) ((liftM (IOracle.price o) >>= k) cd s) post := by
  intro ⟨ok,d⟩ ⟨_,given⟩
  obtain ⟨yes,len,is⟩ : ok = true ∧ d.length = 32 ∧ replyAt d 0 = price := given (Nat.mod_eq_of_lt o.bound)
  clear given
  subst yes
  change Run.wp _ (Run.bind (Asking.run s ((Core.req (decide (32 ≤ d.length % W)) [] >>= fun _ =>
    Query.replyWord d 0 >>= fun w => (pure w : Query U256)) cd s)) _) _
  unfold Core.req
  rw [len]
  change Run.wp _ (Run.bind (Asking.run s (Asking.bind (if 0 + 32 ≤ d.length then .ok (⟨replyAt d 0,
      replyAt_lt _ _⟩ : U256) else .halts)
    fun w => .ok w)) _) _
  rw [ite_eq_left (by rw [len]; decide)]
  change Run.wp _ (k (⟨replyAt d 0,replyAt_lt _ _⟩ : U256) cd s) _
  subst is
  exact h

private theorem ran_healthy {cd : TxCall} {s : Own} {p : MarketParams} {m q price : Nat} (lt : price < W)
    (bs : borrowShares s q ≤ TOP)
    (f1 : borrowShares s q * (borrowAssets s m + 1) + (borrowTotal s m + 1000000 - 1) < W)
    (f2 : collateral s q * price < W) (f3 : collateral s q * price / 1000000000000000000000000000000000000 *
        p.lltv.val < W)
    (ok : debt s m q ≤ limit s q price p.lltv.val) :
    healthyAt p ⟨m⟩ ⟨q⟩ (half _ bs) ⟨price,lt⟩ cd s = .pure true s := by
  have t0 := borrowAssets_le s m
  have t1 := borrowTotal_le s m
  have room : TOP + 1000000 < W := by decide
  have owed : toAssetsUp (half _ bs) (half _ t0) (half _ t1) cd s = .pure ⟨debt s m q,
      Nat.lt_of_le_of_lt (Nat.div_le_self ..) f1⟩ s := by
    unfold toAssetsUp
    rw [Ran.next (Ran.add (show borrowAssets s m + 1 < W by omega)),
        Ran.next (Ran.add (show borrowTotal s m + 1000000 < W by omega)),
      ran_up f1 (by show borrowTotal s m + 1000000 ≠ 0; omega)]
    rfl
  unfold healthyAt
  rw [Ran.next ran_borrowAssets, Ran.next (v := half _ t1) rfl, Ran.next owed,
    Ran.next (v := half (collateral s q) Nat.and_le_right) rfl, Ran.next (ran_down f2 (by decide))]
  refine (Ran.next (ran_down f3 (by decide))).trans ?_
  exact congrArg (RunWith.pure · s) (decide_eq_true ok)

/-- The storage after a loan is written down. -/
private def loan (s : Own) (m q a n : Nat) : Own :=
  let u := s.sstore (wadd q 1)
    (withField 0 115792089237316195423570985008687907852929702298719625575994209400481361428480 (s.slot (wadd q 1) % W)
      (borrowShares s q + n))
  let u := u.sstore (wadd m 1) (withField 128 340282366920938463463374607431768211455 (u.slot (wadd m 1) % W)
      (borrowTotal s m + n))
  u.sstore (wadd m 1)
    (withField 0 115792089237316195423570985008687907852929702298719625575994209400481361428480 (u.slot (wadd m 1) % W)
      (borrowAssets s m + a))

private theorem loan_reads {s : Own} {m q a n : Nat} (apart : Apart m q) (fits1 : borrowShares s q + n ≤ TOP)
    (fits2 : borrowTotal s m + n ≤ TOP) (fits3 : borrowAssets s m + a ≤ TOP) :
    borrowAssets (loan s m q a n) m = borrowAssets s m + a ∧ borrowTotal (loan s m q a n) m = borrowTotal s m + n ∧
    borrowShares (loan s m q a n) q = borrowShares s q + n ∧ supplyAssets (loan s m q a n) m = supplyAssets s m ∧
    collateral (loan s m q a n) q = collateral s q := by
  simp only [Apart, tx_apart] at apart
  unfold loan borrowAssets borrowTotal borrowShares supplyAssets collateral at *
  simp only [apart, fits1, fits2, fits3, tx_storage, tx_frame]

/-- A loan goes through for who may take it, up to what nobody has borrowed
    and what the collateral allows at the oracle's price. -/
theorem Proof.borrow_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
    (price : Nat) (lt : price < W) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let owed := sharesOf (borrowAssets s m) (borrowTotal s m) assets.val
    let up := (borrowShares s q + owed) * (borrowAssets s m + assets.val + 1) + (borrowTotal s m + owed + 1000000 - 1)
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → to.val ≠ 0 → Trusted cd s who →
    assets.val * (borrowTotal s m + 1000000) + borrowAssets s m < W →
    borrowShares s q + owed ≤ TOP → borrowTotal s m + owed ≤ TOP → borrowAssets s m + assets.val ≤ supplyAssets s m →
    up < W → collateral s q * price < W → collateral s q * price / 1000000000000000000000000000000000000 *
        p.lltv.val < W →
    up / (borrowTotal s m + owed + 1000000) ≤ limit s q price p.lltv.val →
    Run.wp (Pays p.oracle price) (borrow p assets 0 who to cd s) fun r => ∃ t, r = .returns [assets.val,owed] t ∧
      borrowAssets t m = borrowAssets s m + assets.val ∧ borrowTotal t m = borrowTotal s m + owed ∧
      borrowShares t q = borrowShares s q + owed ∧ supplyAssets t m = supplyAssets s m := by
  intro m q owed up apart live made same some_ to_ may fits0 fits1 fits2 free f1 f2 f3 ok
  have t0 := borrowAssets_le s m
  have t1 := borrowTotal_le s m
  have t2 : borrowShares s q ≤ TOP := Nat.and_le_right
  have t3 := supplyAssets_le s m
  have fits3 : borrowAssets s m + assets.val ≤ TOP := Nat.le_trans free t3
  have l0 : owed ≤ TOP := Nat.le_trans (Nat.le_add_left ..) fits2
  have hm : marketAt cd (idOf cd p) = m := rfl
  have hq : positionAt cd (idOf cd p) who.val = q := rfl
  unfold borrow
  refine Ran.wp at_id (Ran.wp at_market ?_)
  refine Ran.wp (v := ⟨lastUpdate s m,top_lt Nat.and_le_right⟩) rfl ?_
  refine Ran.wp (Ran.passes (decide_eq_true fun e => made (congrArg Word256.val e))) ?_
  refine Ran.wp (Ran.passes ?_) (Ran.wp (Ran.passes (decide_eq_true fun e => to_ (congrArg Address.val e))) ?_)
  · rw [decide_eq_false (fun e => some_ (congrArg Word256.val e))]; decide
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (trusted may) (Ran.wp (accrue_none same) ?_))
  refine Ran.wp ran_borrowAssets (Ran.wp (v := half _ t1) rfl ?_)
  rw [ite_eq_left (fun e => some_ (congrArg Word256.val e))]
  refine Ran.wp (ran_sharesUp (by exact t0) (by exact t1) (by exact fits0) (by exact top_lt l0)) ?_
  rw [Tx.pure_bind]
  unfold borrowed
  dsimp only [Position.borrowShares.setAt, Market.totalBorrowShares.setAt, Market.totalBorrowAssets.setAt, tx_field]
  refine Ran.wp at_position (Ran.wp (ran_toUint128 (by exact l0)) (Ran.wp (v := half _ t2) rfl
      (Ran.wp (ran_add128 (by exact fits1)) ?_)))
  refine Ran.wp (Ran.pack live (by exact fits1)) (Ran.wp (ran_add128 (by exact fits2))
      (Ran.wp (Ran.pack live (by exact fits2)) ?_))
  refine Ran.wp (ran_toUint128 (show assets.val ≤ TOP by omega)) (Ran.wp (ran_add128 (by exact fits3))
      (Ran.wp (Ran.pack live (by exact fits3)) ?_))
  suffices goes : ∀ u, borrowAssets u m = borrowAssets s m + assets.val ∧ borrowTotal u m = borrowTotal s m + owed ∧
      borrowShares u q = borrowShares s q + owed ∧ supplyAssets u m = supplyAssets s m ∧
          collateral u q = collateral s q →
      Run.wp (Pays p.oracle price) ((requireHealthy p ⟨m⟩ ⟨q⟩ >>= fun _ => _) cd u) _ from
    goes _ (loan_reads apart fits1 fits2 fits3)
  intro u ⟨r1,r2,r3,r4,r5⟩
  have e1 : debt u m q = up / (borrowTotal s m + owed + 1000000) := by unfold debt; rw [r1, r2, r3]
  have after : Run.wp (Pays p.oracle price) ((liftM (Market.totalBorrowAssets.getAt ⟨m⟩) >>= fun a =>
      liftM (Market.totalSupplyAssets.getAt ⟨m⟩) >>= fun b =>
          Core.req (decide (a ≤ b)) (stringPayload "insufficient liquidity") >>= fun _ =>
      Borrow.emit (Word256.ofNat (idOf cd p)) (Address.ofWord cd.sender) who to assets ⟨owed,top_lt l0⟩ >>= fun _ =>
      safeTransfer p.loanToken to assets >>= fun _ => pure [assets.val,owed]) cd u) fun r => ∃ t,
          r = .returns [assets.val,owed] t ∧
      borrowAssets t m = borrowAssets s m + assets.val ∧ borrowTotal t m = borrowTotal s m + owed ∧
      borrowShares t q = borrowShares s q + owed ∧ supplyAssets t m = supplyAssets s m := by
    refine Ran.wp ran_borrowAssets (Ran.wp (v := half _ (supplyAssets_le u m)) rfl
      (Ran.wp (Ran.passes (decide_eq_true ?_)) ?_))
    · show borrowAssets u m ≤ supplyAssets u m
      rw [r1, r4]; exact free
    refine Ran.wp (Ran.log live) (goes_out fun t e => ⟨t,rfl,?_⟩)
    rw [← r1, ← r2, ← r3, ← r4]
    unfold borrowAssets borrowTotal borrowShares supplyAssets
    rw [e]
    exact ⟨rfl,rfl,rfl,rfl⟩
  unfold requireHealthy
  simp only [Tx.bind_assoc]
  refine Ran.wp (v := half _ (Nat.and_le_right : borrowShares u q ≤ TOP)) rfl ?_
  split
  · simp only [Tx.bind_assoc]
    refine priced' lt (Ran.wp (ran_healthy lt _ ?_ ?_ ?_ ?_) (Ran.wp (Ran.passes rfl) after))
    · rw [r1, r2, r3]; exact f1
    · rw [r5]; exact f2
    · rw [r5]; exact f3
    · rw [e1]; unfold limit; rw [r5]; exact ok
  · exact after

/-- Who owes nothing takes its collateral back, up to all of it, and the
    oracle is not asked. -/
theorem Proof.withdrawCollateral_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
    (o : Address) (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → to.val ≠ 0 → Trusted cd s who →
    borrowShares s q = 0 → assets.val ≤ collateral s q →
    Run.wp (Pays o price) ((withdrawCollateral p assets who to >>= fun _ => pure []) cd s) fun r =>
      ∃ t, r = .returns [] t ∧ collateral t q = collateral s q - assets.val ∧ borrowShares t q = 0 ∧
        supplyShares t q = supplyShares s q ∧ t.slot m = s.slot m ∧ t.slot (wadd m 1) = s.slot (wadd m 1) := by
  intro m q apart live made same some_ to_ may none has
  have c0 : collateral s q ≤ TOP := Nat.and_le_right
  have l0 : collateral s q - assets.val ≤ TOP := Nat.le_trans (Nat.sub_le ..) c0
  have hq : positionAt cd (idOf cd p) who.val = q := rfl
  have owed (t : Own) (h : borrowShares t (positionAt cd (idOf cd p) who.val) = 0) :
      (liftM (Position.borrowShares.getAt ⟨positionAt cd (idOf cd p) who.val⟩) : Tx U256) cd t = .pure 0 t := by
    refine Eq.trans (show _ = RunWith.pure (half (borrowShares t _) Nat.and_le_right) t from rfl) ?_
    simp only [half, h]
    rfl
  unfold withdrawCollateral requireHealthy
  simp only [Tx.bind_assoc]
  refine Ran.wp at_id (Ran.wp at_market ?_)
  refine Ran.wp (v := ⟨lastUpdate s m,top_lt Nat.and_le_right⟩) rfl ?_
  refine Ran.wp (Ran.passes (decide_eq_true fun e => made (congrArg Word256.val e))) ?_
  refine Ran.wp (Ran.passes (decide_eq_true fun e => some_ (congrArg Word256.val e)))
    (Ran.wp (Ran.passes (decide_eq_true fun e => to_ (congrArg Address.val e))) ?_)
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (trusted may) (Ran.wp (accrue_none same) (Ran.wp at_position ?_)))
  dsimp only [Position.collateral.setAt, tx_field]
  refine Ran.wp (ran_toUint128 (Nat.le_trans has c0)) (Ran.wp (v := half _ c0) rfl (Ran.wp (Ran.sub
      (by exact has)) ?_))
  refine Ran.wp (Ran.pack live (by exact l0)) ?_
  refine Ran.wp (owed _ ?_) ?_
  · rw [← show borrowShares s (positionAt cd (idOf cd p) who.val) = 0 from none]
    unfold borrowShares
    simp only [l0, tx_storage, tx_frame]
  rw [ite_eq_right (not_not_intro rfl), Tx.pure_bind]
  refine Ran.wp (v := cd.sender) rfl (Ran.wp (Ran.log live) (goes_out fun t e => ⟨t,rfl,?_⟩))
  simp only [hq] at e
  clear_value m q
  simp only [Apart, tx_apart] at apart
  rw [← none]
  unfold supplyShares borrowShares collateral
  simp only [e, apart, l0, tx_storage, tx_frame]
  rfl

/-- An account that owes nothing can take all of its collateral. -/
theorem Proof.canWithdrawCollateralAll (cd : TxCall) (s : Own) (p : MarketParams) (who to : Address) (o : Address)
    (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → to.val ≠ 0 → Trusted cd s who →
    borrowShares s q = 0 → collateral s q ≠ 0 →
    Run.wp (Pays o price) ((withdrawCollateral p ⟨collateral s q,top_lt Nat.and_le_right⟩ who to >>= fun _ => pure
        []) cd s)
      fun r => ∃ t, r = .returns [] t ∧ collateral t q = 0 := by
  intro m q apart live made same to_ may none some_
  refine Run.wp_mono (fun _ _ _ h => h) (fun r h => ?_)
    (withdrawCollateral_goes cd s p _ who to o price apart live made same some_ to_ may none (Nat.le_refl _))
  obtain ⟨t,e,is,_⟩ := h
  exact ⟨t,e,is.trans (Nat.sub_self _)⟩

/-! ### Signatures -/

/-- An authorization by signature that goes through came in time, with the
    nonce of the account and a signature from which ecrecover takes the
    account. The nonce is one higher afterwards and the flag is as signed, so
    the same signature does not go through again. -/
theorem Proof.signature_result (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator)
    (a : Authorization) (g : Signature)
    (apart : allowedAt cd a.authorizer.val a.authorized.val ≠ nonceAt cd a.authorizer.val) :
    Run.wp allowed ((setAuthorizationWithSig a g >>= fun _ => pure []) cd s) (Returned fun t =>
      cd.blockCtx.timestamp % W ≤ a.deadline.val ∧ a.nonce.val = s.slot (nonceAt cd a.authorizer.val) % W ∧
      a.authorizer.val ≠ 0 ∧
      precompileWord cd.toCall .ecRecover ([signedAs cd separator a,g.v.val,g.r.val,g.s.val].flatMap wordBytes) =
        some a.authorizer.val ∧
      t.slot (nonceAt cd a.authorizer.val) = a.nonce.val + 1 ∧
      t.slot (allowedAt cd a.authorizer.val a.authorized.val) = boolWord a.isAuthorized) := by
  unfold nonceAt allowedAt at *
  simp +contextual only [now, setAuthorizationWithSig, Morpho.nonce.get, Morpho.nonce.set, Morpho.isAuthorized.set,
    IncrementNonce.emit, SetAuthorization.emit, Config.DOMAIN_SEPARATOR, Run.wp_immutable own, signedAs,
    Tx.bind_assoc, tx_wp, tx_frame]
  refine ⟨fun due => ⟨fun _ => ⟨fun n => ⟨fun _ => trivial,fun _ => ⟨fun w _ => ⟨fun ok => ?_,fun _ => trivial⟩,
      fun _ => trivial⟩⟩,
    fun _ => trivial⟩,fun _ => trivial⟩,fun _ => trivial⟩
  obtain ⟨_,same⟩ := ok
  subst same
  have due : wadd (cd.blockCtx.timestamp % W) 0 ≤ a.deadline.val := due
  rw [show wadd (cd.blockCtx.timestamp % W) 0 = _ from Nat.mod_mod _ _] at due
  refine ⟨due,?_,?_⟩ <;> simp only [apart, apart.symm, tx_frame]

end MorphoSpec
