-- SPDX-License-Identifier: GPL-2.0-or-later
import Spec.Invariants

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

namespace Proof
end Proof
open MorphoSpec.Proof

/-! ### What is refused, and with which message

The checks of each method in their order: each assumes that those before it
pass. They hold in any state and whatever the other arguments are. The checks
of the owner are in `owner_only` and that of a healthy account in
`healthy_stays`. -/

section
variable {cd : TxCall} {s : Own} {α β : Type} {x : Tx α} {f : α → Tx β}

private theorem onto {v : α} {t : Own} {r : RunWith β} (e : x cd s = .pure v t) (h : f v cd t = r) :
    (x >>= f) cd s = r := (Ran.next e).trans h
private theorem refuse {b : Bool} {g : Unit → Tx β} {message : String} (h : b = false) :
    Refuses cd s (Core.req b (stringPayload message) >>= g) message := Ran.stopped (Ran.refuses h)
private theorem pass {b : Bool} {e : List Nat} {g : Unit → Tx β} {r : RunWith β} (h : b = true) (k : g () cd s = r) :
    (Core.req b e >>= g) cd s = r := onto (Ran.passes h) k

private theorem word_zero {a : U256} : a = 0 ↔ a.val = 0 :=
  ⟨fun e => congrArg Word256.val e,fun e => by obtain ⟨n,h⟩ := a; cases (show n = 0 from e); rfl⟩
private theorem address_zero {a : Address} : a = 0 ↔ a.val = 0 := ⟨fun e => congrArg Address.val e,irm_zero⟩
private theorem same_word {a b : U256} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl
private theorem not_made {m : Nat} (no : ¬ Exists s m) : lastUpdate s m = 0 := Decidable.not_not.mp no
private theorem one_of {a n : U256} : decide (boolWord (a = 0) ≠ boolWord (n = 0)) = decide (¬
    (a.val = 0 ↔ n.val = 0)) := by
  by_cases h : a.val = 0 <;> by_cases k : n.val = 0 <;>
    simp only [word_zero, h, k, decide_true, decide_false, iff_true, iff_false, not_true_eq_false,
        not_false_eq_true] <;> decide

variable {p : MarketParams}
/-- What the methods on a market start with. -/
private theorem no_market {g : Bytes32 → At Market → Unit → Tx α} (no : ¬ Exists s (marketAt cd (idOf cd p))) :
    Refuses cd s (p.id >>= fun id => liftM (Morpho.market.at id) >>= fun m => liftM
        (Market.lastUpdate.getAt m) >>= fun u =>
      Core.req (decide (u ≠ 0)) (stringPayload "market not created") >>= g id m) "market not created" :=
  onto at_id (onto at_market (onto (v := ⟨lastUpdate s (marketAt cd (idOf cd p)),top_lt Nat.and_le_right⟩) rfl
    (refuse (decide_eq_false (not_not_intro (word_zero.mpr (not_made no)))))))
private theorem in_market {g : Bytes32 → At Market → Unit → Tx α} {r : RunWith α} (made : Exists s (marketAt cd
    (idOf cd p)))
    (h : g (Word256.ofNat (idOf cd p)) ⟨marketAt cd (idOf cd p)⟩ () cd s = r) :
    (p.id >>= fun id => liftM (Morpho.market.at id) >>= fun m => liftM (Market.lastUpdate.getAt m) >>= fun u =>
      Core.req (decide (u ≠ 0)) (stringPayload "market not created") >>= g id m) cd s = r :=
  onto at_id (onto at_market (onto (v := ⟨lastUpdate s (marketAt cd (idOf cd p)),top_lt Nat.and_le_right⟩) rfl
    (pass (decide_eq_true fun e => made (word_zero.mp e)) h)))
private theorem untrusted {who : Address} (no : ¬ Trusted cd s who) :
    Refuses cd s (senderAuthorized (Address.ofWord cd.sender) who) "unauthorized" := by
  unfold senderAuthorized
  rw [ite_eq_right fun e => no (.inl e)]
  exact onto (v := decide (s.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1)) rfl
    (Ran.refuses (decide_eq_false fun e => no (.inr e)))
end

section
variable (cd : TxCall) (s : Own) (p : MarketParams)

theorem Proof.supply_refuses (assets shares : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (supply p assets shares who d) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (supply p assets shares who d) "inconsistent input") ∧
    (made → OneOf assets shares → who.val = 0 → Refuses cd s (supply p assets shares who d) "zero address") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no))),fun made one zero =>
    in_market made (pass (one_of.trans (decide_eq_true one)) (refuse (decide_eq_false (not_not_intro
        (address_zero.mpr zero)))))⟩

theorem Proof.repay_refuses (assets shares : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (repay p assets shares who d) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (repay p assets shares who d) "inconsistent input") ∧
    (made → OneOf assets shares → who.val = 0 → Refuses cd s (repay p assets shares who d) "zero address") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no))),fun made one zero =>
    in_market made (pass (one_of.trans (decide_eq_true one)) (refuse (decide_eq_false (not_not_intro
        (address_zero.mpr zero)))))⟩

theorem Proof.withdraw_refuses (assets shares : U256) (who to : Address) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (withdraw p assets shares who to) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (withdraw p assets shares who to) "inconsistent input") ∧
    (made → OneOf assets shares → to.val = 0 → Refuses cd s (withdraw p assets shares who to) "zero address") ∧
    (made → OneOf assets shares → to.val ≠ 0 → ¬ Trusted cd s who →
      Refuses cd s (withdraw p assets shares who to) "unauthorized") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no))),fun made one zero =>
    in_market made (pass (one_of.trans (decide_eq_true one)) (refuse (decide_eq_false (not_not_intro
        (address_zero.mpr zero))))),
    fun made one to_ no => in_market made (pass (one_of.trans (decide_eq_true one))
      (pass (decide_eq_true fun e => to_ (address_zero.mp e)) (onto (v := cd.sender) rfl (Ran.stopped
          (untrusted no)))))⟩

theorem Proof.borrow_refuses (assets shares : U256) (who to : Address) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (borrow p assets shares who to) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (borrow p assets shares who to) "inconsistent input") ∧
    (made → OneOf assets shares → to.val = 0 → Refuses cd s (borrow p assets shares who to) "zero address") ∧
    (made → OneOf assets shares → to.val ≠ 0 → ¬ Trusted cd s who →
      Refuses cd s (borrow p assets shares who to) "unauthorized") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no))),fun made one zero =>
    in_market made (pass (one_of.trans (decide_eq_true one)) (refuse (decide_eq_false (not_not_intro
        (address_zero.mpr zero))))),
    fun made one to_ no => in_market made (pass (one_of.trans (decide_eq_true one))
      (pass (decide_eq_true fun e => to_ (address_zero.mp e)) (onto (v := cd.sender) rfl (Ran.stopped
          (untrusted no)))))⟩

theorem Proof.supplyCollateral_refuses (assets : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (supplyCollateral p assets who d) "market not created") ∧
    (made → assets.val = 0 → Refuses cd s (supplyCollateral p assets who d) "zero assets") ∧
    (made → assets.val ≠ 0 → who.val = 0 → Refuses cd s (supplyCollateral p assets who d) "zero address") := by
  have get : (liftM (Morpho.market.lastUpdate.get (Word256.ofNat (idOf cd p))) : Tx U256) cd s =
      .pure ⟨lastUpdate s (marketAt cd (idOf cd p)),top_lt Nat.and_le_right⟩ s := by
    have := word cd p
    refine Eq.trans (show _ = RunWith.pure (⟨lastUpdate s (marketAt cd (Word256.ofNat
        (idOf cd p) : Bytes32).val),_⟩ : U256) s
      from rfl) ?_
    simp only [this]
  have made_ {g : Unit → Tx Unit} {r : RunWith Unit} (made : Exists s (marketAt cd (idOf cd p))) (h : g () cd s = r) :
      (p.id >>= fun id => liftM (Morpho.market.lastUpdate.get id) >>= fun u =>
        Core.req (decide (u ≠ 0)) (stringPayload "market not created") >>= g) cd s = r :=
    onto at_id (onto get (pass (decide_eq_true fun e => made (word_zero.mp e)) h))
  unfold supplyCollateral
  refine ⟨fun no => onto at_id (onto get (refuse (decide_eq_false (not_not_intro (word_zero.mpr (not_made no)))))),
    fun made zero => ?_,fun made some_ zero => ?_⟩
  · exact onto at_id (onto get (pass (decide_eq_true fun e => made (word_zero.mp e))
      (refuse (decide_eq_false (not_not_intro (word_zero.mpr zero))))))
  · exact onto at_id (onto get (pass (decide_eq_true fun e => made (word_zero.mp e))
      (pass (decide_eq_true fun e => some_ (word_zero.mp e)) (refuse (decide_eq_false (not_not_intro
          (address_zero.mpr zero)))))))

theorem Proof.withdrawCollateral_refuses (assets : U256) (who to : Address) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (withdrawCollateral p assets who to) "market not created") ∧
    (made → assets.val = 0 → Refuses cd s (withdrawCollateral p assets who to) "zero assets") ∧
    (made → assets.val ≠ 0 → to.val = 0 → Refuses cd s (withdrawCollateral p assets who to) "zero address") ∧
    (made → assets.val ≠ 0 → to.val ≠ 0 → ¬ Trusted cd s who →
      Refuses cd s (withdrawCollateral p assets who to) "unauthorized") :=
  ⟨no_market,fun made zero => in_market made (refuse (decide_eq_false (not_not_intro (word_zero.mpr zero)))),
    fun made some_ zero => in_market made (pass (decide_eq_true fun e => some_ (word_zero.mp e))
      (refuse (decide_eq_false (not_not_intro (address_zero.mpr zero))))),
    fun made some_ to_ no => in_market made (pass (decide_eq_true fun e => some_ (word_zero.mp e))
      (pass (decide_eq_true fun e => to_ (address_zero.mp e)) (onto (v := cd.sender) rfl (Ran.stopped
          (untrusted no)))))⟩

theorem Proof.liquidate_refuses (who : Address) (seized repaid : U256) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (liquidate p who seized repaid d) "market not created") ∧
    (made → ¬ OneOf seized repaid → Refuses cd s (liquidate p who seized repaid d) "inconsistent input") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no)))⟩

theorem Proof.accrueInterest_refuses (no : ¬ Exists s (marketAt cd (idOf cd p))) :
    Refuses cd s (accrueInterest p) "market not created" := no_market no

theorem Proof.flashLoan_refuses (token : Address) (assets : U256) (d : CallBytes) (zero : assets.val = 0) :
    Refuses cd s (flashLoan token assets d) "zero assets" := refuse (decide_eq_false (not_not_intro
        (word_zero.mpr zero)))

theorem Proof.createMarket_refuses :
    let irm := s.slot (hashPair cd p.irm.val 4) % W = 1
    let lltv := s.slot (hashPair cd p.lltv.val 5) % W = 1
    (¬ irm → Refuses cd s (createMarket p) "IRM not enabled") ∧
    (irm → ¬ lltv → Refuses cd s (createMarket p) "LLTV not enabled") ∧
    (irm → lltv → Exists s (marketAt cd (idOf cd p)) → Refuses cd s (createMarket p) "market already created") :=
  ⟨fun no => onto at_id (onto (v := decide _) rfl (refuse (decide_eq_false no))),
    fun yes no => onto at_id (onto (v := decide _) rfl (pass (decide_eq_true yes) (onto (v := decide _) rfl
      (refuse (decide_eq_false no))))),
    fun yes on made => onto at_id (onto (v := decide _) rfl (pass (decide_eq_true yes) (onto (v := decide _) rfl
      (pass (decide_eq_true on) (onto at_market (onto (v := ⟨lastUpdate s (marketAt cd (idOf cd p)),
        top_lt Nat.and_le_right⟩) rfl (refuse (decide_eq_false fun e => made (word_zero.mp e)))))))))⟩
end

section
variable (cd : TxCall) (s : Own) (own : Address.ofWord cd.sender = ownerOf s)
include own
private theorem as_owner {α : Type} {g : Unit → Tx α} {r : RunWith α} (h : g () cd s = r) :
    (onlyOwner >>= g) cd s = r :=
  onto (onto (v := cd.sender) rfl (onto (v := ownerOf s) rfl (Ran.passes (decide_eq_true own)))) h

/-- What the owner is refused. -/
theorem Proof.owner_refuses :
    (∀ who, who = ownerOf s → Refuses cd s (setOwner who) "already set") ∧
    (∀ who, who = recipientOf s → Refuses cd s (setFeeRecipient who) "already set") ∧
    (∀ irm : Address, s.slot (hashPair cd irm.val 4) % W = 1 → Refuses cd s (enableIrm irm) "already set") ∧
    (∀ lltv : U256, s.slot (hashPair cd lltv.val 5) % W = 1 → Refuses cd s (enableLltv lltv) "already set") ∧
    (∀ lltv : U256, s.slot (hashPair cd lltv.val 5) % W ≠ 1 → WAD.val ≤ lltv.val →
      Refuses cd s (enableLltv lltv) "max LLTV exceeded") :=
  ⟨fun _ e => as_owner cd s own (onto (v := ownerOf s) rfl (refuse (decide_eq_false (not_not_intro e)))),
    fun _ e => as_owner cd s own (onto (v := recipientOf s) rfl (refuse (decide_eq_false (not_not_intro e)))),
    fun irm on => as_owner cd s own (onto (v := decide (s.slot (hashPair cd irm.val 4) % W = 1)) rfl
      (refuse (by rw [decide_eq_true on]; rfl))),
    fun lltv on => as_owner cd s own (onto (v := decide (s.slot (hashPair cd lltv.val 5) % W = 1)) rfl
      (refuse (by rw [decide_eq_true on]; rfl))),
    fun lltv off big => as_owner cd s own (onto (v := decide (s.slot (hashPair cd lltv.val 5) % W = 1)) rfl (pass
        (by rw [decide_eq_false off]; rfl)
      (refuse (decide_eq_false (Nat.not_lt_of_le big)))))⟩

theorem Proof.setFee_refuses (p : MarketParams) (fee : U256) :
    let m := marketAt cd (idOf cd p)
    (¬ Exists s m → Refuses cd s (setFee p fee) "market not created") ∧
    (Exists s m → fee.val = feeOf s m → Refuses cd s (setFee p fee) "already set") ∧
    (Exists s m → fee.val ≠ feeOf s m → MAX_FEE.val < fee.val → Refuses cd s (setFee p fee) "max fee exceeded") := by
  have small : feeOf s (marketAt cd (idOf cd p)) < W := top_lt Nat.and_le_right
  refine ⟨fun no => as_owner cd s own (no_market no),fun made e => as_owner cd s own (in_market made ?_),
    fun made ne big => as_owner cd s own (in_market made ?_)⟩
  · refine onto (v := ⟨feeOf s (marketAt cd (idOf cd p)),small⟩) rfl (refuse (decide_eq_false (not_not_intro
      (same_word e))))
  · refine onto (v := ⟨feeOf s (marketAt cd (idOf cd p)),small⟩) rfl
      (pass (decide_eq_true fun e => ne (congrArg Word256.val e)) (refuse (decide_eq_false (Nat.not_le_of_lt big))))
end

theorem Proof.setAuthorization_refuses (cd : TxCall) (s : Own) (who : Address) (on : Bool)
    (same : on = decide (s.slot (allowedAt cd (Address.ofWord cd.sender).val who.val) % W = 1)) :
    Refuses cd s (setAuthorization who on) "already set" :=
  onto (v := cd.sender) rfl (onto (v := decide _) rfl (refuse (decide_eq_false (not_not_intro (congrArg
      (boolWord ·) same)))))

/-- The last nonce of all ends in a panic before it is compared. An answer of
    ecrecover other than the account, or none, is refused. -/
theorem Proof.setAuthorizationWithSig_refuses (cd : TxCall) (s : Own) (a : Authorization) (g : Signature) :
    let used := s.slot (nonceAt cd a.authorizer.val) % W
    let due := cd.blockCtx.timestamp % W ≤ a.deadline.val
    (¬ due → Refuses cd s (setAuthorizationWithSig a g) "signature expired") ∧
    (due → used + 1 < W → a.nonce.val ≠ used → Refuses cd s (setAuthorizationWithSig a g) "invalid nonce") ∧
    (due → used + 1 < W → a.nonce.val = used → cd.static = false → ∀ signer,
      precompileWord cd.toCall .ecRecover ([signedAs cd
          (separatorOf cd) a,g.v.val,g.r.val,g.s.val].flatMap wordBytes) =
        some signer → signer = 0 ∨ signer ≠ a.authorizer.val →
      Refuses cd s (setAuthorizationWithSig a g) "invalid signature") := by
  have time : now cd s = .pure ⟨cd.blockCtx.timestamp % W,Nat.mod_lt _ (by decide)⟩ s := by
    refine Eq.trans (show _ = RunWith.pure (⟨wadd (cd.blockCtx.timestamp % W) 0,_⟩ : U256) s from rfl) ?_
    simp only [show wadd (cd.blockCtx.timestamp % W) 0 = cd.blockCtx.timestamp % W from Nat.mod_mod _ _]
  have used : (liftM (Morpho.nonce.get a.authorizer) : Tx U256) cd s =
    .pure ⟨s.slot (nonceAt cd a.authorizer.val) % W,Nat.mod_lt _ (by decide)⟩ s := rfl
  refine ⟨fun late => onto time (refuse (decide_eq_false late)),fun due fits ne =>
      ?_,fun due fits e live signer is no => ?_⟩
  · exact onto time (pass (decide_eq_true due) (onto used (onto (Ran.add fits)
      (refuse (decide_eq_false fun e => ne (congrArg Word256.val e))))))
  · refine onto time (pass (decide_eq_true due) (onto used (onto (Ran.add fits) (pass (decide_eq_true ?_) ?_))))
    · exact same_word e
    · have answer (t : Own) : Tx.recover (signedAs cd
        (separatorOf cd) a) g.v.val g.r.val g.s.val cd t = .pure signer t := by
        unfold Tx.recover; rw [is]
      unfold Morpho.nonce.set
      refine onto (onto (v := nonceAt cd a.authorizer.val) rfl (Ran.store live)) ?_
      refine onto (v := _) (by unfold Core.hashPacked; rfl) (onto (v :=
          ⟨(separatorOf cd).val,(separatorOf cd).bound⟩) rfl
        (onto (v := signedAs cd (separatorOf cd) a) (by unfold Core.hashPacked; rfl) (onto (answer _) (refuse ?_))))
      · rcases no with rfl | ne
        · rfl
        · rw [decide_eq_false (Ne.symm ne), Bool.and_false]

/-! ### Of the deployed code -/

theorem Proof.runtime_setOwner (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator)
    (h : CallOf cd 0x13af4035 1) (new : cd.toCall 4 < 2^160) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : Address.ofWord (cd.toCall 4) ≠ ownerOf s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed fun r =>
      ∃ t, r = .returns [] t ∧ ownerOf t = Address.ofWord (cd.toCall 4) := by
  tx_runtime
  rw [show dispatch cd s = External.quiet (setOwner (Address.ofWord (cd.toCall 4))) cd s from
    External.dispatch_method (m := dispatch.methods[13]) (xs := (Address.ofWord (cd.toCall 4),())) dispatch.distinct
      (List.getElem_mem _) h.selected (.inr h.free) h.size (.address new (.nil _))]
  exact setOwner_goes allowed cd s _ live by_ other

/-- The words of a call on a market. -/
private theorem market_words {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam} {xs : ABI.ParamsType ps} (h : Named cd)
    (rest : ABI.Decodes cd.toCall n ps 5 xs) :
    ABI.Decodes cd.toCall n (.address :: .address :: .address :: .address :: .uint256 :: ps) 0
      ((paramsOf cd).loanToken,(paramsOf cd).collateralToken,(paramsOf cd).oracle,(paramsOf cd).irm,
        (paramsOf cd).lltv,xs) :=
  .address h.1 (.address h.2.1 (.address h.2.2.1 (.address h.2.2.2 (.word rest))))

/-! What the calls of four methods run. -/

section
variable {cd : TxCall} {s : Own}
private theorem withdraw_called (h : CallOf cd 0x5c2bea49 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
    (h2 : cd.toCall 260 < 2^160) : dispatch cd s = withdraw (paramsOf cd) (Word256.read cd.toCall 164)
      (Word256.read cd.toCall 196) (Address.ofWord (cd.toCall 228)) (Address.ofWord (cd.toCall 260)) cd s :=
  External.dispatch_method (m := dispatch.methods[1]) dispatch.distinct (List.getElem_mem _) h.selected (.inr h.free)
    h.size (market_words named (.word (.word (.address h1 (.address h2 (.nil _))))))
private theorem borrow_called (h : CallOf cd 0x50d8cd4b 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
    (h2 : cd.toCall 260 < 2^160) : dispatch cd s = borrow (paramsOf cd) (Word256.read cd.toCall 164)
      (Word256.read cd.toCall 196) (Address.ofWord (cd.toCall 228)) (Address.ofWord (cd.toCall 260)) cd s :=
  External.dispatch_method (m := dispatch.methods[2]) dispatch.distinct (List.getElem_mem _) h.selected (.inr h.free)
    h.size (market_words named (.word (.word (.address h1 (.address h2 (.nil _))))))
private theorem withdrawCollateral_called (h : CallOf cd 0x8720316d 8) (named : Named cd)
    (h1 : cd.toCall 196 < 2^160) (h2 : cd.toCall 228 < 2^160) : dispatch cd s = External.quiet (withdrawCollateral
      (paramsOf cd) (Word256.read cd.toCall 164) (Address.ofWord (cd.toCall 196)) (Address.ofWord (cd.toCall 228)))
        cd s :=
  External.dispatch_method (m := dispatch.methods[5]) dispatch.distinct (List.getElem_mem _) h.selected (.inr h.free)
    h.size (market_words named (.word (.address h1 (.address h2 (.nil _)))))

/-- The signature in the last three words of a call. -/
private def signatureOf (cd : TxCall) (small : cd.toCall 164 < 256) : Signature :=
  ⟨⟨cd.toCall 164,Nat.lt_trans small (by decide)⟩,Word256.read cd.toCall 196,Word256.read cd.toCall 228⟩
/- The words are read in two parts, since the unifier runs out of steps on
   all eight at once. -/
private theorem signature_words (h : cd.toCall 164 < 256) : ABI.Decodes cd.toCall 8 [.field 256,.bytes32,.bytes32] 5
    (⟨cd.toCall 164,h⟩,Word256.read cd.toCall 196,Word256.read cd.toCall 228,()) :=
  .field (p := 256) (i := 5) h (.digest (.digest (.nil _)))
private theorem authorization_words (h1 : cd.toCall 4 < 2^160) (h2 : cd.toCall 36 < 2^160) (h3 : cd.toCall 68 < 2)
    {ps : List ABI.AbiParam} {xs : ABI.ParamsType ps} (rest : ABI.Decodes cd.toCall 8 ps 5 xs) :
    ABI.Decodes cd.toCall 8 (.address :: .address :: .bool :: .uint256 :: .uint256 :: ps) 0
      (Address.ofWord (cd.toCall 4),Address.ofWord (cd.toCall 36),decide (cd.toCall 68 = 1),
        Word256.read cd.toCall 100,Word256.read cd.toCall 132,xs) :=
  .address h1 (.address h2 (.flag h3 (.word (.word rest))))
private theorem signature_called (h : CallOf cd 0x8069218f 8) (h1 : cd.toCall 4 < 2^160)
    (h2 : cd.toCall 36 < 2^160) (h3 : cd.toCall 68 < 2) (h4 : cd.toCall 164 < 256) :
    dispatch cd s = External.quiet (setAuthorizationWithSig (authorizationOf cd) (signatureOf cd h4)) cd s :=
  (External.dispatch_method (m := dispatch.methods[12]) dispatch.distinct (List.getElem_mem _) h.selected
    (.inr h.free) h.size (authorization_words h1 h2 h3 (signature_words h4))).trans rfl
end

/-- The code of Morpho, called with `createMarket`. -/
theorem Proof.runtime_createMarket (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator)
    (h : CallOf cd 0x8c1358a2 5) (named : Named cd) :
    let p := paramsOf cd
    let m := marketAt cd (idOf cd p)
    let q := hashPair cd (idOf cd p) 8
    [m, wadd m 1, wadd m 2, q, wadd q 1, wadd q 2, wadd q 3, wadd q 4].Pairwise (· ≠ ·) → cd.static = false →
    p.irm.val = 0 → s.slot (hashPair cd p.irm.val 4) % W = 1 → s.slot (hashPair cd p.lltv.val 5) % W = 1 →
    lastUpdate s m = 0 →
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed fun r => ∃ t, r = .returns [] t ∧
      lastUpdate t m = cd.blockCtx.timestamp % W % 2^128 ∧ s.slot m = t.slot m ∧
          s.slot (wadd m 1) = t.slot (wadd m 1) ∧
      (Address.ofWord (t.slot q % W)) = p.loanToken := by
  intro p m q apart live irm on1 on2 new
  tx_runtime
  rw [show dispatch cd s = External.quiet (createMarket (paramsOf cd)) cd s from
    External.dispatch_method (m := dispatch.methods[9]) dispatch.distinct (List.getElem_mem _) h.selected
        (.inr h.free)
      h.size (market_words named (.nil _))]
  exact createMarket_goes allowed cd s p apart live irm on1 on2 new

/-- The code of Morpho, called with `borrow` for an amount of assets. -/
theorem Proof.runtime_borrow (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
    (h : CallOf cd 0x50d8cd4b 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160) (h2 : cd.toCall 260 < 2^160)
    (exact_ : Word256.read cd.toCall 196 = (0 : U256)) (price : Nat) (lt : price < W) :
    let p := paramsOf cd
    let assets : U256 := Word256.read cd.toCall 164
    let who := Address.ofWord (cd.toCall 228)
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let owed := sharesOf (borrowAssets s m) (borrowTotal s m) assets.val
    let up := (borrowShares s q + owed) * (borrowAssets s m + assets.val + 1) + (borrowTotal s m + owed + 1000000 - 1)
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 →
        (Address.ofWord (cd.toCall 260)).val ≠ 0 →
    Trusted cd s who → assets.val * (borrowTotal s m + 1000000) + borrowAssets s m < W →
    borrowShares s q + owed ≤ TOP → borrowTotal s m + owed ≤ TOP → borrowAssets s m + assets.val ≤ supplyAssets s m →
    up < W → collateral s q * price < W → collateral s q * price / 1000000000000000000000000000000000000 *
        p.lltv.val < W →
    up / (borrowTotal s m + owed + 1000000) ≤ limit s q price p.lltv.val →
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Pays p.oracle price) fun r =>
      ∃ t, r = .returns [assets.val,owed] t ∧
      borrowAssets t m = borrowAssets s m + assets.val ∧ borrowTotal t m = borrowTotal s m + owed ∧
      borrowShares t q = borrowShares s q + owed ∧ supplyAssets t m = supplyAssets s m := by
  intro p assets who m q owed up apart live made same some_ to_ may f0 f1 f2 free g1 g2 g3 ok
  tx_runtime
  rw [borrow_called h named h1 h2, exact_]
  exact borrow_goes cd s p assets who _ price lt apart live made same some_ to_ may f0 f1 f2 free g1 g2 g3 ok

/-- The code of Morpho, called with `withdraw` for an amount of assets. -/
theorem Proof.runtime_withdraw (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
    (h : CallOf cd 0x5c2bea49 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160) (h2 : cd.toCall 260 < 2^160)
    (exact_ : Word256.read cd.toCall 196 = (0 : U256)) (o : Address) (price : Nat) :
    let p := paramsOf cd
    let assets : U256 := Word256.read cd.toCall 164
    let who := Address.ofWord (cd.toCall 228)
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let burned := sharesOf (supplyAssets s m) (supplyTotal s m) assets.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 →
        (Address.ofWord (cd.toCall 260)).val ≠ 0 →
    Trusted cd s who → assets.val * (supplyTotal s m + 1000000) + supplyAssets s m < W →
    burned ≤ supplyShares s q → burned ≤ supplyTotal s m → borrowAssets s m + assets.val ≤ supplyAssets s m →
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Pays o price) fun r =>
      ∃ t, r = .returns [assets.val,burned] t ∧
      supplyAssets t m = supplyAssets s m - assets.val ∧ supplyTotal t m = supplyTotal s m - burned ∧
      supplyShares t q = supplyShares s q - burned ∧ borrowAssets t m = borrowAssets s m := by
  intro p assets who m q burned apart live made same some_ to_ may f0 has all free
  tx_runtime
  rw [withdraw_called h named h1 h2, exact_]
  exact withdraw_goes cd s p assets who _ o price apart live made same some_ to_ may f0 has all free

/-- An account that owes nothing takes all of its collateral back from the
    deployed code, and the oracle is not asked. -/
theorem Proof.runtime_canWithdrawCollateralAll (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
    (h : CallOf cd 0x8720316d 8) (named : Named cd) (h1 : cd.toCall 196 < 2^160) (h2 : cd.toCall 228 < 2^160)
    (o : Address) (price : Nat) :
    let p := paramsOf cd
    let who := Address.ofWord (cd.toCall 196)
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    (Word256.read cd.toCall 164 : U256).val = collateral s q →
    Apart m q → cd.static = false → Exists s m → Current cd s m → (Address.ofWord (cd.toCall 228)).val ≠ 0 →
    Trusted cd s who → borrowShares s q = 0 → collateral s q ≠ 0 →
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Pays o price) fun r =>
      ∃ t, r = .returns [] t ∧ collateral t q = 0 := by
  intro p who m q all apart live made same to_ may none some_
  tx_runtime
  rw [withdrawCollateral_called h named h1 h2, same_word (b := ⟨collateral s q,top_lt Nat.and_le_right⟩) all]
  exact canWithdrawCollateralAll cd s p who _ o price apart live made same to_ may none some_

/-! ### What the deployed code refuses

The checks above from calldata on, for the methods without a `bytes` argument
that have one of the messages first. The code reverts with exactly these bytes,
whatever is in the storage and whoever its callees are: none was called. -/

section
variable (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
include own

private theorem refused {message : String} (h : dispatch cd s = .reverts (stringPayload message)) :
    CodeRefuses cd s separator message := by
  have run := Verified.bytecode _ rfl cd s own
  rw [h] at run
  exact run

theorem Proof.runtime_withdraw_refuses (h : CallOf cd 0x5c2bea49 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
    (h2 : cd.toCall 260 < 2^160) :
    let made := Exists s (marketAt cd (idOf cd (paramsOf cd)))
    let one := OneOf (Word256.read cd.toCall 164) (Word256.read cd.toCall 196)
    let to := (Address.ofWord (cd.toCall 260)).val
    let refuses := CodeRefuses cd s separator
    (¬ made → refuses "market not created") ∧ (made → ¬ one → refuses "inconsistent input") ∧
    (made → one → to = 0 → refuses "zero address") ∧
    (made → one → to ≠ 0 → ¬ Trusted cd s (Address.ofWord (cd.toCall 228)) → refuses "unauthorized") := by
  have all := withdraw_refuses cd s (paramsOf cd) (Word256.read cd.toCall 164) (Word256.read cd.toCall 196)
    (Address.ofWord (cd.toCall 228)) (Address.ofWord (cd.toCall 260))
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own ((withdraw_called h named h1 h2).trans r)
  exact ⟨fun a => go (all.1 a),fun a b => go (all.2.1 a b),fun a b c => go (all.2.2.1 a b c),
    fun a b c d => go (all.2.2.2 a b c d)⟩

theorem Proof.runtime_borrow_refuses (h : CallOf cd 0x50d8cd4b 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
    (h2 : cd.toCall 260 < 2^160) :
    let made := Exists s (marketAt cd (idOf cd (paramsOf cd)))
    let one := OneOf (Word256.read cd.toCall 164) (Word256.read cd.toCall 196)
    let to := (Address.ofWord (cd.toCall 260)).val
    let refuses := CodeRefuses cd s separator
    (¬ made → refuses "market not created") ∧ (made → ¬ one → refuses "inconsistent input") ∧
    (made → one → to = 0 → refuses "zero address") ∧
    (made → one → to ≠ 0 → ¬ Trusted cd s (Address.ofWord (cd.toCall 228)) → refuses "unauthorized") := by
  have all := borrow_refuses cd s (paramsOf cd) (Word256.read cd.toCall 164) (Word256.read cd.toCall 196)
    (Address.ofWord (cd.toCall 228)) (Address.ofWord (cd.toCall 260))
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own ((borrow_called h named h1 h2).trans r)
  exact ⟨fun a => go (all.1 a),fun a b => go (all.2.1 a b),fun a b c => go (all.2.2.1 a b c),
    fun a b c d => go (all.2.2.2 a b c d)⟩

theorem Proof.runtime_withdrawCollateral_refuses (h : CallOf cd 0x8720316d 8) (named : Named cd)
    (h1 : cd.toCall 196 < 2^160) (h2 : cd.toCall 228 < 2^160) :
    let made := Exists s (marketAt cd (idOf cd (paramsOf cd)))
    let assets := (Word256.read cd.toCall 164 : U256).val
    let to := (Address.ofWord (cd.toCall 228)).val
    let refuses := CodeRefuses cd s separator
    (¬ made → refuses "market not created") ∧ (made → assets = 0 → refuses "zero assets") ∧
    (made → assets ≠ 0 → to = 0 → refuses "zero address") ∧
    (made → assets ≠ 0 → to ≠ 0 → ¬ Trusted cd s (Address.ofWord (cd.toCall 196)) → refuses "unauthorized") := by
  have all := withdrawCollateral_refuses cd s (paramsOf cd) (Word256.read cd.toCall 164)
    (Address.ofWord (cd.toCall 196)) (Address.ofWord (cd.toCall 228))
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own
    ((withdrawCollateral_called h named h1 h2).trans (Ran.stopped r))
  exact ⟨fun a => go (all.1 a),fun a b => go (all.2.1 a b),fun a b c => go (all.2.2.1 a b c),
    fun a b c d => go (all.2.2.2 a b c d)⟩

theorem Proof.runtime_createMarket_refuses (h : CallOf cd 0x8c1358a2 5) (named : Named cd) :
    let p := paramsOf cd
    let irm := s.slot (hashPair cd p.irm.val 4) % W = 1
    let lltv := s.slot (hashPair cd p.lltv.val 5) % W = 1
    let refuses := CodeRefuses cd s separator
    (¬ irm → refuses "IRM not enabled") ∧ (irm → ¬ lltv → refuses "LLTV not enabled") ∧
    (irm → lltv → Exists s (marketAt cd (idOf cd p)) → refuses "market already created") := by
  have all := createMarket_refuses cd s (paramsOf cd)
  have is : dispatch cd s = External.quiet (createMarket (paramsOf cd)) cd s :=
    External.dispatch_method (m := dispatch.methods[9]) dispatch.distinct (List.getElem_mem _) h.selected
      (.inr h.free) h.size (market_words named (.nil _))
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own (is.trans (Ran.stopped r))
  exact ⟨fun a => go (all.1 a),fun a b => go (all.2.1 a b),fun a b c => go (all.2.2 a b c)⟩

/-- `setFee`, for the owner and for everybody else. -/
theorem Proof.runtime_setFee_refuses (h : CallOf cd 0x2b4f013c 6) (named : Named cd) :
    let m := marketAt cd (idOf cd (paramsOf cd))
    let owner := Address.ofWord cd.sender = ownerOf s
    let fee := (Word256.read cd.toCall 164 : U256).val
    let refuses := CodeRefuses cd s separator
    (¬ owner → refuses "not owner") ∧ (owner → ¬ Exists s m → refuses "market not created") ∧
    (owner → Exists s m → fee = feeOf s m → refuses "already set") ∧
    (owner → Exists s m → fee ≠ feeOf s m → MAX_FEE.val < fee → refuses "max fee exceeded") := by
  have all (own) := setFee_refuses cd s own (paramsOf cd) (Word256.read cd.toCall 164)
  have is : dispatch cd s = External.quiet (setFee (paramsOf cd) (Word256.read cd.toCall 164)) cd s :=
    External.dispatch_method (m := dispatch.methods[10]) dispatch.distinct (List.getElem_mem _) h.selected
      (.inr h.free) h.size (market_words named (.word (.nil _)))
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own (is.trans (Ran.stopped r))
  exact ⟨fun no => go ((owner_only cd s no).2.2.2.2 _ _),fun o a => go ((all o).1 a),
    fun o a b => go ((all o).2.1 a b),fun o a b c => go ((all o).2.2 a b c)⟩

/-- `enableLltv`, whose last check is why `lltvSmallerThanWad` holds. -/
theorem Proof.runtime_enableLltv_refuses (h : CallOf cd 0x4d98a93b 1) :
    let L := (Word256.read cd.toCall 4 : U256).val
    let owner := Address.ofWord cd.sender = ownerOf s
    let on := s.slot (hashPair cd L 5) % W = 1
    let refuses := CodeRefuses cd s separator
    (¬ owner → refuses "not owner") ∧ (owner → on → refuses "already set") ∧
    (owner → ¬ on → WAD.val ≤ L → refuses "max LLTV exceeded") := by
  have is : dispatch cd s = External.quiet (enableLltv (Word256.read cd.toCall 4)) cd s :=
    External.dispatch_method (m := dispatch.methods[15]) (xs := (Word256.read cd.toCall 4,())) dispatch.distinct
      (List.getElem_mem _) h.selected (.inr h.free) h.size (.word (.nil _))
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own (is.trans (Ran.stopped r))
  exact ⟨fun no => go ((owner_only cd s no).2.2.2.1 _),fun o a => go ((owner_refuses cd s o).2.2.2.1 _ a),
    fun o a b => go ((owner_refuses cd s o).2.2.2.2 _ a b)⟩

/-- `setAuthorizationWithSig`: too late, another nonce, or a signature from
    which ecrecover takes nobody or somebody else. -/
theorem Proof.runtime_setAuthorizationWithSig_refuses (h : CallOf cd 0x8069218f 8) (h1 : cd.toCall 4 < 2^160)
    (h2 : cd.toCall 36 < 2^160) (h3 : cd.toCall 68 < 2) (h4 : cd.toCall 164 < 256) :
    let a := authorizationOf cd
    let used := s.slot (nonceAt cd a.authorizer.val) % W
    let due := cd.blockCtx.timestamp % W ≤ a.deadline.val
    let refuses := CodeRefuses cd s separator
    (¬ due → refuses "signature expired") ∧
    (due → used + 1 < W → a.nonce.val ≠ used → refuses "invalid nonce") ∧
    (due → used + 1 < W → a.nonce.val = used → cd.static = false → ∀ signer,
      precompileWord cd.toCall .ecRecover ([signedAs cd (separatorOf cd) a,cd.toCall 164,cd.toCall 196,
        cd.toCall 228].flatMap wordBytes) = some signer → signer = 0 ∨ signer ≠ a.authorizer.val →
      refuses "invalid signature") := by
  have all := setAuthorizationWithSig_refuses cd s (authorizationOf cd) (signatureOf cd h4)
  have go {e} (r : Refuses cd s _ e) := refused cd s separator own
    ((signature_called h h1 h2 h3 h4).trans (Ran.stopped r))
  exact ⟨fun a => go (all.1 a),fun a b c => go (all.2.1 a b c),fun a b c d x e f => go (all.2.2 a b c d x e f)⟩
end

/-! ### The premises on slots hold together -/

private theorem toy_pair {cd : TxCall} (h : cd.chain.hash = toy) {b : Nat} (small : b < 1000) (k : Nat) :
    hashPair cd k b = 100 + 10 * b := by
  have big : 100 + 10 * 1000 < W := by decide
  unfold hashPair
  rw [h]
  unfold toy
  rw [List.drop_left' (Kernel.bytesOf_length 32 _), Kernel.beNat_bytesOf, show 256^32 = W by decide, Nat.mod_mod,
    Nat.mod_eq_of_lt (show b < W by omega), Nat.mod_eq_of_lt (by omega)]

/-- With some hash every premise on slots is met by every call, so the
    theorems about all calls are not empty. That Keccak-256 meets them for
    the calls at hand is not proved. -/
theorem Proof.premises_hold : ∃ w : Watch, w.Apart ∧ ∀ cd : TxCall, cd.chain.hash = toy →
    Clean w cd ∧ ∀ id who, w.market = marketAt cd id ∧ Apart (marketAt cd id) (positionAt cd id who) := by
  refine ⟨⟨130,170,0,none⟩,⟨by decide,by decide,by decide,by unfold Watch.Free; decide⟩,fun cd h => ?_⟩
  have m (id : Nat) : marketAt cd id = 130 := toy_pair h (by decide) _
  have q (id who : Nat) : positionAt cd id who = 1300 := by
    unfold positionAt; rw [toy_pair h (by decide) id]; exact toy_pair h (by decide) _
  have f (a b : Nat) : allowedAt cd a b = 1700 := by
    unfold allowedAt; rw [toy_pair h (by decide) a]; exact toy_pair h (by decide) _
  refine ⟨⟨?_,fun who i lt => ?_,fun i lt => ?_,?_,?_,?_,?_,?_,nofun⟩,fun id who => ⟨(m id).symm,?_⟩⟩
  · rw [m]; exact ⟨by decide,.inl rfl⟩
  · rw [q]; unfold Watch.Free; revert i; decide
  · rw [toy_pair h (by decide)]; unfold Watch.Free; revert i; decide
  · rw [toy_pair h (by decide)]; unfold Watch.Free; decide
  · rw [toy_pair h (by decide)]; unfold Watch.Free; decide
  · rw [f]; unfold Watch.Free; decide
  · rw [f]; unfold Watch.Free; decide
  · exact .inl (toy_pair h (by decide) _)
  · rw [m, q]; unfold Apart; decide

private theorem parity_pair {cd : TxCall} (h : cd.chain.hash = parity) {b : Nat} (small : b < 1000) (k : Nat) :
    hashPair cd k b = 100 + 10 * b + (if b = 120 then 2 * (k % 2) else if b = 6 then k % 2 else
      if b = 5 ∧ WAD.val ≤ k % W then 1 else 0) := by
  have big : 100 + 10 * 1000 + 2 < W := by decide
  have even : k % W % 2 = k % 2 := Nat.mod_mod_of_dvd k (by decide)
  unfold hashPair
  rw [h]
  unfold parity
  rw [List.drop_left' (Kernel.bytesOf_length 32 _), List.take_left' (Kernel.bytesOf_length 32 _),
      Kernel.beNat_bytesOf,
    Kernel.beNat_bytesOf, show 256^32 = W by decide, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt
        (show b < W by omega)]
  dsimp only
  rw [even]
  refine Nat.mod_eq_of_lt ?_
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem parity_limit {cd : TxCall} (h : cd.chain.hash = parity) (L : Nat) :
    hashPair cd L 5 = if WAD.val ≤ L % W then 151 else 150 := by
  rw [parity_pair h (by decide)]
  by_cases big : WAD.val ≤ L % W
  · rw [ite_eq_left big, ite_eq_left (c := 5 = 5 ∧ _) ⟨rfl,big⟩]; rfl
  · rw [ite_eq_right big, ite_eq_right (c := 5 = 5 ∧ _) fun e => big e.2]; rfl

/-- The premises of the rules hold together, for the accounts 0 and 1 and with
    1 as the one that strangers do not harm. Every limit of 100% or more has its
    flag in a watched slot, which no call with a smaller one writes. -/
theorem Proof.sites_hold : ∃ w : Site, SlotsApart w.spans ∧ w.accounts = [0,1] ∧ ∀ cd : TxCall, cd.chain.hash = parity →
    (Address.ofWord cd.sender).val % 2 = 0 → (Address.ofWord (cd.toCall 4)).val = 0 →
    (∀ who, accountOf cd = some who → who.val ∈ [0,1]) →
    w.Meets cd ∧ Stranger w ⟨1,by decide⟩ cd ∧ (∀ id a, w.market = marketAt cd id ∧ w.seat a = positionAt cd id a) ∧
      ∀ L, WAD.val ≤ L → L < W → hashPair cd L 5 ∈ w.extra := by
  let w : Site := ⟨130,fun a => 1300 + 2 * (a % 2),[0,1],[1710,151],by decide,by decide,by decide⟩
  have slot (k : Nat) : w.Slot k ↔ k ∈ [1,130,131,132,1710,151,1300,1301,1302,1303] := by
    unfold Site.Slot
    simp only [w, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [show wadd 130 1 = 131 by decide, show wadd 130 2 = 132 by decide,
      show wadd (1300 + 2 * (0 % 2)) 1 = 1301 by decide, show wadd (1300 + 2 * (1 % 2)) 1 = 1303 by decide]
    constructor <;> intro h <;> omega
  refine ⟨w,by unfold SlotsApart Site.spans Span.Apart; decide,rfl,
    fun cd h even zero named => ?_⟩
  have m (id : Nat) : marketAt cd id = 130 := parity_pair h (by decide) _
  have q (id a : Nat) : positionAt cd id a = 1300 + 2 * (a % 2) := by
    unfold positionAt; rw [show hashPair cd id 2 = 120 from parity_pair h (by decide) id]; exact parity_pair h
        (by decide) _
  have f (a b : Nat) : allowedAt cd a b = 1700 + 10 * (a % 2) := by
    unfold allowedAt
    rw [show hashPair cd a 6 = 160 + a % 2 from parity_pair h (by decide) a, parity_pair h (by omega)]
    split
    · omega
    · split
      · omega
      · split <;> omega
  refine ⟨⟨.inl ⟨m _,fun a _ => q _ a,named⟩,fun _ => by rw [zero]; decide,fun i lt => ?_,?_,fun small => ?_,?_,fun _ =>
      ⟨?_,?_⟩⟩,
    ⟨fun e => ?_,?_⟩,fun id a => ⟨(m id).symm,(q id a).symm⟩,fun L big lt => ?_⟩
  · rw [show hashPair cd (idOf cd (paramsOf cd)) 8 = 180 from parity_pair h (by decide) _, slot]; revert i; decide
  · rw [show hashPair cd (Address.ofWord (cd.toCall 4)).val 4 = 140 from parity_pair h (by decide) _, slot]; decide
  · rw [parity_limit h, ite_eq_right (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) small)), slot]; decide
  · rw [f, even, slot]; decide
  · rw [show nonceAt cd (Address.ofWord (cd.toCall 4)).val = 170 from parity_pair h (by decide) _, slot]; decide
  · rw [f, zero, slot]; decide
  · rw [e] at even; exact absurd even (by decide)
  · rw [f]; decide
  · rw [parity_limit h, Nat.mod_eq_of_lt lt, ite_eq_left big]; decide

/-! ### A loan that goes through

`borrow_goes` has many premises. Here is a state in which all of them hold: a
market with 100 tokens supplied and 50 borrowed, one of these by an account
that has put up ten tokens of collateral, each as dear as a loan token. It
borrows one more. The hash is `toy` again. -/

/-- The premises of `borrow_goes` hold together: here the loan goes through. -/
theorem Proof.borrow_premises : Run.wp (Pays ⟨18,by decide⟩ (E18 * E18))
    (borrow pair ⟨E18,by decide⟩ 0 ⟨1,by decide⟩ ⟨1,by decide⟩ borrower lent) fun r => ∃ t,
      r = .returns [E18,E18 * 1000000] t ∧ borrowAssets t 130 = 51 * E18 ∧
      borrowShares t 1300 = 2 * E18 * 1000000 := by
  have hm : marketAt borrower (idOf borrower pair) = 130 := toy_pair rfl (by decide) _
  have hq : positionAt borrower (idOf borrower pair) 1 = 1300 := by
    unfold positionAt; rw [toy_pair rfl (by decide) (idOf borrower pair)]; exact toy_pair rfl (by decide) _
  have goes := borrow_goes borrower lent pair ⟨E18,by decide⟩ ⟨1,by decide⟩ ⟨1,by decide⟩ (E18 * E18) (by decide)
  simp only [hm, hq] at goes
  refine Run.wp_mono (fun _ _ _ h => h) (fun r h => ?_) (goes (by unfold Apart; decide) rfl (by unfold Exists; decide)
    (by unfold Current; decide) (by decide) (by decide) (.inl rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))
  obtain ⟨t,e,a,_,b,_⟩ := h
  exact ⟨t,e,a,b⟩

/-- `lltvSmallerThanWad` says something where `L` is 100% or more: all of its
    premises hold together there, for any such `L`. -/
theorem Proof.lltv_premises (L : Nat) (big : WAD.val ≤ L) (lt : L < W) : ∃ (w : Site) (cd : TxCall) (s : Own),
    SlotsApart w.spans ∧ w.Meets cd ∧ (recipientOf s).val ∈ w.accounts ∧ hashPair cd L 5 ∈ w.extra ∧
      s.slot (hashPair cd L 5) % W ≠ 1 := by
  obtain ⟨w,ap,on,all⟩ := sites_hold
  obtain ⟨meets,_,_,limits⟩ := all {borrower with chain.hash := parity, caller := 0} rfl (by decide) (by decide)
    fun _ e => by cases (show (none : Option Address) = some _ from e)
  exact ⟨w,_,{lent with store.slot := fun _ => 0},ap,meets,by rw [on]; decide,limits L big lt,fun e => nomatch (e : 0 = 1)⟩

end MorphoSpec
