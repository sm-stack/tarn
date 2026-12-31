-- SPDX-License-Identifier: GPL-2.0-or-later
import Spec.Liveness

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

namespace Proof
end Proof
open MorphoSpec.Proof

/-! ### What stays as it is -/

/-- Before the first market is made the invariant holds: the storage is empty
    but for the owner in slot 0. -/
theorem Proof.fresh {w : Watch} (ap : w.Apart) (s : Own) (empty : ∀ q, q ≠ 0 → s.slot q = 0) (none : w.least = 0)
    (o : ∀ o, w.owner = some o → ownerOf s = o) : Sound w s := by
  refine ⟨?_,none ▸ Nat.zero_le _,o⟩
  have one : s.slot (Market.totalBorrowAssets w.market) = 0 := empty _ (ap.owner 1 (by decide))
  unfold borrowAssets
  rw [one]
  exact Nat.zero_le _

/-- What the constructor leaves: an empty storage but for the owner. -/
private theorem construct_leaves {P : Own → Prop} (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own)
    (empty : ∀ q, s.slot q = 0)
    (h : ∀ t : Own, (∀ q, q ≠ 0 → t.slot q = 0) → ownerOf t = Address.ofWord (wordAt args 0) → P t) :
    Run.wp allowed (create image args cd s) (Leaves P) := by
  have left {t : Own} (h : P t) (bs : List Nat) : Run.wp allowed (output bs t) (Leaves P) := by
    unfold output; split <;> exact h
  have arg {i : Nat} {k : U256 → Tx (List Nat)} {post : Resolved → Prop} :
      Run.wp allowed ((codeArg args i >>= k) cd s) post ↔
        Run.wp allowed (k ⟨wordAt args i,Kernel.loadWord_lt _ _⟩ cd s) post := Iff.rfl
  unfold create Constructor.unpaid Constructor.addr construct Morpho.owner.set SetOwner.emit
  simp only [Tx.bind_assoc, tx_wp, Tx.pure_bind, arg]
  intro _ fits _ _ _
  refine left (h _ (fun q ne => ?_) ?_) _
  · simp only [ne, tx_frame]
    exact empty q
  · simp only [ownerOf, tx_frame]
    exact congrArg Address.ofWord (Nat.mod_eq_of_lt (Nat.lt_of_le_pred (by decide) fits))
/-- The constructor leaves just that, with the account that its first word
    names as the owner. -/
theorem Proof.created {w : Watch} (ap : w.Apart) (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own)
    (empty : ∀ q, s.slot q = 0) (none : w.least = 0) (o : ∀ o, w.owner = some o → Address.ofWord (wordAt args 0) = o) :
    Run.wp allowed (create image args cd s) (Leaves (Sound w)) :=
  construct_leaves allowed image args cd s empty fun t rest is => fresh ap t rest none fun a e => is.trans (o a e)

/-! ### Effects of a single call -/

/-- In the middle of a method that works on the market at `m` and the position
    at `q`: what they had in `s`, and `b` now. -/
structure Booked (s : Own) (m q : Nat) (b : Book) (t : Own) : Prop where
  rest : Elsewhere m q s t
  book : Apart m q → bookOf t m q = b

private theorem Booked.start (s : Own) (m q : Nat) : Booked s m q (bookOf s m q) s :=
  ⟨fun _ _ _ _ _ _ => rfl,fun _ => rfl⟩

/-- One write to one of the five slots. -/
private theorem Booked.put {s t : Own} {m q k v : Nat} {b b' : Book} (h : Booked s m q b t)
    (own : k = m ∨ k = wadd m 1 ∨ k = wadd m 2 ∨ k = q ∨ k = wadd q 1)
    (new : Apart m q → bookOf (t.sstore k v) m q = b') : Booked s m q b' (t.sstore k v) := by
  refine ⟨fun x h0 h1 h2 h3 h4 => ?_,new⟩
  rw [show (t.sstore k v).slot x = t.slot x from ite_eq_right fun e => by
    rcases own with o | o | o | o | o <;> rw [e] at h0 h1 h2 h3 h4 <;> first
      | exact h0 o | exact h1 o | exact h2 o | exact h3 o | exact h4 o]
  exact h.rest x h0 h1 h2 h3 h4

namespace Does
variable {I : Own → Prop} {β : Type} {cd : TxCall} {T : β → Own → Prop} {s : Own} {m q : Nat} {b : Book} {v : U256}

section
variable {f : U256 → Tx β}
/-- A word that a method reads is the one in the books. -/
private theorem see {n : Own → Nat} {field : Book → Nat} {x : Tx U256} (small : ∀ t, n t ≤ TOP)
    (e : ∀ t, x cd t = .pure ⟨n t,top_lt (small t)⟩ t) (is : ∀ t, field (bookOf t m q) = n t)
    (g : ∀ x : U256, (Apart m q → x.val = field b) ∧ x.val ≤ TOP → Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (x >>= f) T :=
  .find (fun t h => ⟨⟨n t,top_lt (small t)⟩,⟨fun ap => (is t).symm.trans (congrArg field (h.book ap)),small t⟩,e t⟩) g

@[tx_vc_rule] theorem seeSupplyAssets (g : ∀ x : U256, (Apart m q → x.val = b.supplyAssets) ∧ x.val ≤ TOP →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Market.totalSupplyAssets.getAt ⟨m⟩) >>= f) T :=
  see (n := (supplyAssets · m)) (field := Book.supplyAssets) (fun t => supplyAssets_le t m) (fun _ => rfl) (fun _ =>
      rfl) g
@[tx_vc_rule] theorem seeSupplyTotal (g : ∀ x : U256, (Apart m q → x.val = b.supplyTotal) ∧ x.val ≤ TOP →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Market.totalSupplyShares.getAt ⟨m⟩) >>= f) T :=
  see (n := (supplyTotal · m)) (field := Book.supplyTotal) (fun t => supplyTotal_le t m) (fun _ => rfl) (fun _ =>
      rfl) g
@[tx_vc_rule] theorem seeBorrowAssets (g : ∀ x : U256, (Apart m q → x.val = b.borrowAssets) ∧ x.val ≤ TOP →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Market.totalBorrowAssets.getAt ⟨m⟩) >>= f) T :=
  see (n := (borrowAssets · m)) (field := Book.borrowAssets) (fun t => borrowAssets_le t m) (fun _ => rfl) (fun _ =>
      rfl) g
@[tx_vc_rule] theorem seeBorrowTotal (g : ∀ x : U256, (Apart m q → x.val = b.borrowTotal) ∧ x.val ≤ TOP →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Market.totalBorrowShares.getAt ⟨m⟩) >>= f) T :=
  see (n := (borrowTotal · m)) (field := Book.borrowTotal) (fun t => borrowTotal_le t m) (fun _ => rfl) (fun _ =>
      rfl) g
@[tx_vc_rule] theorem seeBorrowShares (g : ∀ x : U256, (Apart m q → x.val = b.borrowShares) ∧ x.val ≤ TOP →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Position.borrowShares.getAt ⟨q⟩) >>= f) T :=
  see (n := (borrowShares · q)) (field := Book.borrowShares) (fun _ => Nat.and_le_right) (fun _ => rfl) (fun _ =>
      rfl) g
@[tx_vc_rule] theorem seeCollateral (g : ∀ x : U256, (Apart m q → x.val = b.collateral) ∧ x.val ≤ TOP →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Position.collateral.getAt ⟨q⟩) >>= f) T :=
  see (n := (collateral · q)) (field := Book.collateral) (fun _ => Nat.and_le_right) (fun _ => rfl) (fun _ => rfl) g
@[tx_vc_rule] theorem seeSupplyShares (g : ∀ x : U256, (Apart m q → x.val = b.supplyShares) →
      Does I cd (Booked s m q b) (f x) T) :
    Does I cd (Booked s m q b) (liftM (Position.supplyShares.getAt ⟨q⟩) >>= f) T :=
  .find (fun t h => ⟨⟨supplyShares t q,Nat.mod_lt _ (by decide)⟩,
    fun ap => congrArg Book.supplyShares (h.book ap),rfl⟩) g
end

section
variable {f : Unit → Tx β}
/-- A setter of a field that shares its slot. `is` is what the books say after
    it, and the same steps find that for each of the seven fields. -/
private theorem put {q' : Nat} {k : U256 → Nat} {e : List Nat} {b' : Book}
    (own : q' = m ∨ q' = wadd m 1 ∨ q' = wadd m 2 ∨ q' = q ∨ q' = wadd q 1) (g : Does I cd (Booked s m q b') (f ()) T)
    (is : ∀ t : Own, v.val ≤ 340282366920938463463374607431768211455 → Apart m q → bookOf t m q = b →
      bookOf (t.sstore q' (k ⟨t.slot q' % W,Nat.mod_lt _ (by decide)⟩)) m q = b' := by
        intro t fits ap this
        subst this
        simp only [Apart, tx_apart] at ap
        unfold bookOf supplyAssets supplyTotal borrowAssets borrowTotal lastUpdate feeOf supplyShares borrowShares
          collateral
        simp only [ap, fits, tx_storage, tx_frame]) :
    Does I cd (Booked s m q b) ((Core.req (decide (v.val ≤ 340282366920938463463374607431768211455)) e >>= fun _ =>
      readSlot q' >>= fun old => sstore q' (k old)) >>= f) T :=
  .assoc (.req fun fits => .pack (fun t h => h.put own fun ap => is t (of_decide_eq_true fits) ap (h.book ap)) g)

@[tx_vc_rule] theorem putSupplyAssets (g : Does I cd (Booked s m q {b with supplyAssets := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Market.totalSupplyAssets.setAt ⟨m⟩ v >>= f) T := put (.inl rfl) g
@[tx_vc_rule] theorem putSupplyTotal (g : Does I cd (Booked s m q {b with supplyTotal := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Market.totalSupplyShares.setAt ⟨m⟩ v >>= f) T := put (.inl rfl) g
@[tx_vc_rule] theorem putBorrowAssets (g : Does I cd (Booked s m q {b with borrowAssets := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Market.totalBorrowAssets.setAt ⟨m⟩ v >>= f) T := put (.inr (.inl rfl)) g
@[tx_vc_rule] theorem putBorrowTotal (g : Does I cd (Booked s m q {b with borrowTotal := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Market.totalBorrowShares.setAt ⟨m⟩ v >>= f) T := put (.inr (.inl rfl)) g
theorem putLastUpdate (g : Does I cd (Booked s m q {b with lastUpdate := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Market.lastUpdate.setAt ⟨m⟩ v >>= f) T := put (.inr (.inr (.inl rfl))) g
@[tx_vc_rule] theorem putBorrowShares (g : Does I cd (Booked s m q {b with borrowShares := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Position.borrowShares.setAt ⟨q⟩ v >>= f) T := put (.inr (.inr (.inr (.inr rfl)))) g
@[tx_vc_rule] theorem putCollateral (g : Does I cd (Booked s m q {b with collateral := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Position.collateral.setAt ⟨q⟩ v >>= f) T := put (.inr (.inr (.inr (.inr rfl)))) g
@[tx_vc_rule] theorem putSupplyShares (g : Does I cd (Booked s m q {b with supplyShares := v.val}) (f ()) T) :
    Does I cd (Booked s m q b) (Position.supplyShares.setAt ⟨q⟩ v >>= f) T := by
  refine .write (fun t h => h.put (.inr (.inr (.inr (.inl rfl)))) fun ap => ?_) g
  have := h.book ap
  subst this
  simp only [Apart, tx_apart] at ap
  unfold bookOf supplyAssets supplyTotal borrowAssets borrowTotal lastUpdate feeOf supplyShares borrowShares collateral
  simp only [ap, tx_storage, tx_frame]
@[tx_vc_rule] theorem noted {ts ds : List Nat} (g : Does I cd (Booked s m q b) (f ()) T) :
    Does I cd (Booked s m q b) (logWords ts ds >>= f) T := .log (fun _ _ h => ⟨h.rest,h.book⟩) g
/-- An event after a single write. -/
theorem noted' {l : Nat → Nat} {ts ds : List Nat} (g : Does I cd (fun t => t.slot = l) (f ()) T) :
    Does I cd (fun t => t.slot = l) (logWords ts ds >>= f) T := .log (fun _ _ h => h) g
end

/-- Who gets past the check is trusted. -/
theorem trusts {who : Address} {f : Unit → Tx β} (g : Trusted cd s who → Does I cd (· = s) (f ()) T) :
    Does I cd (· = s) (senderAuthorized (Address.ofWord cd.sender) who >>= f) T := by
  refine .learn (φ := fun _ => Trusted cd s who) (fun t h => ?_) fun _ may => g may
  subst h
  unfold senderAuthorized
  by_cases me : Address.ofWord cd.sender = who
  · rw [ite_eq_left me]; exact .inl ⟨(),.inl me,(Ran.next (v := true) rfl).trans (Ran.passes rfl)⟩
  · rw [ite_eq_right me]
    by_cases on : t.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1
    · refine .inl ⟨(),.inr on,?_⟩
      exact (Ran.next (v := decide (t.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1)) rfl).trans
        (Ran.passes (decide_eq_true on))
    · refine .inr (.inl ⟨stringPayload "unauthorized",?_⟩)
      exact (Ran.next (v := decide (t.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1)) rfl).trans
        (Ran.refuses (decide_eq_false on))
end Does

/-- Who owes nothing is healthy. -/
private theorem yields_healthyAt {p : MarketParams} {m : At Market} {q : At Position} {shares price : U256} :
    Yields (healthyAt p m q shares price) fun ok => shares.val = 0 → ok = true := by
  unfold healthyAt
  refine .step fun _ => .step fun total => .bind yields_toAssetsUp fun owed e => .step fun _ => .step fun _ =>
      .step fun _ =>
    .done fun none => decide_eq_true ?_
  show owed.val ≤ _
  rw [e, none, Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  exact Nat.zero_le _

/-! ### The methods, step by step -/

private theorem zero_val : (0 : U256).val = 0 := rfl

/-- What the setter of a slot leaves. -/
private theorem slot_sstore {t u : Own} (same : t.slot = u.slot) (k v : Nat) : (t.sstore k v).slot =
    (u.sstore k v).slot := by
  unfold Own.sstore; simp only [same]
private theorem slot_other {t : Own} {k q v : Nat} (ne : k ≠ q) : (t.sstore q v).slot k = t.slot k := ite_eq_right ne

/-- What `createMarket` has written so far. -/
private structure Made (cd : TxCall) (s t : Own) : Prop where
  rest : ∀ k, k ≠ wadd (marketAt cd (idOf cd (paramsOf cd))) 2 → (∀ i, i < 5 → k ≠ wadd (hashPair cd (idOf cd
      (paramsOf cd)) 8) i) → t.slot k = s.slot k
  same : (∀ i, i < 5 → wadd (marketAt cd (idOf cd (paramsOf cd))) 2 ≠ wadd (hashPair cd (idOf cd
      (paramsOf cd)) 8) i) → feeOf t (marketAt cd (idOf cd (paramsOf cd))) = feeOf s (marketAt cd (idOf cd
          (paramsOf cd)))
private theorem Made.next {cd : TxCall} {s t : Own} (h : Made cd s t) (i v : Nat) (lt : i < 5) :
    Made cd s (t.sstore (wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i) v) :=
  ⟨fun k ne far => (slot_other (far i lt)).trans (h.rest k ne far),fun far => by
    rw [← h.same far]; unfold feeOf; rw [slot_other (far i lt)]⟩
private theorem Made.first {cd : TxCall} {s t : Own} (h : Made cd s t) (v : Nat) :
    Made cd s (t.sstore (hashPair cd (idOf cd (paramsOf cd)) 8) v) := by
  have := h.next 0 v (by decide)
  rwa [first_slot (show hashPair cd (idOf cd (paramsOf cd)) 8 < W from Nat.mod_lt _ (by decide))] at this

private theorem Made.logged {cd : TxCall} {s t : Own} (h : Made cd s t) (l : Tarn.Tx.Log) : Made cd s (t.emit l) :=
    ⟨h.rest,h.same⟩

/-- The market that a call names, with a position in it, and its id as a word. -/
private abbrev marketOf (cd : TxCall) : Nat := marketAt cd (idOf cd (paramsOf cd))
private abbrev seatOf (cd : TxCall) (who : Nat) : Nat := positionAt cd (idOf cd (paramsOf cd)) who
private abbrev wordOf (cd : TxCall) : Bytes32 := Word256.ofNat (idOf cd (paramsOf cd))

section Walk
variable {I : Own → Prop} {cd : TxCall} (closed : Closed I cd) (low : Low I cd)

include closed
private theorem ends_accrued {s : Own} {b b' : Book} (i : I s)
    (is : bookOf s (marketOf cd) (seatOf cd (recipientOf s).val) = b)
    (h : Apart (marketOf cd) (seatOf cd (recipientOf s).val) → Accrued b b') :
    ∀ t, Booked s (marketOf cd) (seatOf cd (recipientOf s).val) b' t → I t := fun t g =>
  closed s s t i i (.accrued g.rest fun ap => (g.book ap).symm ▸ is ▸ h ap)
private theorem ends_changed {seen s : Own} {who : Address} {b b' : Book} (j : I seen) (i : I s)
    (named : accountOf cd = some who) (is : bookOf s (marketOf cd) (seatOf cd who.val) = b)
    (h : Apart (marketOf cd) (seatOf cd who.val) → Change cd seen who b b') :
    ∀ t, Booked s (marketOf cd) (seatOf cd who.val) b' t → I t := fun t g =>
  closed seen s t j i (.changed who named g.rest fun ap => (g.book ap).symm ▸ is ▸ h ap)
omit closed

/-- From here on the books of the market and of `who` are followed. -/
private theorem Does.follow {α : Type} {x : Tx α} {T : α → Own → Prop} (who : Own → Address)
    (h : ∀ s b, I s → bookOf s (marketOf cd) (seatOf cd (who s).val) = b →
      Does I cd (Booked s (marketOf cd) (seatOf cd (who s).val) b) x T) :
    Does I cd I x T := .enter (fun s i => h s _ i rfl) fun _ _ => Booked.start ..

include low in
private theorem Does.seeRecipient {β : Type} {s : Own} {b : Book} {f : Address → Tx β} {T : β → Own
    → Prop} {who : Address}
    (far : ∀ i, i < 2 → wadd (seatOf cd who.val) i ≠ 1) (g : Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b) (f
        (recipientOf s)) T) :
    Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b) (liftM Morpho.feeRecipient.get >>= f) T := by
  refine .find (φ := (· = recipientOf s)) (fun t h => ⟨recipientOf t,?_,rfl⟩) fun a e => e ▸ g
  have m0 := low.1 0 (by decide)
  have q0 := far 0 (by decide)
  rw [first_slot (show (marketOf cd) < W from Nat.mod_lt _ (by decide))] at m0
  rw [first_slot (position_lt ..)] at q0
  unfold recipientOf
  rw [h.rest 1 m0.symm (low.1 1 (by decide)).symm (low.1 2 (by decide)).symm q0.symm (far 1 (by decide)).symm]

/-- Who may be liquidated owes something. -/
private theorem Does.unhealthy {β : Type} {f : Unit → Tx β} {T : β → Own → Prop} {P : Own → Prop} {ps : MarketParams}
    {m : At Market} {q : At Position} {shares price : U256} {e : List Nat}
    (g : shares.val ≠ 0 → Does I cd P (f ()) T) :
    Does I cd P (healthyAt ps m q shares price >>= fun ok => Core.req (!ok) e >>= f) T :=
  .yields yields_healthyAt fun ok h => .req fun no => g fun z => by rw [h z] at no; cases no

include closed low in
theorem accrue_does : Does I cd I (accrue (paramsOf cd) (wordOf cd) ⟨marketOf cd⟩) fun _ => I := by
  have rated {β : Type} {f : U256 → Tx β} {T : β → Own → Prop} {irm : Address} {st : MarketState}
      (h : ∀ rate s b, I s → bookOf s (marketOf cd) (seatOf cd (recipientOf s).val) = b →
        Does I cd (Booked s (marketOf cd) (seatOf cd (recipientOf s).val) b) (f rate) T) :
      Does I cd I (IIrm.borrowRate irm (paramsOf cd) st >>= f) T := by
    refine .bind (Q := fun _ => I) (.last ?_) fun rate => Does.follow recipientOf (h rate)
    unfold IIrm.borrowRate
    tx_vc
    all_goals exact fun _ i => i
  have far := low.2
  refine .last ?_
  unfold accrue AccrueInterest.emit
  tx_vc [rated fun _ s b i is => ?_, Does.seeRecipient low (far _ i) ?_, Does.putLastUpdate ?_,
    Does.follow recipientOf fun _ _ i is => Does.putLastUpdate ?_]
  all_goals try exact fun _ i => i
  all_goals
    refine ends_accrued closed i is fun ap => ?_
    tx_given ap
    refine ⟨?_,?_,?_⟩ <;> dsimp only <;> tx_sums

/-! The changes that a method makes once it knows the amounts. `seen` is the
    state in which it checked its caller. -/

include closed in
/-- Events and answers of callees leave the slots, and so the invariant. -/
theorem Closed.quiet {s t : Own} (i : I s) (same : t.slot = s.slot) : I t :=
  closed s s t i i (.accrued (fun _ _ _ _ _ _ => by rw [same]) fun _ => by
    unfold bookOf supplyAssets supplyTotal borrowAssets borrowTotal lastUpdate feeOf supplyShares borrowShares
      collateral
    rw [same]
    exact ⟨⟨rfl,Nat.le_refl _⟩,⟨rfl,Nat.le_refl _⟩,rfl,rfl,rfl,rfl⟩)

section
variable {seen s : Own} {who : Address} {b : Book} (j : I seen) (i : I s) (named : accountOf cd = some who)
  (is : bookOf s (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) who.val) = b)
include closed j i named is

theorem supplied_does {d : CallBytes} {ta ts a n : U256}
    (ea : Apart (marketOf cd) (seatOf cd who.val) → ta.val = b.supplyAssets)
    (es : Apart (marketOf cd) (seatOf cd who.val) → ts.val = b.supplyTotal) :
    Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b)
      (supplied ⟨marketOf cd⟩ (wordOf cd) (paramsOf cd) who d ta ts a n) fun _ => I := by
  refine .last ?_
  unfold supplied Supply.emit ICallbacks.onMorphoSupply safeTransferFrom
  tx_vc
  all_goals first
    | exact fun _ i => i
    | refine ends_changed closed j i named is fun ap => ?_
      tx_given ap
      refine .supplied ?_ ?_ ?_ <;> dsimp only <;> tx_sums
theorem withdrawn_does (may : Trusted cd seen who) {to : Address} {ta ts a n : U256}
    (ea : Apart (marketOf cd) (seatOf cd who.val) → ta.val = b.supplyAssets)
    (es : Apart (marketOf cd) (seatOf cd who.val) → ts.val = b.supplyTotal) :
    Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b)
      (withdrawn ⟨marketOf cd⟩ (wordOf cd) (paramsOf cd) who to ta ts a n) fun _ => I := by
  refine .last ?_
  unfold withdrawn Withdraw.emit safeTransfer
  tx_vc
  all_goals first
    | exact fun _ i => i
    | refine ends_changed closed j i named is fun ap => ?_
      tx_given ap
      refine .withdrawn may ?_ ?_ ?_ <;> dsimp only <;> tx_sums
theorem borrowed_does (may : Trusted cd seen who) {to : Address} {ta ts a n : U256}
    (es : Apart (marketOf cd) (seatOf cd who.val) → ts.val = b.borrowTotal) :
    Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b)
      (borrowed ⟨marketOf cd⟩ (wordOf cd) (paramsOf cd) who to ta ts a n) fun _ => I := by
  refine .last ?_
  unfold borrowed requireHealthy Borrow.emit safeTransfer
  tx_vc
  all_goals first
    | exact fun _ i => i
    | refine ends_changed closed j i named is fun ap => ?_
      tx_given ap
      refine .borrowed may ?_ ?_ ?_ <;> dsimp only <;> tx_sums
theorem repaid_does {d : CallBytes} {ta ts a n : U256}
    (ea : Apart (marketOf cd) (seatOf cd who.val) → ta.val = b.borrowAssets)
    (es : Apart (marketOf cd) (seatOf cd who.val) → ts.val = b.borrowTotal) :
    Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b)
      (repaid ⟨marketOf cd⟩ (wordOf cd) (paramsOf cd) who d ta ts a n) fun _ => I := by
  refine .last ?_
  unfold repaid Repay.emit ICallbacks.onMorphoRepay safeTransferFrom
  tx_vc
  all_goals first
    | exact fun _ i => i
    | refine ends_changed closed j i named is fun ap => ?_
      tx_given ap
      refine .repaid ?_ ?_ ?_ <;> dsimp only <;> tx_sums
theorem liquidated_does (called : Prelude.selector cd.toCall = 0xd8eabcb8) {d : CallBytes} {ta ts a n : U256}
    (owes : Apart (marketOf cd) (seatOf cd who.val) → b.borrowShares ≠ 0)
    (ea : Apart (marketOf cd) (seatOf cd who.val) → ta.val = b.borrowAssets)
    (es : Apart (marketOf cd) (seatOf cd who.val) → ts.val = b.borrowTotal) :
    Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b)
      (liquidated ⟨marketOf cd⟩ ⟨seatOf cd who.val⟩ (wordOf cd) (paramsOf cd) who d ta ts a n) fun _ => I := by
  refine .last ?_
  unfold liquidated writeOff Liquidate.emit ICallbacks.onMorphoLiquidate safeTransfer safeTransferFrom
  tx_vc
  all_goals first
    | exact fun _ i => i
    | refine ends_changed closed j i named is fun ap => ?_
      tx_given ap
      refine .liquidated called owes ?_ ?_ ?_ ?_ <;> dsimp only <;> (try simp only [zero_val]) <;> tx_sums
end

/-! The methods, from their first step. -/

/-- Before anything is written the state is the one that the call found. -/
private theorem Does.first {α : Type} {x : Tx α} (h : ∀ s, I s → Does I cd (· = s) x fun _ => I) :
    Does I cd I x fun _ => I := .enter h fun _ _ => rfl
include closed low in
/-- Interest, and the books after it. -/
private theorem Does.interest {β : Type} {f : Unit → Tx β} {T : β → Own → Prop} {seen : Own} (j : I seen)
    (who : Address)
    (h : ∀ s b, I s → bookOf s (marketOf cd) (seatOf cd who.val) = b →
      Does I cd (Booked s (marketOf cd) (seatOf cd who.val) b) (f ()) T) :
    Does I cd (· = seen) (accrue (paramsOf cd) (wordOf cd) ⟨marketOf cd⟩ >>= f) T :=
  .bind ((accrue_does closed low).weaken fun _ e => e ▸ j) fun _ => Does.follow (fun _ => who) h

section
variable {who : Address} (named : accountOf cd = some who)
include closed low named

theorem supply_does {d : CallBytes} {a n : U256} : Does I cd I (supply (paramsOf cd) a n who d) fun _ => I := by
  refine Does.first fun seen j => ?_
  unfold supply
  tx_vc [Does.interest closed low j who fun _ _ i is => ?_,
    supplied_does closed j i named is ?_ ?_]
  all_goals
    intro ap
    tx_given ap
    omega
theorem withdraw_does {to : Address} {a n : U256} : Does I cd I (withdraw (paramsOf cd) a n who to) fun _ => I := by
  refine Does.first fun seen j => ?_
  unfold withdraw
  tx_vc [Does.sender ?_, Does.trusts fun may => ?_, Does.interest closed low j who fun _ _ i is => ?_,
    withdrawn_does closed j i named is may ?_ ?_]
  all_goals
    intro ap
    tx_given ap
    omega
theorem borrow_does {to : Address} {a n : U256} : Does I cd I (borrow (paramsOf cd) a n who to) fun _ => I := by
  refine Does.first fun seen j => ?_
  unfold borrow
  tx_vc [Does.sender ?_, Does.trusts fun may => ?_, Does.interest closed low j who fun _ _ i is => ?_,
    borrowed_does closed j i named is may ?_]
  all_goals
    intro ap
    tx_given ap
    omega
theorem repay_does {d : CallBytes} {a n : U256} : Does I cd I (repay (paramsOf cd) a n who d) fun _ => I := by
  refine Does.first fun seen j => ?_
  unfold repay
  tx_vc [Does.interest closed low j who fun _ _ i is => ?_,
    repaid_does closed j i named is ?_ ?_]
  all_goals
    intro ap
    tx_given ap
    omega
theorem liquidate_does (called : Prelude.selector cd.toCall = 0xd8eabcb8) {d : CallBytes} {a n : U256} :
    Does I cd I (liquidate (paramsOf cd) who a n d) fun _ => I := by
  refine Does.first fun seen j => ?_
  unfold liquidate
  tx_vc [Does.interest closed low j who fun _ _ i is => ?_, Does.unhealthy fun _ => ?_,
    liquidated_does closed j i named is called ?_ ?_ ?_]
  all_goals
    intro ap
    tx_given ap
    omega
omit low in
theorem supplyCollateral_does {d : CallBytes} {a : U256} :
    Does I cd I (supplyCollateral (paramsOf cd) a who d) fun _ => I := by
  refine .last (Does.follow (fun _ => who) fun s b i is => ?_)
  unfold supplyCollateral SupplyCollateral.emit ICallbacks.onMorphoSupplyCollateral safeTransferFrom
  tx_vc
  all_goals first
    | exact fun _ i => i
    | refine ends_changed closed i i named is fun ap => ?_
      tx_given ap
      refine .pledged ?_ rfl <;> dsimp only <;> tx_sums
theorem withdrawCollateral_does {to : Address} {a : U256} :
    Does I cd I (withdrawCollateral (paramsOf cd) a who to) fun _ => I := by
  refine .last (Does.first fun seen j => ?_)
  unfold withdrawCollateral requireHealthy WithdrawCollateral.emit safeTransfer
  tx_vc [Does.sender ?_, Does.trusts fun may => ?_, Does.interest closed low j who fun _ _ i is => ?_]
  all_goals first
    | exact fun _ i => i
    | exact ends_changed closed j i named is fun _ => .released may rfl
end

include closed low in
theorem accrueInterest_does : Does I cd I (accrueInterest (paramsOf cd)) fun _ => I := by
  unfold accrueInterest
  tx_vc [accrue_does closed low]

include closed low in
theorem setFee_does {fee : U256} : Does I cd I (setFee (paramsOf cd) fee) fun _ => I := by
  refine .last ?_
  unfold setFee SetFee.emit
  tx_vc [Does.reqLe fun small => ?_, Does.bind (accrue_does closed low) fun _ => Does.first fun s i => ?_]
  let After (t : Own) : Prop := (∀ k, k ≠ wadd (marketOf cd) 2 → t.slot k = s.slot k) ∧ feeOf t (marketOf cd) = fee.val
  refine .assoc (.req fun fits => .pack (P' := After) (fun t e => ?_) (.log (P' := After) (fun _ _ h => h)
    (.done fun t h => closed s s t i i (.priced h.1 (h.2 ▸ small)))))
  subst e
  refine ⟨fun k ne => slot_other ne,?_⟩
  unfold feeOf
  simp only [show fee.val ≤ 340282366920938463463374607431768211455 from of_decide_eq_true fits, tx_storage, tx_frame]

include closed in
theorem flashLoan_does {token : Address} {a : U256} {d : CallBytes} : Does I cd I (flashLoan token a d) fun _ => I :=
    by
  refine .last ?_
  unfold flashLoan FlashLoan.emit ICallbacks.onMorphoFlashLoan safeTransfer safeTransferFrom
  tx_vc [Does.log (fun _ _ i => closed.quiet i rfl) ?_]
  all_goals exact fun _ i => i

include closed in
theorem createMarket_does : Does I cd I (createMarket (paramsOf cd)) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold createMarket IIrm.borrowRate CreateMarket.emit Params.loanToken.setAt Params.collateralToken.setAt
    Params.oracle.setAt Params.irm.setAt Params.lltv.setAt
  dsimp only [tx_field]
  have ends : ∀ t, Made cd s t → I t := fun t h => closed s s t i i (.created h.rest h.same)
  have start {β : Type} {f : Unit → Tx β} {T : β → Own → Prop} {v : U256} (g : Does I cd (Made cd s) (f ()) T) :
      Does I cd (· = s) (Market.lastUpdate.setAt ⟨marketOf cd⟩ v >>= f) T := by
    refine .assoc (.req fun fits => .pack (fun t e => ?_) g)
    subst e
    refine ⟨fun k ne _ => slot_other ne,fun _ => ?_⟩
    unfold feeOf
    simp only [show v.val ≤ 340282366920938463463374607431768211455 from of_decide_eq_true fits, tx_storage, tx_frame]
  tx_vc [start ?_, Does.write (fun _ h => h.first _) ?_, Does.write (fun _ h => h.next _ _
      (by decide)) ?_,
    Does.log (fun _ l h => h.logged l) ?_]
  all_goals first
    | exact fun _ i => i
    | exact ends

/-! One write each. -/

include closed in
theorem setOwner_does {o : Address} : Does I cd I (setOwner o) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold setOwner SetOwner.emit Morpho.owner.set
  refine .assoc (.learn (φ := fun _ => Address.ofWord cd.sender = ownerOf s) ?_ fun _ auth =>
    .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.write
    (P' := fun t => t.slot = (s.sstore 0 o.val).slot) (fun _ e => e ▸ rfl) (Does.noted' (.done ?_))))))
  · intro t ht
    subst t
    have first : onlyOwner cd s =
        (Core.req (decide (Address.ofWord cd.sender = ownerOf s)) (stringPayload "not owner") : Tx Unit) cd s := rfl
    rw [first]
    by_cases h : Address.ofWord cd.sender = ownerOf s
    · exact .inl ⟨(),h,by rw [decide_eq_true h]; unfold Core.req; rfl⟩
    · exact .inr (.inl ⟨stringPayload "not owner",by rw [decide_eq_false h]; unfold Core.req; rfl⟩)
  exact fun t e => closed s s t i i (.owner o auth e)
include closed in
theorem setFeeRecipient_does (called : Prelude.selector cd.toCall = 0xe74b981b) :
    Does I cd I (setFeeRecipient (Address.ofWord (cd.toCall 4))) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold setFeeRecipient SetFeeRecipient.emit Morpho.feeRecipient.set
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.write
    (P' := fun t => t.slot = (s.sstore 1 (Address.ofWord (cd.toCall 4)).val).slot) (fun _ e => e ▸ rfl)
    (Does.noted' (.done ?_))))))
  exact fun t e => closed s s t i i (.recipient called e)
include closed in
theorem enableIrm_does : Does I cd I (enableIrm (Address.ofWord (cd.toCall 4))) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold enableIrm EnableIrm.emit Morpho.isIrmEnabled.set
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.assoc ?_))))
  refine .look (v := hashPair cd (Address.ofWord (cd.toCall 4)).val 4) (fun _ => rfl)
    (.write (P' := fun t => t.slot = (s.sstore (hashPair cd (Address.ofWord (cd.toCall 4)).val 4) 1).slot)
      (fun _ e => e ▸ rfl) (Does.noted' (.done ?_)))
  exact fun t e => closed s s t i i (.model e)
include closed in
theorem enableLltv_does : Does I cd I (enableLltv (Word256.read cd.toCall 4)) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold enableLltv EnableLltv.emit Morpho.isLltvEnabled.set
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.req fun small =>
      .assoc (.assoc ?_)))))
  refine .look (v := hashPair cd (cd.toCall 4) 5) (fun _ => rfl)
    (.write (P' := fun t => t.slot = (s.sstore (hashPair cd (cd.toCall 4) 5) 1).slot) (fun _ e => e ▸ rfl)
        (Does.noted' (.done ?_)))
  exact fun t e => closed s s t i i (.ratio (of_decide_eq_true small) e)
include closed in
theorem setAuthorization_does {on : Bool} :
    Does I cd I (setAuthorization (Address.ofWord (cd.toCall 4)) on) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold setAuthorization SetAuthorization.emit Morpho.isAuthorized.set
  refine .assoc (.sender ?_)
  dsimp only
  refine .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.assoc ?_)))
  refine .look (v := allowedAt cd (Address.ofWord cd.sender).val (Address.ofWord (cd.toCall 4)).val) (fun _ => rfl)
    (.write (P' := fun t => t.slot = (s.sstore (allowedAt cd (Address.ofWord cd.sender).val
      (Address.ofWord (cd.toCall 4)).val) (boolWord on)).slot) (fun _ e => e ▸ rfl) (Does.noted' (.done ?_)))
  exact fun t e => closed s s t i i (.allowed on e)

include closed in
theorem setAuthorizationWithSig_does {g : Signature} (gv : g.v.val = cd.toCall 164) (gr : g.r.val = cd.toCall 196)
    (gs : g.s.val = cd.toCall 228) : Does I cd I (setAuthorizationWithSig (authorizationOf cd) g) fun _ => I := by
  refine .last (Does.first fun s i => ?_)
  unfold setAuthorizationWithSig IncrementNonce.emit SetAuthorization.emit Morpho.nonce.get Morpho.nonce.set
    Morpho.isAuthorized.set
  dsimp only [tx_field]
  refine .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.find
    (φ := fun used : U256 => s.slot (nonceAt cd (Address.ofWord (cd.toCall 4)).val) % W = used.val)
    (fun t eq => by subst t; exact ⟨⟨_,Nat.mod_lt _ (by decide)⟩,rfl,rfl⟩) fun used atNonce => ?_)))
  refine .assoc (.yields Yields.add fun next more => .assoc (.req fun _ => .assoc (.assoc ?_)))
  refine .look (v := nonceAt cd (Address.ofWord (cd.toCall 4)).val) (fun _ => rfl)
    (.write (P' := fun t => t.slot = (s.sstore (nonceAt cd (Address.ofWord (cd.toCall 4)).val) next.val).slot)
      (fun _ e => e ▸ rfl) ?_)
  refine .assoc (.hash (.assoc (.look (v := ⟨(separatorOf cd).val,(separatorOf cd).bound⟩) (fun _ => rfl) (.assoc
      (.hash (.assoc ?_))))))
  refine .learn (φ := fun w => precompileWord cd.toCall .ecRecover ([signedAs cd (separatorOf cd)
      (authorizationOf cd),
      cd.toCall 164,cd.toCall 196,cd.toCall 228].flatMap wordBytes) = some w) (fun t _ => ?_) fun w is => ?_
  · unfold Tx.recover
    rw [gv, gr, gs]
    split
    · exact .inr (.inl ⟨_,rfl⟩)
    · rename_i w e; exact .inl ⟨w,e,rfl⟩
  refine .assoc (.req fun ok => ?_)
  have ok : Signed cd := by
    rw [Bool.and_eq_true] at ok
    unfold Signed
    rw [is, ← of_decide_eq_true ok.2]
  refine .assoc (.sender (.assoc (Does.noted' (.assoc (.assoc ?_)))))
  refine .look (v := allowedAt cd (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val) (fun _ =>
      rfl)
    (.write (P' := fun t => t.slot = ((s.sstore (nonceAt cd (Address.ofWord (cd.toCall 4)).val) next.val).sstore
      (allowedAt cd (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val)
        (boolWord (authorizationOf cd).isAuthorized)).slot) (fun _ e => slot_sstore e _ _) (Does.noted' (.done ?_)))
  refine fun t e => closed s s t i i (.signed ok next.val _ ?_ e)
  rw [atNonce,Nat.mod_eq_of_lt (show next.val < W from next.bound)]
  omega

/-! Every method, with its arguments read off the calldata. -/

private theorem market_rest {n : Nat} {ps : List ABI.AbiParam}
    {xs : ABI.ParamsType (.address :: .address :: .address :: .address :: .uint256 :: ps)}
    (h : ABI.Decodes cd.toCall n (.address :: .address :: .address :: .address :: .uint256 :: ps) 0 xs) :
    ABI.Decodes cd.toCall n ps 5 xs.2.2.2.2.2 :=
  h.address_eq.2.address_eq.2.address_eq.2.address_eq.2.word_eq.2

/-- One call of any method keeps an invariant that every `Effect` keeps, if
    those who are called in the middle of it do. -/
theorem call_effects (closed : Closed I cd) (low : Low I cd) {s : Own} (i : I s) :
    Run.wp (Preserves I) (dispatch cd s) (Leaves I) := by
  have to {who x : Address} (e : x = who) (h : accountOf cd = some who) : accountOf cd = some x := e ▸ h
  tx_methods raw using (Run.wp _ · _)
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((supply _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (supply_does closed low (to (market_rest dec).word_eq.2.word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).run i
  · change Run.wp _ ((withdraw _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (withdraw_does closed low (to (market_rest dec).word_eq.2.word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).run i
  · change Run.wp _ ((borrow _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (borrow_does closed low (to (market_rest dec).word_eq.2.word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).run i
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((repay _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (repay_does closed low (to (market_rest dec).word_eq.2.word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).run i
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((External.quiet (supplyCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact (supplyCollateral_does closed (to (market_rest dec).word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).quiet i
  · change Run.wp _ ((External.quiet (withdrawCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact (withdrawCollateral_does closed low (to (market_rest dec).word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).quiet i
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((liquidate _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (liquidate_does closed low (to (market_rest dec).address_eq.1
      (by unfold accountOf; rw [sel]; rfl)) sel).run i
  · exact Run.wp_of_list trivial ((flashLoan_does closed).quiet i)
  · change Run.wp _ ((External.quiet (accrueInterest _)) cd s) _
    rw [market_args dec]
    exact (accrueInterest_does closed low).quiet i
  · change Run.wp _ ((External.quiet (createMarket _)) cd s) _
    rw [market_args dec]
    exact (createMarket_does closed).quiet i
  · change Run.wp _ ((External.quiet (setFee _ _)) cd s) _
    rw [market_args dec]
    exact (setFee_does closed low).quiet i
  · change Run.wp _ ((External.quiet (setAuthorization _ _)) cd s) _
    rw [← one_address dec]
    exact (setAuthorization_does closed).quiet i
  · obtain ⟨e0,h⟩ := dec.address_eq
    obtain ⟨e1,h⟩ := h.address_eq
    obtain ⟨e2,h⟩ := h.flag_eq
    obtain ⟨e3,h⟩ := h.word_eq
    obtain ⟨e4,h⟩ := h.word_eq
    obtain ⟨e5,lt,h⟩ := h.field_eq
    obtain ⟨e6,h⟩ := h.digest_eq
    obtain ⟨e7,_⟩ := h.digest_eq
    change Run.wp _ ((External.quiet (setAuthorizationWithSig
        ⟨xs.1,xs.2.1,xs.2.2.1,xs.2.2.2.1,xs.2.2.2.2.1⟩ _)) cd s) _
    rw [e0, e1, e2, e3, e4]
    refine (setAuthorizationWithSig_does closed ?_ ?_ ?_).quiet i
    · exact (congrArg (·.val) e5).trans (Nat.mod_eq_of_lt lt)
    · exact congrArg Word256.val e6
    · exact congrArg Word256.val e7
  · exact (setOwner_does closed).quiet i
  · change Run.wp _ ((External.quiet (enableIrm _)) cd s) _
    rw [← one_address dec]
    exact (enableIrm_does closed).quiet i
  · change Run.wp _ ((External.quiet (enableLltv _)) cd s) _
    rw [dec.word_eq.1]
    exact (enableLltv_does closed).quiet i
  · change Run.wp _ ((External.quiet (setFeeRecipient _)) cd s) _
    rw [← one_address dec]
    exact (setFeeRecipient_does closed sel).quiet i
  all_goals
    try dsimp only [External.method, External.run]
    exact Does.reads i
end Walk

/-! ### Invariants of a market and of its accounts

Each is an `I` for `call_effects`. The accounts are a finite list, which has to
hold those that the calls name on the watched market and the fee recipients:
a sum over all 2^160 addresses would need all their slots to differ. -/

private theorem cut_address (n : Nat) : Address.ofWord (n % 2^160) = Address.ofWord n := by
  have := address_same (Address.ofWord n)
  rwa [address_word] at this

namespace Site
/-- No two of the watched slots are the same, and the owner is in none. -/
structure Disjoint (w : Site) : Prop where
  market : w.market < W ∧ ∀ i, i < 3 → wadd w.market i ≠ 1
  seats : ∀ a ∈ w.accounts, w.seat a < W
  extra : ∀ q ∈ w.extra, q < W ∧ q ≠ 1 ∧ ∀ i, i < 3 → q ≠ wadd w.market i
  accounts : ApartOn w.seat 2 w.accounts (1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra)
  owner : ¬ w.Slot 0

/-- The old field-by-field facts follow from one finite footprint. -/
theorem disjoint {w : Site} (h : SlotsApart w.spans) : w.Disjoint := by
  obtain ⟨zero,h⟩ := List.pairwise_cons.mp h
  obtain ⟨one,h⟩ := List.pairwise_cons.mp h
  obtain ⟨market,h⟩ := List.pairwise_cons.mp h
  obtain ⟨accounts,_,other⟩ := List.pairwise_append.mp h
  have zm := zero ⟨w.market,3⟩ (by simp)
  have om := one ⟨w.market,3⟩ (by simp)
  have ze (q) (mem : q ∈ w.extra) := zero ⟨q,1⟩ (by simp [mem])
  have oe (q) (mem : q ∈ w.extra) := one ⟨q,1⟩ (by simp [mem])
  have me (q) (mem : q ∈ w.extra) := market ⟨q,1⟩ (by simp [mem])
  have seat (a) (mem : a ∈ w.accounts) :
      (⟨w.seat a,2⟩ : Span) ∈ (w.accounts.map fun x => (⟨w.seat x,2⟩ : Span)) :=
    List.mem_map_of_mem mem
  have home (a) (mem : a ∈ w.accounts) (i) (hi : i < 2) : wadd (w.seat a) i ≠ 0 :=
    (zero _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (seat a mem)))) 0
      (Nat.zero_lt_succ _) i hi).symm
  refine ⟨⟨w.market_lt,fun i hi => (om 0 (Nat.zero_lt_succ _) i hi).symm⟩,w.seat_lt,?_,⟨List.pairwise_map.mp accounts,?_⟩,?_⟩
  · intro q mem
    have e := first_slot (w.extra_lt q mem)
    exact ⟨w.extra_lt q mem, e ▸ (oe q mem 0 (Nat.zero_lt_succ _) 0 (Nat.zero_lt_succ _)).symm,
      fun i hi => e ▸ ((me q mem).symm 0 (Nat.zero_lt_succ _) i hi)⟩
  · intro a mem i hi bad
    have listed := List.mem_append_left (w.extra.map fun q => (⟨q,1⟩ : Span)) (seat a mem)
    have far := (market _ listed).symm i hi
    simp only [List.mem_cons] at bad
    rcases bad with eq | eq | eq | eq | eq
    · exact (one _ (List.mem_cons_of_mem _ listed) 0 (Nat.zero_lt_succ _) i hi).symm eq
    · exact far 0 (Nat.zero_lt_succ _) (eq.trans (first_slot w.market_lt).symm)
    · exact far 1 (by change 1 < 3; decide) eq
    · exact far 2 (Nat.lt_succ_self _) eq
    · exact other _ (seat a mem) _ (List.mem_map_of_mem eq) i hi 0 (Nat.zero_lt_succ _) (first_slot (w.extra_lt _ eq)).symm
  · rintro (fixed | ⟨a,mem,e | e⟩)
    · simp only [List.mem_cons] at fixed
      rcases fixed with e | e | e | e | e
      · exact absurd e (by decide)
      · exact zm 0 (Nat.zero_lt_succ _) 0 (Nat.zero_lt_succ _) (e.trans (first_slot w.market_lt).symm)
      · exact zm 0 (Nat.zero_lt_succ _) 1 (by change 1 < 3; decide) e
      · exact zm 0 (Nat.zero_lt_succ _) 2 (Nat.lt_succ_self _) e
      · exact ze 0 e 0 (Nat.zero_lt_succ _) 0 (Nat.zero_lt_succ _) rfl
    · exact home a mem 0 (by decide) ((first_slot (w.seat_lt a mem)).trans e.symm)
    · exact home a mem 1 (by decide) e.symm

variable {w : Site} {s t : Own}

theorem Slot.fixed {k : Nat} (h : k ∈ 1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra) : w.Slot k :=
    .inl h

/-- The words read the same where the watched slots do. -/
theorem still_but (ap : SlotsApart w.spans) (same : ∀ k, w.Slot k → k ≠ 1 → t.slot k % W = s.slot k % W)
    (recipient : recipientOf t = recipientOf s ∨ (recipientOf t).val ∈ w.accounts) : w.Still s t := by
  have m0 := (Site.disjoint ap).market.2 0 (by decide)
  rw [first_slot (Site.disjoint ap).market.1] at m0
  refine ⟨recipient,fun q h => same q (.inl ?_) ((Site.disjoint ap).extra q h).2.1,fun a h => ?_,⟨?_,?_⟩,⟨?_,?_⟩,.inl ?_⟩
  · simp [h]
  · have g0 := (Site.disjoint ap).accounts.rest _ h 0 (by decide)
    have g1 := (Site.disjoint ap).accounts.rest _ h 1 (by decide)
    rw [first_slot ((Site.disjoint ap).seats a h)] at g0
    simp only [List.mem_cons, not_or] at g0 g1
    unfold words supplyShares borrowShares collateral
    rw [same (Position.supplyShares (w.seat a)) (.inr ⟨a,h,.inl rfl⟩) g0.1,
      same (Position.borrowShares (w.seat a)) (.inr ⟨a,h,.inr rfl⟩) g1.1]
  · unfold supplyTotal; rw [same (Market.totalSupplyShares w.market) (.inl (by simp [Market.totalSupplyShares])) m0]
  · unfold borrowTotal
    rw [same (Market.totalBorrowShares w.market) (.inl (by simp [Market.totalBorrowShares])) ((Site.disjoint ap).market.2 1
        (by decide))]
  · unfold supplyAssets; rw [same (Market.totalSupplyAssets w.market) (.inl (by simp [Market.totalSupplyAssets])) m0]
  · unfold borrowAssets
    rw [same (Market.totalBorrowAssets w.market) (.inl (by simp [Market.totalBorrowAssets])) ((Site.disjoint ap).market.2 1
        (by decide))]
  · unfold feeOf; rw [same (Market.fee w.market) (.inl (by simp [Market.fee])) ((Site.disjoint ap).market.2 2 (by decide))]
theorem still (ap : SlotsApart w.spans) (same : ∀ k, w.Slot k → t.slot k % W = s.slot k % W) : w.Still s t :=
  still_but ap (fun k h _ => same k h) (.inl (by unfold recipientOf; rw [same 1 (.inl List.mem_cons_self)]))
end Site

namespace Site
variable {w : Site} {s t : Own} {cd : TxCall}

/-- The invariant of a site needs two things: that it reads the watched words
    alone, and that one step of interest or of a method keeps it. -/
theorem closed (ap : SlotsApart w.spans) (c : w.Meets cd) {I : Own → Prop} (listed : ∀ s, I s → (recipientOf s).val ∈ w.accounts)
    (still : ∀ s t, I s → w.Still s t → I t)
    (moved : ∀ seen s t who, I seen → I s → w.Moved who s t →
      Accrued (bookOf s w.market (w.seat who.val)) (bookOf t w.market (w.seat who.val)) ∨ accountOf cd = some who ∧
        Change cd seen who (bookOf s w.market (w.seat who.val)) (bookOf t w.market (w.seat who.val)) → I t) :
    Closed I cd ∧ Low I cd := by
  -- A write of one slot that is not watched.
  have off {s t : Own} {k v : Nat} (free : ¬ w.Slot k) (is : t.slot = (s.sstore k v).slot) : w.Still s t :=
    Site.still ap fun x h => by rw [is, slot_other (q := k) fun e => free (e ▸ h)]
  have one : w.Slot 1 := .inl List.mem_cons_self
  have seat0 {a : Nat} (h : a ∈ w.accounts) : wadd (w.seat a) 0 = w.seat a := first_slot ((Site.disjoint ap).seats a h)
  -- A step on the market that the call names.
  have step {seen s t : Own} {who : Address} (j : I seen) (i : I s)
      (named : who.val ∈ w.accounts ∨ accountOf cd = some who)
      (rest : Elsewhere (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) who.val) s t)
      (change : MorphoSpec.Apart (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd
          (paramsOf cd)) who.val) →
        let b := bookOf s (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) who.val)
        let b' := bookOf t (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) who.val)
        Accrued b b' ∨ accountOf cd = some who ∧ Change cd seen who b b') : I t := by
    rcases c.market with ⟨em,eq,on⟩ | ⟨fm,fq⟩
    · have mem : who.val ∈ w.accounts := named.elim (fun h => h) (on who)
      rw [em, eq _ mem] at rest change
      have far (i : Nat) (lt : i < 2) := (Site.disjoint ap).accounts.rest _ mem i lt
      have f0 := far 0 (by decide)
      have f1 := far 1 (by decide)
      rw [seat0 mem] at f0
      simp only [List.mem_cons, not_or] at f0 f1
      have q01 : w.seat who.val ≠ wadd (w.seat who.val) 1 := (second ((Site.disjoint ap).seats _ mem)).1
      have m := second (Site.disjoint ap).market.1
      refine moved seen s t who j i ⟨mem,?_,fun q h => ?_,fun a h ne => ?_⟩ (change ?_)
      · have m0 := (Site.disjoint ap).market.2 0 (by decide)
        rw [first_slot (Site.disjoint ap).market.1] at m0
        unfold recipientOf
        rw [rest 1 m0.symm ((Site.disjoint ap).market.2 1 (by decide)).symm ((Site.disjoint ap).market.2 2 (by decide)).symm (Ne.symm f0.1)
            (Ne.symm f1.1)]
      · have m0 := ((Site.disjoint ap).extra q h).2.2 0 (by decide)
        rw [first_slot (Site.disjoint ap).market.1] at m0
        rw [rest q m0 (((Site.disjoint ap).extra q h).2.2 1 (by decide)) (((Site.disjoint ap).extra q h).2.2 2 (by decide))
          (fun e => f0.2.2.2.2 (e ▸ h)) (fun e => f1.2.2.2.2 (e ▸ h))]
      · have g0 := (Site.disjoint ap).accounts.rest _ h 0 (by decide)
        have g1 := (Site.disjoint ap).accounts.rest _ h 1 (by decide)
        have n (i j : Nat) (hi : i < 2) (hj : j < 2) := (Site.disjoint ap).accounts.ne h mem ne hi hj
        have n00 := n 0 0 (by decide) (by decide)
        have n01 := n 0 1 (by decide) (by decide)
        have n10 := n 1 0 (by decide) (by decide)
        rw [seat0 h] at g0 n00 n01
        rw [seat0 mem] at n00 n10
        simp only [List.mem_cons, not_or] at g0 g1
        unfold words supplyShares borrowShares collateral
        rw [show t.slot (Position.supplyShares (w.seat a)) = s.slot (Position.supplyShares (w.seat a)) from
            rest _ g0.2.1 g0.2.2.1 g0.2.2.2.1 n00 n01,
          show t.slot (Position.borrowShares (w.seat a)) = s.slot (Position.borrowShares (w.seat a)) from
            rest _ g1.2.1 g1.2.2.1 g1.2.2.2.1 n10 (n 1 1 (by decide) (by decide))]
      · unfold MorphoSpec.Apart
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨⟨m.1,m.2.2.1,Ne.symm f0.2.1,Ne.symm f1.2.1⟩,⟨m.2.2.2,Ne.symm f0.2.2.1,Ne.symm f1.2.2.1⟩,
          ⟨Ne.symm f0.2.2.2.1,Ne.symm f1.2.2.2.1⟩,q01,nofun,List.Pairwise.nil⟩
    · have q := fq who named
      have q0 := q 0 (by decide)
      have m0 := fm 0 (by decide)
      rw [first_slot (position_lt ..)] at q0
      rw [first_slot (show marketAt cd (idOf cd (paramsOf cd)) < W from Nat.mod_lt _ (by decide))] at m0
      exact still s t i (Site.still ap fun k h => by
        rw [rest k (fun e => m0 (e ▸ h)) (fun e => fm 1 (by decide) (e ▸ h)) (fun e => fm 2 (by decide) (e ▸ h))
          (fun e => q0 (e ▸ h)) (fun e => q 1 (by decide) (e ▸ h))])
  -- The third slot of the watched market, or one that is not watched.
  have third {s t : Own} (rest : ∀ k, w.Slot k → k ≠ wadd (marketAt cd (idOf cd (paramsOf cd))) 2
      → t.slot k = s.slot k)
      (fee : feeOf t (marketAt cd (idOf cd (paramsOf cd))) = feeOf s (marketAt cd (idOf cd (paramsOf cd))) ∨
        feeOf t (marketAt cd (idOf cd (paramsOf cd))) ≤ MAX_FEE.val) : w.Still s t := by
    rcases c.market with ⟨em,_⟩ | ⟨fm,_⟩
    · rw [em] at rest fee
      have m := second (Site.disjoint ap).market.1
      have two {k : Nat} (h : w.Slot k) (ne : k ≠ wadd w.market 2) : t.slot k = s.slot k := rest k h ne
      refine ⟨.inl ?_,fun q h => ?_,fun a h => ?_,⟨?_,?_⟩,⟨?_,?_⟩,fee⟩
      · unfold recipientOf; rw [two one ((Site.disjoint ap).market.2 2 (by decide)).symm]
      · rw [two (.inl (by simp [h])) (((Site.disjoint ap).extra q h).2.2 2 (by decide))]
      · have g0 := (Site.disjoint ap).accounts.rest _ h 0 (by decide)
        have g1 := (Site.disjoint ap).accounts.rest _ h 1 (by decide)
        rw [seat0 h] at g0
        simp only [List.mem_cons, not_or] at g0 g1
        unfold words supplyShares borrowShares collateral
        rw [show t.slot (Position.supplyShares (w.seat a)) = s.slot (Position.supplyShares (w.seat a)) from
            two (.inr ⟨a,h,.inl rfl⟩) g0.2.2.2.1,
          show t.slot (Position.borrowShares (w.seat a)) = s.slot (Position.borrowShares (w.seat a)) from
            two (.inr ⟨a,h,.inr rfl⟩) g1.2.2.2.1]
      · unfold supplyTotal
        rw [show t.slot (Market.totalSupplyShares w.market) = s.slot (Market.totalSupplyShares w.market) from
          two (.inl (by simp [Market.totalSupplyShares])) m.2.2.1]
      · unfold borrowTotal
        rw [show t.slot (Market.totalBorrowShares w.market) = s.slot (Market.totalBorrowShares w.market) from
          two (.inl (by simp [Market.totalBorrowShares])) m.2.2.2]
      · unfold supplyAssets
        rw [show t.slot (Market.totalSupplyAssets w.market) = s.slot (Market.totalSupplyAssets w.market) from
          two (.inl (by simp [Market.totalSupplyAssets])) m.2.2.1]
      · unfold borrowAssets
        rw [show t.slot (Market.totalBorrowAssets w.market) = s.slot (Market.totalBorrowAssets w.market) from
          two (.inl (by simp [Market.totalBorrowAssets])) m.2.2.2]
    · exact Site.still ap fun k h => by rw [rest k h fun e => fm 2 (by decide) (e ▸ h)]
  refine ⟨fun seen s t j i e => ?_,fun k lt => ?_,fun s i k lt => ?_⟩
  · cases e with
    | accrued rest change => exact step i i (.inl (listed s i)) rest fun ap => .inl (change ap)
    | changed who named rest change => exact step j i (.inr named) rest fun ap => .inr ⟨named,change ap⟩
    | priced rest low => exact still s t i (third (fun k _ ne => rest k ne) (.inr low))
    | created rest same =>
      refine still s t i ?_
      have far {k : Nat} (h : w.Slot k) (i : Nat) (lt : i < 5) : k ≠ wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i :=
        fun e => c.params i lt (e ▸ h)
      rcases c.market with ⟨em,_⟩ | ⟨fm,_⟩
      · refine third (fun k h ne => rest k ne (far h)) (.inl (same (far ?_)))
        rw [em]; exact .inl (by simp)
      · exact Site.still ap fun k h => by rw [rest k (fun e => fm 2 (by decide) (e ▸ h)) (far h)]
    | owner new _ is => exact still s t i (off (Site.disjoint ap).owner is)
    | recipient called is =>
      refine still s t i (Site.still_but ap (fun k _ ne => by rw [is, slot_other ne]) (.inr ?_))
      have new : recipientOf t = Address.ofWord (cd.toCall 4) := by
        unfold recipientOf
        rw [is]
        simp only [tx_frame]
        exact cut_address _
      exact new ▸ c.recipient called
    | model is => exact still s t i (off c.irm is)
    | ratio low is => exact still s t i (off (c.lltv low) is)
    | allowed on is => exact still s t i (off c.own is)
    | signed ok next on _ is =>
      obtain ⟨n,a⟩ := c.signed ok
      exact still s t i (Site.still ap fun x h => by
        rw [is, slot_other fun e : x = allowedAt cd _ _ => a (e ▸ h), slot_other fun e : x = nonceAt cd _ => n
            (e ▸ h)])
  · rcases c.market with ⟨em,_⟩ | ⟨fm,_⟩
    · rw [em]; exact (Site.disjoint ap).market.2 k lt
    · exact fun e => fm k lt (e ▸ one)
  · rcases c.market with ⟨_,eq,_⟩ | ⟨_,fq⟩
    · rw [eq _ (listed s i)]
      exact fun e => (Site.disjoint ap).accounts.rest _ (listed s i) k lt (e ▸ List.mem_cons_self)
    · exact fun e => fq _ (.inl (listed s i)) k lt (e ▸ one)
end Site

/-! What each invariant says of the state. All of them know that the fee
    recipient is on the list. -/

namespace Site
variable {w : Site} {s t : Own} {cd : TxCall}

private theorem Still.listed (h : w.Still s t) (r : (recipientOf s).val ∈ w.accounts) :
    (recipientOf t).val ∈ w.accounts :=
  h.recipient.elim (fun e => e ▸ r) fun r => r

theorem books_still (h : w.Still s t) (i : Books w s) : Books w t :=
  ⟨h.listed i.recipient,i.supply.kept h.totals.1 fun a m => congrArg (·.1) (h.words a m),
    i.borrow.kept h.totals.2 fun a m => congrArg (·.2.1) (h.words a m)⟩
theorem books_closed (ap : SlotsApart w.spans) (c : w.Meets cd) : Closed (Books w) cd ∧ Low (Books w) cd := by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => books_still h i) fun seen s t who j i m h => ?_
  have nodup := (Site.disjoint ap).accounts.distinct (by decide)
  suffices supplyTotal t w.market + supplyShares s (w.seat who.val) = supplyTotal s w.market + supplyShares t
      (w.seat who.val) ∧
      borrowTotal t w.market + borrowShares s (w.seat who.val) = borrowTotal s w.market + borrowShares t
          (w.seat who.val) from
    ⟨m.recipient ▸ i.recipient,i.supply.step nodup m.listed (fun a mem ne => congrArg (·.1)
        (m.others a mem ne)) this.1,
      i.borrow.step nodup m.listed (fun a mem ne => congrArg (·.2.1) (m.others a mem ne)) this.2⟩
  rcases h with ⟨_,x,y⟩ | ⟨_,h⟩
  · unfold bookOf at x y; dsimp only at x y; constructor <;> omega
  · cases h <;> rename_i x <;> unfold bookOf at * <;> simp only [Book.mk.injEq, and_true] at * <;> constructor
      <;> omega

theorem covered_still (h : w.Still s t) (i : Covered w s) : Covered w t :=
  ⟨h.listed i.recipient,by rw [h.assets.1, h.assets.2]; exact i.assets⟩
theorem covered_closed (ap : SlotsApart w.spans) (c : w.Meets cd) : Closed (Covered w) cd ∧ Low (Covered w) cd := by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => covered_still h i) fun seen s t who j i m h => ?_
  have le := i.assets
  suffices borrowAssets t w.market ≤ supplyAssets t w.market from ⟨m.recipient ▸ i.recipient,this⟩
  rcases h with ⟨x,_,_⟩ | ⟨_,h⟩
  · unfold bookOf at x; dsimp only at x; omega
  · cases h <;> unfold bookOf at * <;> simp only [Book.mk.injEq] at * <;> omega

theorem fair_still (h : w.Still s t) (i : Fair w s) : Fair w t :=
  ⟨h.listed i.recipient,h.fee.elim (fun e => e ▸ i.fee) fun le => le⟩
theorem fair_closed (ap : SlotsApart w.spans) (c : w.Meets cd) : Closed (Fair w) cd ∧ Low (Fair w) cd := by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => fair_still h i) fun seen s t who j i m h => ?_
  suffices feeOf t w.market = feeOf s w.market from ⟨m.recipient ▸ i.recipient,this ▸ i.fee⟩
  rcases h with ⟨_,_,y⟩ | ⟨_,h⟩
  · unfold bookOf at y; dsimp only at y; omega
  · cases h <;> rename_i x <;> unfold bookOf at * <;> simp only [Book.mk.injEq, and_true] at * <;> omega

theorem stays_still {q v : Nat} (mem : q ∈ w.extra) (h : w.Still s t) (i : Stays w q v s) : Stays w q v t :=
  ⟨h.listed i.recipient,(h.extra q mem).trans i.word⟩
theorem stays_closed (ap : SlotsApart w.spans) (c : w.Meets cd) {q v : Nat} (mem : q ∈ w.extra) :
    Closed (Stays w q v) cd ∧ Low (Stays w q v) cd :=
  closed ap c (fun _ i => i.recipient) (fun _ _ i h => stays_still mem h i) fun _ _ _ _ _ i m _ =>
    ⟨m.recipient ▸ i.recipient,(m.extra q mem).trans i.word⟩

variable {who : Address} {K : Nat → Nat → Nat → Prop}
theorem holds_still (mem : who.val ∈ w.accounts) (h : w.Still s t) (i : Holds w who K s) : Holds w who K t := by
  have e := h.words _ mem
  unfold words at e
  simp only [Prod.mk.injEq] at e
  exact ⟨h.listed i.recipient,fun q m => h.extra q m ▸ i.flags q m,by rw [e.1, e.2.1, e.2.2]; exact i.words⟩
/-- What strangers do to an account: it has no less supplied, owes no more and
    has no less collateral, unless it is liquidated. -/
theorem holds_closed (ap : SlotsApart w.spans) (c : w.Meets cd) (mem : who.val ∈ w.accounts) (stranger : Stranger w who cd)
    (better : ∀ {a b c a' b' c'}, K a b c → a ≤ a' → b' ≤ b → c ≤ c' → K a' b' c')
    (liquidated : Prelude.selector cd.toCall = 0xd8eabcb8 → accountOf cd = some who →
      ∀ {a b c b' c'}, K a b c → b ≠ 0 → b' ≤ b → K a b' c') : Closed (Holds w who K) cd ∧ Low (Holds w who K) cd :=
          by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => holds_still mem h i) fun seen s t x j i m h => ?_
  refine ⟨m.recipient ▸ i.recipient,fun q h => m.extra q h ▸ i.flags q h,?_⟩
  by_cases e : who.val = x.val
  · have e : who = x := by cases who; cases x; cases e; rfl
    subst e
    have no : ¬ Trusted cd seen who := fun h => h.elim stranger.1 (j.flags _ stranger.2)
    have k := i.words
    rcases h with ⟨_,x,y⟩ | ⟨named,h⟩
    · unfold bookOf at x y; dsimp only at x y
      exact better k x.2 (Nat.le_of_eq y.2.2.1) (Nat.le_of_eq y.2.2.2.symm)
    · cases h with
      | supplied more _ same => exact better k more.2 (Nat.le_of_eq same.2.2.2.1) (Nat.le_of_eq same.2.2.2.2.symm)
      | withdrawn may => exact absurd may no
      | borrowed may => exact absurd may no
      | repaid less _ same => exact better k (Nat.le_of_eq same.2.2.2.1.symm) less.2 (Nat.le_of_eq same.2.2.2.2.symm)
      | pledged more same =>
        unfold bookOf at more same
        simp only [Book.mk.injEq, and_true] at more same
        exact better k (Nat.le_of_eq same.2.2.2.2.2.2.1) (Nat.le_of_eq same.2.2.2.2.2.2.2.symm) more
      | released may => exact absurd may no
      | liquidated called owes less _ _ same =>
        have := liquidated called named k owes less (c' := collateral t (w.seat who.val))
        rw [show supplyShares t (w.seat who.val) = supplyShares s (w.seat who.val) from same.2.2]
        exact this
  · have e := m.others _ mem e
    unfold words at e
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2.1, e.2.2]
    exact i.words
end Site

/-- Storage that reads the same. -/
theorem Site.still_same {w : Site} (ap : SlotsApart w.spans) {s t : Own} (same : Own.Same s t) : w.Still s t := by
  refine Site.still ap fun k h => same.slot k ?_
  rcases h with h | ⟨a,mem,rfl | rfl⟩
  · simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · decide
    · exact (Site.disjoint ap).market.1
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.mod_lt _ (by decide)
    · exact ((Site.disjoint ap).extra _ h).1
  · exact (Site.disjoint ap).seats a mem
  · exact Nat.mod_lt _ (by decide)

/-- An invariant that the steps of each picked call keep holds after every
    call and every call that its callees make meanwhile. -/
theorem every_call {w : Site} (ap : SlotsApart w.spans) {I : Own → Prop} (still : ∀ {s t}, w.Still s t → I s → I t)
    (ok : TxCall → Bool) (closed : ∀ cd, ok cd = true → Closed I cd ∧ Low I cd) (cd : TxCall) (s : Own)
    (c : Closed I cd ∧ Low I cd) (i : I s) : Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves I) := by
  refine Run.wp_reentered (fun same => still (Site.still_same ap same)) (fun cd s i => ?_)
    (call_effects c.1 c.2 i)
  unfold calls
  cases e : ok cd
  · trivial
  · exact call_effects (closed cd e).1 (closed cd e).2 i

/-- What holds however a call ends needs nothing of its callees. -/
private theorem wp_always {allowed : Allowed} {post : Resolved → Prop} (h : ∀ x, post x) : ∀ {r : Run}, r.wp allowed post
  | .ask .. => fun _ _ => wp_always h
  | .pure .. | .raw .. | .reverts _ | .halts | .destroys .. => h _

/-! ### The rules, for every call

Each is about a call of any method with any calldata, and about every call
that its callees make to Morpho meanwhile. The names are those of the rules
that Certora proves of the original. -/

section Rules
variable {w : Site} (ap : SlotsApart w.spans) (ok : TxCall → Bool) (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall)
  (s : Own) (c : w.Meets cd)
include ap meets c

/-- A flag of a limit that is off stays off if `Meets` has it apart from what a
    call with a limit below 100% writes, as it does for no such `L`. -/
private theorem limit_stays_off (listed : (recipientOf s).val ∈ w.accounts) {L : Nat} (at_ : hashPair cd L 5 ∈ w.extra)
    (off : s.slot (hashPair cd L 5) % W ≠ 1) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W ≠ 1) :=
  (every_call ap (Site.stays_still at_) ok (fun _ h => Site.stays_closed ap (meets _ h) at_) cd s
    (Site.stays_closed ap c at_) ⟨listed,rfl⟩).leaves fun _ h => h.word ▸ off

/-- A limit that is enabled is below 100%. Only where `L` is 100% or more is
    its slot watched: no call with a smaller limit writes it, as `Meets` has
    it, and `enableLltv` refuses `L`. -/
theorem Proof.lltvSmallerThanWad (listed : (recipientOf s).val ∈ w.accounts) {L : Nat}
    (at_ : WAD.val ≤ L → hashPair cd L 5 ∈ w.extra) (i : s.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) := by
  by_cases big : WAD.val ≤ L
  · exact (limit_stays_off ap ok meets cd s c listed (at_ big) fun on => absurd (i on) (Nat.not_lt_of_le big)).leaves
      fun _ off on => absurd on off
  · exact wp_always fun r => by cases r <;> first | trivial | exact fun _ => Nat.lt_of_not_le big

/-- Whom `who` authorizes changes only by its own call or its signature:
    `Meets` asks that no call sets this flag in either way. -/
theorem Proof.authorizationStays (listed : (recipientOf s).val ∈ w.accounts) {who by_ : Address}
    (at_ : allowedAt cd who.val by_.val ∈ w.extra) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => t.slot (allowedAt cd who.val by_.val) % W = s.slot (allowedAt cd who.val by_.val) % W) :=
  (every_call ap (Site.stays_still at_) ok (fun _ h => Site.stays_closed ap (meets _ h) at_) cd s
    (Site.stays_closed ap c at_) ⟨listed,rfl⟩).leaves fun _ h => h.word

section
variable {who : Address} (mem : who.val ∈ w.accounts) (strangers : ∀ cd, ok cd = true → Stranger w who cd)
  (stranger : Stranger w who cd) (listed : (recipientOf s).val ∈ w.accounts) (flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1)
include mem strangers stranger listed flags

/-- Strangers take no supply shares from an account. -/
theorem Proof.userCannotLoseSupplyShares : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => supplyShares s (w.seat who.val) ≤ supplyShares t (w.seat who.val)) := by
  have rule {cd} (c : w.Meets cd) (h : Stranger w who cd) :=
    Site.holds_closed (K := fun a _ _ => supplyShares s (w.seat who.val) ≤ a) ap c mem h
      (fun k a _ _ => Nat.le_trans k a) fun _ _ {_ _ _ _ _} k _ _ => k
  exact (every_call ap (Site.holds_still mem) ok (fun _ h => rule (meets _ h) (strangers _ h)) cd s (rule c stranger)
    ⟨listed,flags,Nat.le_refl _⟩).leaves fun _ h => h.words

/-- Nor do they make it owe more shares. Interest makes a share dearer. -/
theorem Proof.userCannotGainBorrowShares : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => borrowShares t (w.seat who.val) ≤ borrowShares s (w.seat who.val)) := by
  have rule {cd} (c : w.Meets cd) (h : Stranger w who cd) :=
    Site.holds_closed (K := fun _ b _ => b ≤ borrowShares s (w.seat who.val)) ap c mem h
      (fun k _ b _ => Nat.le_trans b k) fun _ _ {_ _ _ _ _} k _ b => Nat.le_trans b k
  exact (every_call ap (Site.holds_still mem) ok (fun _ h => rule (meets _ h) (strangers _ h)) cd s (rule c stranger)
    ⟨listed,flags,Nat.le_refl _⟩).leaves fun _ h => h.words

/-- Collateral goes only where the account is liquidated. -/
theorem Proof.userCannotLoseCollateral
    (spared : ∀ cd, ok cd = true → Prelude.selector cd.toCall = 0xd8eabcb8 → accountOf cd ≠ some who)
    (spares : Prelude.selector cd.toCall = 0xd8eabcb8 → accountOf cd ≠ some who) :
    Run.wp (Reentered (calls ok)) (dispatch cd s)
      (Leaves fun t => collateral s (w.seat who.val) ≤ collateral t (w.seat who.val)) := by
  have rule {cd} (c : w.Meets cd) (h : Stranger w who cd)
      (no : Prelude.selector cd.toCall = 0xd8eabcb8 → accountOf cd ≠ some who) :=
    Site.holds_closed (K := fun _ _ x => collateral s (w.seat who.val) ≤ x) ap c mem h
      (fun k _ _ x => Nat.le_trans k x) fun called named => absurd named (no called)
  exact (every_call ap (Site.holds_still mem) ok (fun _ h => rule (meets _ h) (strangers _ h) (spared _ h)) cd s
    (rule c stranger spares) ⟨listed,flags,Nat.le_refl _⟩).leaves fun _ h => h.words

/-- An account that owes nothing keeps its collateral, liquidations or not. -/
theorem Proof.userWithoutBorrowCannotLoseCollateral (none : borrowShares s (w.seat who.val) = 0) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => borrowShares t (w.seat who.val) = 0 ∧
      collateral s (w.seat who.val) ≤ collateral t (w.seat who.val)) := by
  have rule {cd} (c : w.Meets cd) (h : Stranger w who cd) :=
    Site.holds_closed (K := fun _ b x => b = 0 ∧ collateral s (w.seat who.val) ≤ x) ap c mem h
      (fun k _ b x => ⟨Nat.le_zero.mp (k.1 ▸ b),Nat.le_trans k.2 x⟩) fun _ _ {_ _ _ _ _} k owes _ => absurd k.1 owes
  exact (every_call ap (Site.holds_still mem) ok (fun _ h => rule (meets _ h) (strangers _ h)) cd s (rule c stranger)
    ⟨listed,flags,none,Nat.le_refl _⟩).leaves fun _ h => h.words
end
end Rules

/-- Before the first market is made, with the account 0, the first fee
    recipient, on the list. -/
theorem Proof.books_fresh {w : Site} (ap : SlotsApart w.spans) (zero : 0 ∈ w.accounts) (s : Own) (empty : ∀ q, q ≠ 0 → s.slot q = 0) :
    Books w s ∧ Fair w s ∧ Covered w s := by
  have none {k : Nat} (h : w.Slot k) : s.slot k = 0 := empty k fun e => (Site.disjoint ap).owner (e ▸ h)
  have to : (recipientOf s).val ∈ w.accounts := by
    unfold recipientOf; rw [empty 1 (by decide)]; exact zero
  refine ⟨⟨to,.empty ?_ fun a h => ?_,.empty ?_ fun a h => ?_⟩,⟨to,?_⟩,to,?_⟩
  · unfold supplyTotal
    rw [show s.slot (Market.totalSupplyShares w.market) = 0 from none (.inl (by simp
        [Market.totalSupplyShares]))]; rfl
  · unfold supplyShares; rw [show s.slot (Position.supplyShares (w.seat a)) = 0 from none (.inr ⟨a,h,.inl rfl⟩)]; rfl
  · unfold borrowTotal
    rw [show s.slot (Market.totalBorrowShares w.market) = 0 from none (.inl (by simp
        [Market.totalBorrowShares]))]; rfl
  · unfold borrowShares; rw [show s.slot (Position.borrowShares (w.seat a)) = 0 from none (.inr ⟨a,h,.inr rfl⟩)]; rfl
  · unfold feeOf
    rw [show s.slot (Market.fee w.market) = 0 from none (.inl (by simp [Market.fee]))]; exact Nat.zero_le _
  · unfold borrowAssets
    rw [show s.slot (Market.totalBorrowAssets w.market) = 0 from none (.inl (by simp
        [Market.totalBorrowAssets]))]; exact Nat.zero_le _

theorem Proof.books_created {w : Site} (ap : SlotsApart w.spans) (zero : 0 ∈ w.accounts) (allowed : Allowed) (image args : List Nat)
    (cd : TxCall) (s : Own) (empty : ∀ q, s.slot q = 0) :
    Run.wp allowed (create image args cd s) (Leaves fun t => Books w t ∧ Fair w t ∧ Covered w t) :=
  construct_leaves allowed image args cd s empty fun t none _ => books_fresh ap zero t none

/-- The constructor enables no limit. -/
theorem Proof.lltv_created (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own) (empty : ∀ q, s.slot q = 0)
    {L : Nat} (apart : hashPair cd L 5 ≠ 0) :
    Run.wp allowed (create image args cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :=
  construct_leaves allowed image args cd s empty fun t none _ on => by
    rw [none _ apart] at on; exact absurd on (by decide)

/-! ### For frames of EthLib

`tarn audit --ethlib --invariant Spec.MorphoSpec.solid_upheld` takes that
theorem to the deployed bytes in EthLib, where nothing is assumed of the callees
but that `Meets` holds of the messages that they send back to Morpho. -/

private instance : OnlyReads Tx.timestamp := by unfold Tx.timestamp; infer_instance
tx_derive Plain for dispatch

/-- No method makes a DELEGATECALL or a CALLCODE. -/
theorem dispatch_plain (cd : TxCall) (s : Own) :
    Run.allAsks (fun q _ => q.sharesStorage = false) (dispatch cd s) := by
  have loud {x : Tx (List Nat)} (h : x.Plain) : Run.allAsks (fun q _ => q.sharesStorage = false) (x cd s) :=
    h.ofRun cd s
  have quiet {x : Tx Unit} (h : x.Plain) :
      Run.allAsks (fun q _ => q.sharesStorage = false) (External.quiet x cd s) :=
    Tx.Asks.ofRun (h.bind fun _ => .pure _) cd s
  -- The length of an array or of `bytes` is tested before the method runs.
  have sized {α} {v : View α} {k : α → Tx (List Nat)} (h : ∀ a, (k a).Plain) :
      Run.allAsks (fun q _ => q.sharesStorage = false) ((v.toTx >>= k) cd s) := loud ((Tx.Plain.reads _).bind h)
  tx_methods raw using fun r => r.allAsks _
  · exact sized fun _ => supply_plain
  · exact loud withdraw_plain
  · exact loud borrow_plain
  · exact sized fun _ => repay_plain
  · exact sized fun _ => supplyCollateral_plain.bind fun _ => .pure _
  · exact quiet withdrawCollateral_plain
  · exact sized fun _ => liquidate_plain
  · exact sized fun _ => flashLoan_plain.bind fun _ => .pure _
  · exact quiet accrueInterest_plain
  · exact quiet createMarket_plain
  · exact quiet setFee_plain
  · exact quiet setAuthorization_plain
  · exact quiet setAuthorizationWithSig_plain
  · exact quiet setOwner_plain
  · exact quiet enableIrm_plain
  · exact quiet enableLltv_plain
  · exact quiet setFeeRecipient_plain
  all_goals
    refine loud ?_
    try dsimp only [External.run]
    exact Tx.Plain.reads _

/-- Every invariant above by itself, for the calls that `ok` picks. -/
theorem Site.upholds {w : Site} (ap : SlotsApart w.spans) {I : Own → Prop} {ok : TxCall → Prop}
    (still : ∀ {s t}, w.Still s t → I s → I t) (closed : ∀ cd, ok cd → Closed I cd ∧ Low I cd) :
    Upholds ok I dispatch where
  same same := still (Site.still_same ap same)
  plain cd s _ := dispatch_plain cd s
  ends cd _ picked i := call_effects (closed cd picked).1 (closed cd picked).2 i

private theorem unset_closed {w : Site} {cd : TxCall} (ap : SlotsApart w.spans) (c : w.Meets cd) :
    Closed (fun s => (recipientOf s).val ∈ w.accounts ∧ ∀ q ∈ w.extra, s.slot q % W ≠ 1) cd :=
  (Site.closed ap c (fun _ i => i.1) (fun _ _ i h =>
      ⟨h.recipient.elim (fun e => e ▸ i.1) id,fun q mem => h.extra q mem ▸ i.2 q mem⟩)
    fun _ _ _ _ _ i m _ => ⟨m.recipient ▸ i.1,fun q mem => m.extra q mem ▸ i.2 q mem⟩).1

theorem Proof.solid_upheld (w : Site) (ap : SlotsApart w.spans) : Upholds w.Meets (Solid w) dispatch := by
  tarn_invariant [Site.upholds ap (fun h i => ⟨Site.books_still h i.books,Site.fair_still h i.fair,Site.covered_still h i.covered,
    fun q mem => h.extra q mem ▸ i.flags q mem⟩) (fun cd c => ?_)]
  have b := Site.books_closed ap c
  exact ⟨fun seen s t j i e => ⟨b.1 seen s t j.books i.books e,(Site.fair_closed ap c).1 seen s t j.fair i.fair e,
    (Site.covered_closed ap c).1 seen s t j.covered i.covered e,
    (unset_closed ap c seen s t ⟨j.fair.recipient,j.flags⟩ ⟨i.fair.recipient,i.flags⟩ e).2⟩,
    b.2.1,fun s i => b.2.2 s i.books⟩

/-- Before the first market is made. -/
theorem Proof.solid_fresh {w : Site} (ap : SlotsApart w.spans) (zero : 0 ∈ w.accounts) (s : Own)
    (empty : ∀ q, q ≠ 0 → s.slot q = 0) : Solid w s :=
  have ⟨books,fair,covered⟩ := books_fresh ap zero s empty
  ⟨books,fair,covered,fun q mem => by
    rw [empty q fun e => (Site.disjoint ap).owner (e ▸ .inl (by simp [mem]))]; decide⟩

/-! ### Solvency, owner and nonce on a finite site -/

private theorem watchStep {site : Site} {w : Watch} (ap : w.Apart) (sep : SlotsApart site.spans)
    {cd : TxCall} (c : Clean w site cd) :
    Closed (fun s => Sound w s ∧ (recipientOf s).val ∈ site.accounts) cd ∧
    Low (fun s => Sound w s ∧ (recipientOf s).val ∈ site.accounts) cd := by
  have cv (s : Own) (p : Sound w s ∧ (recipientOf s).val ∈ site.accounts) : Covered site s :=
    ⟨p.2,c.same ▸ p.1.covered⟩
  obtain ⟨closed,low⟩ := Site.covered_closed sep c.meets
  refine ⟨?_,low.1,fun s h => low.2 s (cv s h)⟩
  intro seen s t j i e
  have next := closed seen s t (cv seen j) (cv s i) e
  suffices rest : w.least ≤ t.slot w.nonce % W ∧ ∀ o, w.owner = some o → ownerOf t = o by
    exact ⟨⟨c.same.symm ▸ next.assets,rest.1,rest.2⟩,next.recipient⟩
  have far {k q n} (key : k = 0 ∨ k = w.nonce) (a : w.away q n) (r) (lt : r < n) : k ≠ wadd q r := by
    obtain ⟨z,more⟩ := List.pairwise_cons.mp a
    rcases key with rfl | rfl
    · exact z ⟨q,n⟩ (by simp) 0 (Nat.zero_lt_succ _) r lt
    · have h := (List.pairwise_cons.mp more).1 ⟨q,n⟩ (by simp) 0 (Nat.zero_lt_succ _) r lt
      change wadd w.nonce 0 ≠ _ at h
      rwa [first_slot ap.nonce.1] at h
  have first {k q n} (key : k = 0 ∨ k = w.nonce) (a : w.away q n) (pos : 0 < n) (lt : q < W) : k ≠ q :=
    fun eq => far key a 0 pos (eq.trans (first_slot lt).symm)
  have unchanged (h : ∀ k, k = 0 ∨ k = w.nonce → t.slot k = s.slot k) :
      w.least ≤ t.slot w.nonce % W ∧ ∀ o, w.owner = some o → ownerOf t = o := by
    unfold ownerOf
    rw [h _ (.inr rfl), h _ (.inl rfl)]
    exact ⟨i.1.used,i.1.owned⟩
  have moved {a : Nat} (away : w.away (positionAt cd (idOf cd (paramsOf cd)) a) 2)
      (rest : Elsewhere (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) a) s t) :=
    unchanged fun k key => rest k (first key c.market (by decide) hashPair_lt)
      (far key c.market 1 (by decide)) (far key c.market 2 (by decide))
      (first key away (by decide) hashPair_lt) (far key away 1 (by decide))
  cases e with
  | accrued rest _ => exact moved (c.positions _ i.2) rest
  | changed who named rest _ => exact moved (c.named who named) rest
  | priced rest _ => exact unchanged fun k key => rest k (far key c.market 2 (by decide))
  | created rest _ => exact unchanged fun k key => rest k (far key c.market 2 (by decide)) (far key c.params)
  | owner _ auth eq =>
    refine ⟨?_,fun o ho => absurd (auth.trans (i.1.owned o ho)) (c.owner o ho)⟩
    rw [eq, show (s.sstore 0 _).slot w.nonce = s.slot w.nonce from ite_eq_right ap.nonce.2.1]
    exact i.1.used
  | recipient _ eq =>
    apply unchanged
    intro k key
    have ne : k ≠ 1 := by
      rcases key with rfl | rfl
      · decide
      · exact ap.recipient.2.2.1.symm
    rw [eq]; exact ite_eq_right ne
  | model eq => exact unchanged fun _ key => by rw [eq]; exact ite_eq_right (first key c.irm (by decide) hashPair_lt)
  | ratio _ eq => exact unchanged fun _ key => by rw [eq]; exact ite_eq_right (first key c.lltv (by decide) hashPair_lt)
  | allowed _ eq => exact unchanged fun _ key => by rw [eq]; exact ite_eq_right (first key c.own (by decide) hashPair_lt)
  | signed _ v _ rises eq =>
    have same (k) (key : k = 0 ∨ k = w.nonce) :
        t.slot k = (s.sstore (nonceAt cd (Address.ofWord (cd.toCall 4)).val) v).slot k := by
      rw [eq]; exact ite_eq_right (first key c.signed (by decide) hashPair_lt)
    rcases c.nonce with hit | free
    · rw [hit] at same rises
      unfold ownerOf
      rw [same _ (.inr rfl), same _ (.inl rfl)]
      simp only [Own.sstore, Own.slot, put, ite_true, ite_eq_right ap.nonce.2.1.symm]
      exact ⟨Nat.le_trans i.1.used rises,i.1.owned⟩
    · exact unchanged fun k key => (same k key).trans (ite_eq_right (first key free (by decide) hashPair_lt))

theorem Proof.kept {w : Watch} (ap : w.Apart) {site : Site} (sep : SlotsApart site.spans)
    (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w site cd)
    (cd : TxCall) (s : Own) (c : Clean w site cd) (i : Sound w s) (listed : (recipientOf s).val ∈ site.accounts) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves (Sound w)) := by
  let I := fun t => Sound w t ∧ (recipientOf t).val ∈ site.accounts
  have same {a b : Own} (eq : Own.Same a b) (h : I a) : I b := by
    refine ⟨Sound.same ap eq h.1,?_⟩
    unfold recipientOf
    rw [eq.slot 1 (by decide)]
    exact h.2
  have step {d t} (h : Clean w site d) (p : I t) :=
    call_effects (watchStep ap sep h).1 (watchStep ap sep h).2 p
  refine (Run.wp_reentered (I := I) same (fun d t p => ?_) (step c ⟨i,listed⟩)).leaves fun _ h => h.1
  unfold calls
  cases h : ok d
  · trivial
  · exact step (clean d h) p

/-- The nonce of an account never falls, whatever is called meanwhile. -/
theorem Proof.nonce_rises {w : Watch} (ap : w.Apart) {site : Site} (sep : SlotsApart site.spans)
    (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w site cd)
    (cd : TxCall) (s : Own) (c : Clean w site cd) (i : Sound w s)
    (listed : (recipientOf s).val ∈ site.accounts) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => s.slot w.nonce % W ≤ t.slot w.nonce % W) := by
  have to {cd} (c : Clean w site cd) : Clean {w with least := s.slot w.nonce % W} site cd := ⟨c.1,c.2,c.3,c.4,c.5,c.6,c.7,
      c.8,c.9,c.10,c.11,c.12⟩
  have := kept (w := {w with least := s.slot w.nonce % W}) ⟨ap.1,ap.2,ap.3,ap.4⟩ sep ok (fun cd h =>
      to (clean cd h)) cd s (to c)
    ⟨i.covered,Nat.le_refl _,i.owned⟩ listed
  exact this.leaves fun _ h => h.used

end MorphoSpec
