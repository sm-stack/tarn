-- SPDX-License-Identifier: GPL-2.0-or-later
import Spec.Model
import Tarn.Tx.Spec.Sweep

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

namespace Proof
end Proof
open MorphoSpec.Proof

/-! ### `extSloads` only reads -/

instance extSloads_reads {slots : CallArray Bytes32} : OnlyReads (extSloads slots) := by
  unfold extSloads
  infer_instance

/-! ### Words of the storage -/

/-! ### Steps -/

/-- The state in the middle of a method that works on the market at `m`, of
    whose totals `R` is known. -/
structure Mid (w : Watch) (m : Nat) (R : Nat → Nat → Prop) (s : Own) : Prop where
  used : w.least ≤ s.slot w.nonce % W
  owned : ∀ o, w.owner = some o → ownerOf s = o
  mine : m = w.market → R (borrowAssets s m) (supplyAssets s m)
  other : m ≠ w.market → borrowAssets s w.market ≤ supplyAssets s w.market

section
variable {w : Watch} {m : Nat} {R R' : Nat → Nat → Prop} {s : Own}

theorem Sound.mid (h : Sound w s) (m : Nat) : Mid w m (· ≤ ·) s := ⟨h.used,h.owned,fun e => e ▸ h.covered,
    fun _ => h.covered⟩

theorem Mid.sound (h : Mid w m R s) (le : ∀ b a, R b a → b ≤ a) : Sound w s := by
  refine ⟨?_,h.used,h.owned⟩
  by_cases e : m = w.market
  · have := le _ _ (h.mine e)
    rwa [e] at this
  · exact h.other e

theorem Mid.imp (h : Mid w m R s) (le : ∀ b a, R b a → R' b a) : Mid w m R' s := ⟨h.used,h.owned,fun e =>
    le _ _ (h.mine e),h.other⟩

theorem Mid.free (h : Mid w m R s) {q v : Nat} (f : w.Free q) : Mid w m R (s.sstore q v) := by
  obtain ⟨f0,f1,f2,f3⟩ := f
  have ne {x : Nat} (n : q ≠ x) : (s.sstore q v).slot x = s.slot x := ite_eq_right n.symm
  have b : borrowAssets (s.sstore q v) w.market = borrowAssets s w.market := by
    unfold borrowAssets; rw [ne (x := Market.totalBorrowAssets w.market) f1]
  have a : supplyAssets (s.sstore q v) w.market = supplyAssets s w.market := by
    unfold supplyAssets; rw [ne (x := Market.totalSupplyAssets w.market) f0]
  refine ⟨by rw [ne f2]; exact h.used,fun o e => ?_,fun e => ?_,fun e => ?_⟩
  · unfold ownerOf; rw [ne f3]; exact h.owned o e
  · have := h.mine e
    subst e
    rwa [b, a]
  · rw [b, a]; exact h.other e

/-- A write of one of the market's own words. -/
theorem Mid.own (ap : w.Apart) (spot : w.Spot m) (h : Mid w m R s) {i v : Nat} (lt : i < 3)
    (mine : R (borrowAssets s m) (supplyAssets s m) →
      R' (borrowAssets (s.sstore (wadd m i) v) m) (supplyAssets (s.sstore (wadd m i) v) m)) :
    Mid w m R' (s.sstore (wadd m i) v) := by
  rcases spot.2 with rfl | far
  · have ne {x : Nat} (n : x ≠ wadd w.market i) : (s.sstore (wadd w.market i) v).slot x = s.slot x := ite_eq_right n
    refine ⟨?_,fun o e => ?_,fun e => mine (h.mine e),fun e => absurd rfl e⟩
    · rw [ne (ap.nonce.2.2 i lt)]; exact h.used
    · unfold ownerOf; rw [ne (ap.owner i lt).symm]; exact h.owned o e
  · have rest := h.free (v := v) (far i lt)
    exact ⟨rest.used,rest.owned,fun e => mine (h.mine e),rest.other⟩
end

/-! ### Steps on the watched words -/

namespace Does
variable {β : Type} {w : Watch} {cd : TxCall} {T : β → Own → Prop} {m : Nat} {R : Nat → Nat → Prop}

theorem logged {ts ds : List Nat} {f : Unit → Tx β} (g : Does (Sound w) cd (Mid w m R) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (logWords ts ds >>= f) T :=
  Tarn.Tx.Does.log (fun _ _ p => ⟨p.used,p.owned,p.mine,p.other⟩) g
theorem free {q v : Nat} {f : Unit → Tx β} (h : w.Free q) (g : Does (Sound w) cd (Mid w m R) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (sstore q v >>= f) T := .write (fun _ p => p.free h) g
/-- What a call of another contract finds and leaves. -/
theorem outside {a v g : Nat} {i : List Nat} {f : Bool × List Nat → Tx β} (le : ∀ b a, R b a → b ≤ a)
    (h : ∀ r, Does (Sound w) cd (Mid w m (· ≤ ·)) (f r) T) :
    Does (Sound w) cd (Mid w m R) (Tx.call a v g i >>= f) T :=
  .call (fun _ p => p.sound le) fun r => (h r).weaken fun _ i => i.mid m
end Does

/-! ### Arithmetic -/

@[tx_vc_rule]
theorem yields_add128 {a b : U256} : Yields (add128 a b) fun c => c.val = a.val + b.val ∧ c.val ≤ MAX128.val :=
  Yields.add.bind fun _ h => .req fun fits => .done ⟨h,of_decide_eq_true fits⟩
@[tx_vc_rule] theorem yields_toUint128 {x : U256} : Yields (toUint128 x) fun y => y.val = x.val ∧ x.val ≤ MAX128.val :=
  .req fun fits => .done ⟨rfl,of_decide_eq_true fits⟩
@[tx_vc_rule] theorem yields_zeroFloorSub {x y : U256} : Yields (zeroFloorSub x y) fun c => c.val = x.val - y.val := by
  unfold zeroFloorSub
  split
  · exact Yields.sub.mono fun _ h => h.2
  · rename_i h
    exact .done (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)).symm

instance {a b : U256} : OnlyReads (add128 a b) := by unfold add128; infer_instance
instance {a : U256} : OnlyReads (toUint128 a) := by unfold toUint128; infer_instance
instance {a b : U256} : OnlyReads (zeroFloorSub a b) := by unfold zeroFloorSub; infer_instance
instance {a b c : U256} : OnlyReads (mulDivDown a b c) := by unfold mulDivDown; infer_instance
instance {a b c : U256} : OnlyReads (mulDivUp a b c) := by unfold mulDivUp; infer_instance
instance {a b : U256} : OnlyReads (wMulDown a b) := by unfold wMulDown; infer_instance
instance {a b : U256} : OnlyReads (wDivDown a b) := by unfold wDivDown; infer_instance
instance {a b : U256} : OnlyReads (wDivUp a b) := by unfold wDivUp; infer_instance
instance {a b : U256} : OnlyReads (wTaylorCompounded a b) := by unfold wTaylorCompounded; infer_instance
instance {a b c : U256} : OnlyReads (toSharesDown a b c) := by unfold toSharesDown; infer_instance
instance {a b c : U256} : OnlyReads (toSharesUp a b c) := by unfold toSharesUp; infer_instance
instance {a b c : U256} : OnlyReads (toAssetsDown a b c) := by unfold toAssetsDown; infer_instance
instance {a b c : U256} : OnlyReads (toAssetsUp a b c) := by unfold toAssetsUp; infer_instance
instance : OnlyReads now := by unfold now timestamp; infer_instance
instance : OnlyReads now128 := by unfold now128 timestamp; infer_instance
instance {m : At Market} : OnlyReads (Market.state m) := by unfold Market.state; infer_instance
instance {a : U256} : OnlyReads (incentive a) := by unfold incentive; infer_instance
instance {p : MarketParams} {m : At Market} {q : At Position} {a b : U256} : OnlyReads (healthyAt p m q a b) := by
  unfold healthyAt; infer_instance
instance {a b : Address} : OnlyReads (senderAuthorized a b) := by unfold senderAuthorized; infer_instance
instance : OnlyReads onlyOwner := by unfold onlyOwner; infer_instance
instance {d e : List Nat} : OnlyReads (answered d e) := by unfold answered; infer_instance

/-! ### The words of the market -/

namespace Does
variable {β : Type} {w : Watch} {cd : TxCall} {T : β → Own → Prop} {m : Nat} {R : Nat → Nat → Prop} {v : U256}

theorem getBorrow {f : U256 → Tx β} (g : ∀ x, Does (Sound w) cd (Mid w m fun b a => R b a ∧ b = x.val) (f x) T) :
    Does (Sound w) cd (Mid w m R) (liftM (Market.totalBorrowAssets.getAt ⟨m⟩) >>= f) T := fun s p k goes =>
  g ⟨borrowAssets s m,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩ s ⟨p.used,p.owned,fun e => ⟨p.mine e,rfl⟩,
      p.other⟩ k goes
theorem getSupply {f : U256 → Tx β} (g : ∀ x, Does (Sound w) cd (Mid w m fun b a => R b a ∧ a = x.val) (f x) T) :
    Does (Sound w) cd (Mid w m R) (liftM (Market.totalSupplyAssets.getAt ⟨m⟩) >>= f) T := fun s p k goes =>
  g ⟨supplyAssets s m,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩ s ⟨p.used,p.owned,fun e => ⟨p.mine e,rfl⟩,
      p.other⟩ k goes

end Does

section
variable {w : Watch} {m : Nat} {R : Nat → Nat → Prop} {s : Own}
/-- Each slot of the market where the source names it. -/
theorem Mid.first (ap : w.Apart) (spot : w.Spot m) {R' : Nat → Nat → Prop} (h : Mid w m R s) {v : Nat}
    (mine : R (borrowAssets s m) (supplyAssets s m) → R' (borrowAssets (s.sstore m v) m)
        (supplyAssets (s.sstore m v) m)) :
    Mid w m R' (s.sstore m v) := by
  have e : wadd m 0 = m := Nat.mod_eq_of_lt spot.1
  have := h.own ap spot (i := 0) (v := v) (R' := R') (by decide)
  rw [e] at this
  exact this mine
end

/-- What the slots of one struct need to be told apart. -/
theorem second {m : Nat} (_ : m < W) : m ≠ wadd m 1 ∧ wadd m 1 ≠ m ∧ m ≠ wadd m 2 ∧ wadd m 1 ≠ wadd m 2 := by
  unfold wadd W at *
  exact ⟨fun h => by omega,fun h => by omega,fun h => by omega,fun h => by omega⟩

namespace Does
variable {β : Type} {w : Watch} {cd : TxCall} {T : β → Own → Prop} {m : Nat} {R : Nat → Nat → Prop} {v : U256}
  (ap : w.Apart) (spot : w.Spot m) {f : Unit → Tx β}
include ap spot

theorem setBorrow (g : Does (Sound w) cd (Mid w m (fun b a => b = v.val ∧ ∃ b', R b' a)) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Market.totalBorrowAssets.setAt ⟨m⟩ v >>= f) T := by
  have ne := second spot.1
  refine .assoc (.req fun fits => .pack (fun s p => p.own ap spot (i := 1) (by decide) fun r => ?_) g)
  simp only [borrowAssets, supplyAssets, tx_storage] at r ⊢
  simp only [show v.val ≤ 340282366920938463463374607431768211455 from of_decide_eq_true fits, ne, tx_frame]
  exact ⟨_,r⟩
theorem setSupply (g : Does (Sound w) cd (Mid w m (fun b a => a = v.val ∧ ∃ a', R b a')) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Market.totalSupplyAssets.setAt ⟨m⟩ v >>= f) T := by
  have ne := second spot.1
  refine .assoc (.req fun fits => .pack (fun s p => p.first ap spot fun r => ?_) g)
  simp only [borrowAssets, supplyAssets, tx_storage] at r ⊢
  simp only [show v.val ≤ 340282366920938463463374607431768211455 from of_decide_eq_true fits, ne, tx_frame]
  exact ⟨_,r⟩
/-- The other fields leave both totals. -/
theorem setBorrowShares (g : Does (Sound w) cd (Mid w m (R)) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Market.totalBorrowShares.setAt ⟨m⟩ v >>= f) T := by
  have ne := second spot.1
  refine .assoc (.req fun fits => .pack (fun s p => p.own ap spot (i := 1) (by decide) fun r => ?_) g)
  simp only [borrowAssets, supplyAssets, tx_storage] at r ⊢
  simp only [show v.val ≤ 340282366920938463463374607431768211455 from of_decide_eq_true fits, ne, tx_frame]
  exact r
theorem setSupplyShares (g : Does (Sound w) cd (Mid w m (R)) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Market.totalSupplyShares.setAt ⟨m⟩ v >>= f) T := by
  have ne := second spot.1
  refine .assoc (.req fun fits => .pack (fun s p => p.first ap spot fun r => ?_) g)
  simp only [borrowAssets, supplyAssets, tx_storage] at r ⊢
  simp only [show v.val ≤ 340282366920938463463374607431768211455 from of_decide_eq_true fits, ne, tx_frame]
  exact r
theorem setUpdate (g : Does (Sound w) cd (Mid w m (R)) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Market.lastUpdate.setAt ⟨m⟩ v >>= f) T := by
  have ne := second spot.1
  refine .assoc (.req fun fits => .pack (fun s p => p.own ap spot (i := 2) (by decide) fun r => ?_) g)
  simp only [borrowAssets, supplyAssets, tx_storage] at r ⊢
  simp only [ne, tx_frame]
  exact r
theorem setFee (g : Does (Sound w) cd (Mid w m (R)) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Market.fee.setAt ⟨m⟩ v >>= f) T := by
  have ne := second spot.1
  refine .assoc (.req fun fits => .pack (fun s p => p.own ap spot (i := 2) (by decide) fun r => ?_) g)
  simp only [borrowAssets, supplyAssets, tx_storage] at r ⊢
  simp only [ne, tx_frame]
  exact r
end Does
/-! ### What the source names -/

theorem named (cd : TxCall) (p : MarketParams) :
    keccakOf cd.toCall [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32), (p.irm.val,0,32),
      (p.lltv.val,0,32)] = idOf cd p := rfl
theorem word (cd : TxCall) (p : MarketParams) : (Word256.ofNat (idOf cd p) : Bytes32).val = idOf cd p :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
theorem position_lt (cd : TxCall) (id who : Nat) : positionAt cd id who < W := Nat.mod_lt _ (by decide)

namespace Does
variable {β : Type} {w : Watch} {cd : TxCall} {T : β → Own → Prop} {I P : Own → Prop} {m q : Nat}
    {R : Nat → Nat → Prop}
  {v : U256}

@[tx_vc_rule]
theorem atId {p : MarketParams} {f : Bytes32 → Tx β} (g : Does I cd P (f (Word256.ofNat (idOf cd p))) T) :
    Does I cd P (p.id >>= f) T := by
  simp only [MarketParams.id, Core.hashPacked, Tx.bind_assoc]
  exact g
@[tx_vc_rule]
theorem atMarket {p : MarketParams} {f : At Market → Tx β} (g : Does I cd P (f ⟨marketAt cd (idOf cd p)⟩) T) :
    Does I cd P (liftM (Morpho.market.at (Word256.ofNat (idOf cd p))) >>= f) T := by
  rw [← word] at g; exact g
@[tx_vc_rule] theorem atPosition {p : MarketParams} {who : Address} {f : At Position → Tx β}
    (g : Does I cd P (f ⟨positionAt cd (idOf cd p) who.val⟩) T) :
    Does I cd P (liftM (Morpho.position.at (Word256.ofNat (idOf cd p)) who) >>= f) T := by
  rw [← word] at g; exact g
@[tx_vc_rule]
theorem atParams {p : MarketParams} {f : At Params → Tx β} (g : Does I cd P (f ⟨hashPair cd (idOf cd p) 8⟩) T) :
    Does I cd P (liftM (Morpho.idToMarketParams.at (Word256.ofNat (idOf cd p))) >>= f) T := by
  rw [← word] at g; exact g

section
variable {f : Unit → Tx β} (free : ∀ i, i < 2 → w.Free (wadd q i))
include free
private theorem zeroth (lt : q < W) : w.Free q := by
  have := free 0 (by decide)
  rwa [show wadd q 0 = q from Nat.mod_eq_of_lt lt] at this
theorem setShares (lt : q < W) (g : Does (Sound w) cd (Mid w m R) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Position.supplyShares.setAt ⟨q⟩ v >>= f) T := Does.free (zeroth free lt) g
theorem setDebt (g : Does (Sound w) cd (Mid w m R) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Position.borrowShares.setAt ⟨q⟩ v >>= f) T :=
  .assoc (.req fun _ => .pack (fun _ p => p.free (free 1 (by decide))) g)
theorem setCollateral (g : Does (Sound w) cd (Mid w m R) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (Position.collateral.setAt ⟨q⟩ v >>= f) T :=
  .assoc (.req fun _ => .pack (fun _ p => p.free (free 1 (by decide))) g)
end
end Does

/-! ### The methods on a market -/

/-- An action on the market of `p` that finds `R` of what it owes and what it
    was supplied with leaves a market that owes no more than that. -/
abbrev Keeps (w : Watch) (cd : TxCall) (p : MarketParams) (R : Nat → Nat → Prop) {β : Type} (x : Tx β) : Prop :=
  Does (Sound w) cd (Mid w (marketAt cd (idOf cd p)) R) x fun _ => Mid w (marketAt cd (idOf cd p)) (· ≤ ·)

/-- The parts of the methods. `ta` is the total that a method has read. -/
structure Parts (w : Watch) (cd : TxCall) (p : MarketParams) (m : At Market) (id : Bytes32) : Prop where
  accrued : Keeps w cd p (· ≤ ·) (accrue p id m)
  supplied (who d) (ta ts a n : U256) : Keeps w cd p (fun b a => b ≤ a ∧ a = ta.val) (supplied m id p who d ta ts a n)
  withdrawn (who to) (ta ts a n : U256) : Keeps w cd p (fun b a => b ≤ a ∧
      a = ta.val) (withdrawn m id p who to ta ts a n)
  borrowed (who to) (ta ts a n : U256) : Keeps w cd p (fun b a => b ≤ a ∧ b = ta.val) (borrowed m id p who to ta ts a n)
  repaid (who d) (ta ts a n : U256) : Keeps w cd p (fun b a => b ≤ a ∧ b = ta.val) (repaid m id p who d ta ts a n)
  liquidated (who d) (ta ts a n : U256) : Keeps w cd p (fun b a => b ≤ a ∧ b = ta.val)
    (liquidated m ⟨positionAt cd (idOf cd p) who.val⟩ id p who d ta ts a n)

/-- The methods, each of them from its first step. -/
structure Methods (w : Watch) (cd : TxCall) (p : MarketParams) : Prop where
  supply (a n who d) : Keeps w cd p (· ≤ ·) (supply p a n who d)
  withdraw (a n who to) : Keeps w cd p (· ≤ ·) (withdraw p a n who to)
  borrow (a n who to) : Keeps w cd p (· ≤ ·) (borrow p a n who to)
  repay (a n who d) : Keeps w cd p (· ≤ ·) (repay p a n who d)
  liquidate (who a n d) : Keeps w cd p (· ≤ ·) (liquidate p who a n d)
  supplyCollateral (a who d) : Keeps w cd p (· ≤ ·) (supplyCollateral p a who d)
  withdrawCollateral (a who to) : Keeps w cd p (· ≤ ·) (withdrawCollateral p a who to)
  accrueInterest : Keeps w cd p (· ≤ ·) (accrueInterest p)
  setFee (fee) : Keeps w cd p (· ≤ ·) (setFee p fee)
  createMarket : Keeps w cd p (· ≤ ·) (createMarket p)
  flashLoan (token a d) : Keeps w cd p (· ≤ ·) (flashLoan token a d)

set_option maxHeartbeats 1000000 in
/-- Each method step by step, by what stands first. What is left once every
    step is done are the totals. -/
private theorem parts_and_methods {w : Watch} {cd : TxCall} {p : MarketParams} (ap : w.Apart)
    (spot : w.Spot (marketAt cd (idOf cd p)))
    (far : ∀ who : Address, ∀ i, i < 2 → w.Free (wadd (positionAt cd (idOf cd p) who.val) i))
    (params : ∀ i, i < 5 → w.Free (wadd (hashPair cd (idOf cd p) 8) i)) :
    Parts w cd p ⟨marketAt cd (idOf cd p)⟩ (Word256.ofNat (idOf cd p)) ∧
    (Parts w cd p ⟨marketAt cd (idOf cd p)⟩ (Word256.ofNat (idOf cd p)) → Methods w cd p) := by
  have first := params 0 (by decide)
  rw [show wadd (hashPair cd (idOf cd p) 8) 0 = hashPair cd (idOf cd p) 8 from Nat.mod_eq_of_lt
      (Nat.mod_lt _ (by decide))] at first
  refine ⟨⟨?accrued,fun _ _ _ _ _ _ => ?supplied,fun _ _ _ _ _ _ => ?withdrawn,fun _ _ _ _ _ _ => ?borrowed,
      fun _ _ _ _ _ _ => ?repaid,fun _ _ _ _ _ _ => ?liquidated⟩,
    fun parts => ⟨fun _ _ _ _ => ?supply,fun _ _ _ _ => ?withdraw,fun _ _ _ _ => ?borrow,fun _ _ _ _ => ?repay,
      fun _ _ _ _ => ?liquidate,fun _ _ _ => ?supplyCollateral,fun _ _ _ => ?withdrawCollateral,?accrueInterest,
      fun _ => ?setFee,?createMarket,fun _ _ _ => ?flashLoan⟩⟩
  -- Five methods end in a part, whose own end is that of the method.
  case' accrued | supplied | withdrawn | borrowed | repaid | liquidated | supplyCollateral | withdrawCollateral |
      accrueInterest | setFee | createMarket | flashLoan => refine .last ?_
  case' accrued => unfold accrue IIrm.borrowRate AccrueInterest.emit
  case' supplied => unfold _root_.supplied Supply.emit ICallbacks.onMorphoSupply safeTransferFrom
  case' withdrawn => unfold _root_.withdrawn Withdraw.emit safeTransfer
  case' borrowed => unfold _root_.borrowed requireHealthy Borrow.emit safeTransfer
  case' repaid => unfold _root_.repaid Repay.emit ICallbacks.onMorphoRepay safeTransferFrom
  case' liquidated =>
    unfold _root_.liquidated writeOff Liquidate.emit ICallbacks.onMorphoLiquidate safeTransfer safeTransferFrom
  case' supply => unfold _root_.supply
  case' withdraw => unfold _root_.withdraw
  case' borrow => unfold _root_.borrow
  case' repay => unfold _root_.repay
  case' liquidate => unfold _root_.liquidate
  case' supplyCollateral =>
    unfold _root_.supplyCollateral SupplyCollateral.emit ICallbacks.onMorphoSupplyCollateral safeTransferFrom
  case' withdrawCollateral =>
    unfold _root_.withdrawCollateral requireHealthy WithdrawCollateral.emit safeTransfer
  case' accrueInterest => unfold _root_.accrueInterest
  case' setFee => unfold _root_.setFee SetFee.emit
  case' createMarket =>
    unfold _root_.createMarket IIrm.borrowRate CreateMarket.emit Params.loanToken.setAt Params.collateralToken.setAt
      Params.oracle.setAt Params.irm.setAt Params.lltv.setAt
    dsimp only [tx_field]
  case' flashLoan => unfold _root_.flashLoan FlashLoan.emit ICallbacks.onMorphoFlashLoan safeTransfer safeTransferFrom
  all_goals try dsimp only
  all_goals tx_vc [Does.free first ?_, Does.free (params _ (by decide)) ?_,
    Does.getBorrow fun _ => ?_, Does.getSupply fun _ => ?_,
    Does.setBorrow ap spot ?_, Does.setSupply ap spot ?_, Does.setBorrowShares ap spot ?_,
    Does.setSupplyShares ap spot ?_, Does.setUpdate ap spot ?_, Does.setFee ap spot ?_,
    Does.setShares (far _) (position_lt ..) ?_, Does.setDebt (far _) ?_, Does.setCollateral (far _) ?_,
    Does.outside ?_ fun _ => ?_, Does.logged ?_,
    Does.bind parts.accrued fun _ => ?_, parts.supplied _ _ _ _ _ _, parts.withdrawn _ _ _ _ _ _,
    parts.borrowed _ _ _ _ _ _, parts.repaid _ _ _ _ _ _, parts.liquidated _ _ _ _ _ _]
  all_goals try refine fun _ p => p.imp ?_
  all_goals
    intro b a h
    try dsimp only at h
    repeat first
      | cases ‹_ ∧ _›
      | cases ‹∃ _, _›
    omega

theorem methods_keep {w : Watch} {cd : TxCall} {p : MarketParams} (ap : w.Apart)
    (spot : w.Spot (marketAt cd (idOf cd p)))
    (far : ∀ who : Address, ∀ i, i < 2 → w.Free (wadd (positionAt cd (idOf cd p) who.val) i))
    (params : ∀ i, i < 5 → w.Free (wadd (hashPair cd (idOf cd p) 8) i)) : Methods w cd p :=
  have ⟨parts,methods⟩ := parts_and_methods ap spot far params
  methods parts

/-! ### The other methods -/
section Others
variable {w : Watch} {cd : TxCall} {p : MarketParams} (ap : w.Apart) {m : Nat}

theorem noOwner (stranger : ∀ o, w.owner = some o → Address.ofWord cd.sender ≠ o) {β : Type} {f : Unit → Tx β}
    {T : β → Own → Prop} {R : Nat → Nat → Prop} (g : w.owner = none → Does (Sound w) cd (Mid w m R) (f ()) T) :
    Does (Sound w) cd (Mid w m R) (onlyOwner >>= f) T := fun s i k goes => by
  unfold onlyOwner
  refine Run.wp_bind.mpr (Run.wp_bind.mpr (Run.wp_caller.mpr ?_))
  refine Run.wp_bind.mpr ?_
  change Run.wp _ ((Core.req (decide (Address.ofWord cd.sender = ownerOf s)) _ >>= fun a => f a >>= k) cd s) _
  refine Run.wp_req.mpr ⟨fun h => ?_,fun _ => trivial⟩
  have h := of_decide_eq_true h
  cases e : w.owner with
  | none => exact g e s i k goes
  | some o => exact absurd (h.trans (i.owned o e)) (stranger o e)

include ap
theorem setOwner_keeps (stranger : ∀ o, w.owner = some o → Address.ofWord cd.sender ≠ o) {o : Address} :
    Does (Sound w) cd (Mid w w.market (· ≤ ·)) (setOwner o) fun _ => Mid w w.market (· ≤ ·) := by
  refine .last ?_
  unfold setOwner SetOwner.emit Morpho.owner.set
  refine .assoc (noOwner stranger fun none => ?_)
  refine .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.write (P' := Mid w w.market (· ≤ ·)) (fun s i =>
      ?_) ?_)))
  · have h0 := ap.owner 0 (by decide)
    have h1 := ap.owner 1 (by decide)
    rw [show wadd w.market 0 = w.market from Nat.mod_eq_of_lt ap.market] at h0
    have ne {x : Nat} (n : x ≠ 0) : (s.sstore 0 o.val).slot x = s.slot x := ite_eq_right n
    refine Sound.mid ⟨?_,?_,fun o e => by rw [none] at e; cases e⟩ _
    · unfold borrowAssets supplyAssets
      rw [ne (x := Market.totalBorrowAssets w.market) h1, ne (x := Market.totalSupplyAssets w.market) h0]
      exact i.mine rfl
    · rw [ne ap.nonce.2.1]; exact i.used
  · exact Does.logged (.done fun _ i => i)
omit ap

theorem setFeeRecipient_keeps {o : Address} (free : w.Free 1) :
    Does (Sound w) cd (Mid w m (· ≤ ·)) (setFeeRecipient o) fun _ => Mid w m (· ≤ ·) := by
  refine .last ?_
  unfold setFeeRecipient SetFeeRecipient.emit Morpho.feeRecipient.set
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (Does.free free ?_))))
  exact Does.logged (.done fun _ i => i)

theorem enableIrm_keeps {irm : Address} (free : w.Free (hashPair cd irm.val 4)) :
    Does (Sound w) cd (Mid w m (· ≤ ·)) (enableIrm irm) fun _ => Mid w m (· ≤ ·) := by
  refine .last ?_
  unfold enableIrm EnableIrm.emit Morpho.isIrmEnabled.set
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.assoc ?_))))
  exact .look (fun _ => rfl) (Does.free free (Does.logged (.done fun _ i => i)))
theorem enableLltv_keeps {lltv : U256} (free : w.Free (hashPair cd lltv.val 5)) :
    Does (Sound w) cd (Mid w m (· ≤ ·)) (enableLltv lltv) fun _ => Mid w m (· ≤ ·) := by
  refine .last ?_
  unfold enableLltv EnableLltv.emit Morpho.isLltvEnabled.set
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.req fun _ =>
      .assoc (.assoc ?_)))))
  exact .look (fun _ => rfl) (Does.free free (Does.logged (.done fun _ i => i)))
theorem setAuthorization_keeps {who : Address} {on : Bool}
    (free : w.Free (allowedAt cd (Address.ofWord cd.sender).val who.val)) :
    Does (Sound w) cd (Mid w m (· ≤ ·)) (setAuthorization who on) fun _ => Mid w m (· ≤ ·) := by
  refine .last ?_
  unfold setAuthorization SetAuthorization.emit Morpho.isAuthorized.set
  refine .assoc (.look (v := cd.sender) (fun _ => rfl) ?_)
  dsimp only
  refine .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.assoc ?_)))
  exact .look (fun _ => rfl) (Does.free free (Does.logged (.done fun _ i => i)))

include ap
/-- A nonce rises by one, so the watched one does not fall. -/
theorem setAuthorizationWithSig_keeps {a : Authorization} {g : Signature}
    (at_ : nonceAt cd a.authorizer.val = w.nonce ∨ w.Free (nonceAt cd a.authorizer.val))
    (free : w.Free (allowedAt cd a.authorizer.val a.authorized.val)) :
    Does (Sound w) cd (Mid w w.market (· ≤ ·)) (setAuthorizationWithSig a g) fun _ => Mid w w.market (· ≤ ·) := by
  refine .last ?_
  unfold setAuthorizationWithSig IncrementNonce.emit SetAuthorization.emit Morpho.nonce.get Morpho.nonce.set
    Morpho.isAuthorized.set
  dsimp only [tx_field]
  refine .assoc (.step fun _ => .assoc (.req fun _ => .assoc ?_))
  refine .theSlot (q := nonceAt cd a.authorizer.val) (fun _ => rfl) fun used => ?_
  refine .assoc (.yields Yields.add fun next more => .assoc (.req fun _ => .assoc (.assoc ?_)))
  refine .look (v := nonceAt cd a.authorizer.val) (fun _ =>
      rfl) (.write (P' := Mid w w.market (· ≤ ·)) (fun s ⟨i,e⟩ => ?_) ?_)
  · rcases at_ with same | free
    · have own (x : Nat) (h : x ≠ w.nonce) : (s.sstore w.nonce next.val).slot x = s.slot x := ite_eq_right h
      rw [same] at e ⊢
      refine Sound.mid ⟨?_,?_,fun o e => ?_⟩ _
      · unfold borrowAssets supplyAssets
        have h0 := ap.nonce.2.2 0 (by decide)
        rw [show wadd w.market 0 = w.market from Nat.mod_eq_of_lt ap.market] at h0
        rw [own (Market.totalBorrowAssets w.market) (ap.nonce.2.2 1 (by decide)).symm,
          own (Market.totalSupplyAssets w.market) h0.symm]
        exact i.mine rfl
      · have := i.used
        simp only [tx_frame]
        omega
      · unfold ownerOf; rw [own 0 ap.nonce.2.1.symm]; exact i.owned o e
    · exact i.free free
  · repeat' first
      | with_reducible refine Does.known ?_
      | with_reducible refine Does.assoc ?_
      | with_reducible refine Does.logged ?_
      | with_reducible refine Does.free free ?_
      | refine Does.look (v := allowedAt cd a.authorizer.val a.authorized.val) (fun _ => rfl) ?_
      | refine Does.step fun _ => ?_
    exact .done fun _ i => i
end Others

/-! ### Every call -/

theorem market_args {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam}
    {xs : ABI.ParamsType (.address :: .address :: .address :: .address :: .uint256 :: ps)}
    (h : ABI.Decodes cd.toCall n (.address :: .address :: .address :: .address :: .uint256 :: ps) 0 xs) :
    (⟨xs.1,xs.2.1,xs.2.2.1,xs.2.2.2.1,xs.2.2.2.2.1⟩ : MarketParams) = paramsOf cd := by
  obtain ⟨e0,h⟩ := h.address_eq
  obtain ⟨e1,h⟩ := h.address_eq
  obtain ⟨e2,h⟩ := h.address_eq
  obtain ⟨e3,h⟩ := h.address_eq
  obtain ⟨e4,_⟩ := h.word_eq
  rw [e0, e1, e2, e3, e4]
  rfl

theorem one_address {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam} {xs : ABI.ParamsType (.address :: ps)}
    (h : ABI.Decodes cd.toCall n (.address :: ps) 0 xs) : Address.ofWord (cd.toCall 4) = xs.1 := h.address_eq.1.symm
private theorem two_addresses {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam}
    {xs : ABI.ParamsType (.address :: .address :: ps)} (h : ABI.Decodes cd.toCall n (.address :: .address :: ps)
        0 xs) :
    Address.ofWord (cd.toCall 4) = xs.1 ∧ Address.ofWord (cd.toCall 36) = xs.2.1 :=
  ⟨one_address h,h.address_eq.2.address_eq.1.symm⟩
private theorem one_word {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam} {xs : ABI.ParamsType (.uint256 :: ps)}
    (h : ABI.Decodes cd.toCall n (.uint256 :: ps) 0 xs) : cd.toCall 4 = xs.1.val :=
  (congrArg Word256.val h.word_eq.1).symm

section
variable {w : Watch} {cd : TxCall} {s : Own} {m : Nat}

private theorem Does.whole {x : Tx (List Nat)}
    (h : Does (Sound w) cd (Mid w m (· ≤ ·)) x fun _ => Mid w m (· ≤ ·)) (i : Sound w s) :
    Run.wp (Preserves (Sound w)) (x cd s) (Leaves (Sound w)) := by
  have := h s (i.mid m) pure fun _ _ p => p.sound fun _ _ h => h
  rwa [Tx.bind_pure] at this
private theorem Does.silent {x : Tx Unit} (h : Does (Sound w) cd (Mid w m (· ≤ ·)) x fun _ => Mid w m (· ≤ ·))
    (i : Sound w s) :
    Run.wp (Preserves (Sound w)) (External.quiet x cd s) (Leaves (Sound w)) :=
  h s (i.mid m) (fun _ => pure []) fun _ _ p => p.sound fun _ _ h => h

/-- One call of any method, whatever the contracts that it calls do to the
    storage in ways that keep the invariant. -/
theorem call_keeps (ap : w.Apart) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Preserves (Sound w)) (dispatch cd s) (Leaves (Sound w)) := by
  have market := methods_keep ap c.market c.positions c.params
  tx_methods raw using (Run.wp _ · _)
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((supply _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.supply _ _ _ _) i
  · change Run.wp _ ((withdraw _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.withdraw _ _ _ _) i
  · change Run.wp _ ((borrow _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.borrow _ _ _ _) i
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((repay _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.repay _ _ _ _) i
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((External.quiet (supplyCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.supplyCollateral _ _ _) i
  · change Run.wp _ ((External.quiet (withdrawCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.withdrawCollateral _ _ _) i
  · refine Run.wp_of_list trivial ?_
    change Run.wp _ ((liquidate _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.liquidate _ _ _ _) i
  · exact Run.wp_of_list trivial (Does.silent (market.flashLoan _ _ _) i)
  · change Run.wp _ ((External.quiet (accrueInterest _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.accrueInterest) i
  · change Run.wp _ ((External.quiet (createMarket _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.createMarket) i
  · change Run.wp _ ((External.quiet (setFee _ _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.setFee _) i
  · exact Does.silent (setAuthorization_keeps (m := w.market) (one_address dec ▸ c.own)) i
  · have both := two_addresses dec
    have at_ := c.nonce
    have signed := c.signed
    rw [both.1] at at_ signed
    rw [both.2] at signed
    refine Does.silent (setAuthorizationWithSig_keeps ap ?_ ?_) i
    · exact at_
    · exact signed
  · exact Does.silent (setOwner_keeps ap c.owner) i
  · exact Does.silent (enableIrm_keeps (m := w.market) (one_address dec ▸ c.irm)) i
  · exact Does.silent (enableLltv_keeps (m := w.market) (one_word dec ▸ c.lltv)) i
  · exact Does.silent (setFeeRecipient_keeps (m := w.market) ap.recipient) i
  all_goals
    try dsimp only [External.method, External.run]
    exact Does.reads i
end

/-! ### Every call, and every call that it leads to -/

/-- The storage reads the same, so the invariant holds as well. -/
theorem Sound.same {w : Watch} (ap : w.Apart) {s t : Own} (same : Own.Same s t) (i : Sound w s) : Sound w t := by
  have h1 : wadd w.market 1 < W := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,fun o e => ?_⟩
  · unfold borrowAssets supplyAssets
    rw [same.slot (Market.totalBorrowAssets w.market) h1, same.slot (Market.totalSupplyAssets w.market) ap.market]
    exact i.covered
  · rw [same.slot _ ap.nonce.1]; exact i.used
  · unfold ownerOf; rw [same.slot _ (by decide)]; exact i.owned o e

/-- The invariant holds after every call of Morpho and after every call that
    its callees make to it meanwhile, however deep, if it held before. `ok`
    picks these calls: each has to be `Clean`. -/
theorem Proof.kept {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves (Sound w)) := by
  refine Run.wp_reentered (Sound.same ap) (fun cd s i => ?_) (call_keeps ap c i)
  unfold calls
  cases e : ok cd
  · trivial
  · exact call_keeps ap (clean cd e) i

/-- No call of Morpho, and no call that one of its callees makes to it
    meanwhile, leaves a market that owes more than it was supplied with. -/
theorem Proof.solvent {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s)
      (Leaves fun t => borrowAssets t w.market ≤ supplyAssets t w.market) :=
  (kept ap ok clean cd s c i).leaves fun _ h => h.covered

end MorphoSpec
