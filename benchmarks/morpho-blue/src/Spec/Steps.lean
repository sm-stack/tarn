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

/-- What the slots of one struct need to be told apart. -/
theorem second {m : Nat} (_ : m < W) : m ≠ wadd m 1 ∧ wadd m 1 ≠ m ∧ m ≠ wadd m 2 ∧ wadd m 1 ≠ wadd m 2 := by
  unfold wadd W at *
  exact ⟨fun h => by omega,fun h => by omega,fun h => by omega,fun h => by omega⟩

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


end Does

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
/-- The storage reads the same, so the invariant holds as well. -/
theorem Sound.same {w : Watch} (ap : w.Apart) {s t : Own} (same : Own.Same s t) (i : Sound w s) : Sound w t := by
  have h1 : wadd w.market 1 < W := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,fun o e => ?_⟩
  · unfold borrowAssets supplyAssets
    rw [same.slot (Market.totalBorrowAssets w.market) h1, same.slot (Market.totalSupplyAssets w.market) ap.market]
    exact i.covered
  · rw [same.slot _ ap.nonce.1]; exact i.used
  · unfold ownerOf; rw [same.slot _ (by decide)]; exact i.owned o e

end MorphoSpec
