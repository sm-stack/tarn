-- SPDX-License-Identifier: GPL-2.0-or-later
/- What is proved of Morpho Blue beyond what its code computes. Main.lean is
   the subject, and Statements.lean carries a claim about `dispatch` to the
   bytecode, as the theorems named `runtime_` show.

   Every call: `kept`, `solvent`, `nonce_rises` and `owner_stays` hold for any
   calldata and whatever the callees answer. They assume `Reentered`: a callee
   changes the storage of Morpho only by calling Morpho, to any depth, and each
   of these calls is `Clean`. `fresh` and `created` say where this starts.
   Who may: `owner_only`, `strangers` and `signature_result`.
   Health: `borrow_healthy`, `withdrawCollateral_healthy` and `healthy_stays`.
   What goes through: the theorems named `_goes`. In `borrow_premises` all that
   `borrow_goes` asks for holds.

   Not proved: `Reentered` of the EVM, that Keccak-256 keeps the slots at hand
   apart, which the theorems ask for by name (`Apart`, `Clean`), anything of
   gas, and that the tokens hold what the totals say. -/
import Statements
import Tarn.Tx.Spec.Apart
import Tarn.Tx.Spec.Backed
import Tarn.Tx.Spec.Invariant
import Tarn.Tx.Spec.Methods

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

/-! ### Words of the storage -/

/-- The name of a market: the hash of its five words. -/
def idOf (cd : TxCall) (p : MarketParams) : Nat :=
  keccakOf cd.toCall [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32), (p.irm.val,0,32),
    (p.lltv.val,0,32)]

/-- Where the structs of a market and of an account in it start. -/
def marketAt (cd : TxCall) (id : Nat) : Nat := hashPair cd id 3
def positionAt (cd : TxCall) (id who : Nat) : Nat := hashPair cd who (hashPair cd id 2)

/-- The fields of a market in slots from `m` on. -/
def supplyAssets (s : Own) (m : Nat) : Nat := Market.totalSupplyAssets.of (s.slot (Market.totalSupplyAssets m) % W)
def supplyTotal (s : Own) (m : Nat) : Nat := Market.totalSupplyShares.of (s.slot (Market.totalSupplyShares m) % W)
def borrowAssets (s : Own) (m : Nat) : Nat := Market.totalBorrowAssets.of (s.slot (Market.totalBorrowAssets m) % W)
def borrowTotal (s : Own) (m : Nat) : Nat := Market.totalBorrowShares.of (s.slot (Market.totalBorrowShares m) % W)
def lastUpdate (s : Own) (m : Nat) : Nat := Market.lastUpdate.of (s.slot (Market.lastUpdate m) % W)

/-- The fields of a position in slots from `p` on. -/
def supplyShares (s : Own) (p : Nat) : Nat := s.slot (Position.supplyShares p) % W
def borrowShares (s : Own) (p : Nat) : Nat := Position.borrowShares.of (s.slot (Position.borrowShares p) % W)
def collateral (s : Own) (p : Nat) : Nat := Position.collateral.of (s.slot (Position.collateral p) % W)

def ownerOf (s : Own) : Address := Address.ofWord (s.slot 0 % W)
def nonceAt (cd : TxCall) (who : Nat) : Nat := hashPair cd who 7
def allowedAt (cd : TxCall) (who by_ : Nat) : Nat := hashPair cd by_ (hashPair cd who 6)
/-! ### Steps -/

/-- One market, one account's nonce and the owner, all of which the theorem
    below is about. -/
structure Watch where
  /-- The first slot of the market. -/
  market : Nat
  /-- The slot of the nonce, and a number that it has reached. -/
  nonce : Nat
  least : Nat
  /-- An owner who makes none of the calls, if that is assumed. -/
  owner : Option Address

/-- A slot that holds none of the watched words. -/
def Watch.Free (w : Watch) (q : Nat) : Prop := q ≠ w.market ∧ q ≠ wadd w.market 1 ∧ q ≠ w.nonce ∧ q ≠ 0

/-- What the watched slots need so that one write moves one word. -/
structure Watch.Apart (w : Watch) : Prop where
  market : w.market < W
  nonce : w.nonce < W ∧ w.nonce ≠ 0 ∧ ∀ i, i < 3 → w.nonce ≠ wadd w.market i
  owner : ∀ i, i < 3 → wadd w.market i ≠ 0
  recipient : w.Free 1

/-- The market that a method works on is the watched one or has none of its
    slots. -/
def Watch.Spot (w : Watch) (m : Nat) : Prop := m < W ∧ (m = w.market ∨ ∀ i, i < 3 → w.Free (wadd m i))

/-- The market owes no more than it was supplied with, the nonce never falls,
    and the owner stays. -/
structure Sound (w : Watch) (s : Own) : Prop where
  covered : borrowAssets s w.market ≤ supplyAssets s w.market
  used : w.least ≤ s.slot w.nonce % W
  owned : ∀ o, w.owner = some o → ownerOf s = o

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

theorem gives_add128 {a b : U256} : Gives (add128 a b) fun c => c.val = a.val + b.val ∧ c.val ≤ MAX128.val :=
  Gives.add.bind fun _ h => .req fun fits => .done ⟨h,of_decide_eq_true fits⟩
theorem gives_toUint128 {x : U256} : Gives (toUint128 x) fun y => y.val = x.val ∧ x.val ≤ MAX128.val :=
  .req fun fits => .done ⟨rfl,of_decide_eq_true fits⟩
theorem gives_zeroFloorSub {x y : U256} : Gives (zeroFloorSub x y) fun c => c.val = x.val - y.val := by
  unfold zeroFloorSub
  split
  · exact Gives.sub.mono fun _ h => h.2
  · rename_i h
    exact .done (Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)).symm

instance {a b : U256} : Quiet (add128 a b) := by unfold add128; infer_instance
instance {a : U256} : Quiet (toUint128 a) := by unfold toUint128; infer_instance
instance {a b : U256} : Quiet (zeroFloorSub a b) := by unfold zeroFloorSub; infer_instance
instance {a b c : U256} : Quiet (mulDivDown a b c) := by unfold mulDivDown; infer_instance
instance {a b c : U256} : Quiet (mulDivUp a b c) := by unfold mulDivUp; infer_instance
instance {a b : U256} : Quiet (wMulDown a b) := by unfold wMulDown; infer_instance
instance {a b : U256} : Quiet (wDivDown a b) := by unfold wDivDown; infer_instance
instance {a b : U256} : Quiet (wDivUp a b) := by unfold wDivUp; infer_instance
instance {a b : U256} : Quiet (wTaylorCompounded a b) := by unfold wTaylorCompounded; infer_instance
instance {a b c : U256} : Quiet (toSharesDown a b c) := by unfold toSharesDown; infer_instance
instance {a b c : U256} : Quiet (toSharesUp a b c) := by unfold toSharesUp; infer_instance
instance {a b c : U256} : Quiet (toAssetsDown a b c) := by unfold toAssetsDown; infer_instance
instance {a b c : U256} : Quiet (toAssetsUp a b c) := by unfold toAssetsUp; infer_instance
instance : Quiet now := by unfold now timestamp; infer_instance
instance : Quiet now128 := by unfold now128 timestamp; infer_instance
instance {m : At Market} : Quiet (Market.state m) := by unfold Market.state; infer_instance
instance {a : U256} : Quiet (incentive a) := by unfold incentive; infer_instance
instance {p : MarketParams} {m : At Market} {q : At Position} {a b : U256} : Quiet (healthyAt p m q a b) := by
  unfold healthyAt; infer_instance
instance {a b : Address} : Quiet (senderAuthorized a b) := by unfold senderAuthorized; infer_instance
instance : Quiet onlyOwner := by unfold onlyOwner; infer_instance
instance {d e : List Nat} : Quiet (answered d e) := by unfold answered; infer_instance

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

private theorem named (cd : TxCall) (p : MarketParams) :
    keccakOf cd.toCall [(p.loanToken.val,0,32), (p.collateralToken.val,0,32), (p.oracle.val,0,32), (p.irm.val,0,32),
      (p.lltv.val,0,32)] = idOf cd p := rfl
private theorem word (cd : TxCall) (p : MarketParams) : (Word256.ofNat (idOf cd p) : Bytes32).val = idOf cd p :=
  Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
theorem position_lt (cd : TxCall) (id who : Nat) : positionAt cd id who < W := Nat.mod_lt _ (by decide)

namespace Does
variable {β : Type} {w : Watch} {cd : TxCall} {T : β → Own → Prop} {I P : Own → Prop} {m q : Nat}
    {R : Nat → Nat → Prop}
  {v : U256}

theorem atId {p : MarketParams} {f : Bytes32 → Tx β} (g : Does I cd P (f (Word256.ofNat (idOf cd p))) T) :
    Does I cd P (p.id >>= f) T := by
  simp only [MarketParams.id, Core.hashPacked, Tx.bind_assoc]
  exact g
theorem atMarket {p : MarketParams} {f : At Market → Tx β} (g : Does I cd P (f ⟨marketAt cd (idOf cd p)⟩) T) :
    Does I cd P (liftM (Morpho.market.at (Word256.ofNat (idOf cd p))) >>= f) T := by
  rw [← word] at g; exact g
theorem atPosition {p : MarketParams} {who : Address} {f : At Position → Tx β}
    (g : Does I cd P (f ⟨positionAt cd (idOf cd p) who.val⟩) T) :
    Does I cd P (liftM (Morpho.position.at (Word256.ofNat (idOf cd p)) who) >>= f) T := by
  rw [← word] at g; exact g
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
  all_goals tx_vc [Does.atId ?_, Does.atMarket ?_, Does.atPosition ?_, Does.atParams ?_, Does.free first ?_,
    Does.free (params _ (by decide)) ?_, Does.getBorrow fun _ => ?_, Does.getSupply fun _ => ?_,
    Does.setBorrow ap spot ?_, Does.setSupply ap spot ?_, Does.setBorrowShares ap spot ?_,
    Does.setSupplyShares ap spot ?_, Does.setUpdate ap spot ?_, Does.setFee ap spot ?_,
    Does.setShares (far _) (position_lt ..) ?_, Does.setDebt (far _) ?_, Does.setCollateral (far _) ?_,
    Does.gives gives_add128 fun _ _ => ?_, Does.gives gives_toUint128 fun _ _ => ?_,
    Does.gives gives_zeroFloorSub fun _ _ => ?_, Does.outside ?_ fun _ => ?_, Does.logged ?_,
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
  refine .assoc (.gives Gives.add fun next more => .assoc (.req fun _ => .assoc (.assoc ?_)))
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

/-- The market that the first five words of the calldata name, as each method
    on a market takes it. -/
def paramsOf (cd : TxCall) : MarketParams :=
  ⟨Address.ofWord (cd.toCall 4),Address.ofWord (cd.toCall 36),Address.ofWord (cd.toCall 68),
      Address.ofWord (cd.toCall 100),
    Word256.read cd.toCall 132⟩

/-- What the theorem asks of a call. The slots that its own calldata names are
    the watched ones or none of them, and the watched owner did not send it.
    Nothing is asked of its arguments, its value or the state. The slots are a
    few hashes of the calldata but for `positions`: that one is asked of every
    account, 2^160 of them, and not only of those that the call names. It says
    that no position of the market lies on a watched slot. -/
structure Clean (w : Watch) (cd : TxCall) : Prop where
  market : w.Spot (marketAt cd (idOf cd (paramsOf cd)))
  positions : ∀ who : Address, ∀ i, i < 2 → w.Free (wadd (positionAt cd (idOf cd (paramsOf cd)) who.val) i)
  params : ∀ i, i < 5 → w.Free (wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i)
  irm : w.Free (hashPair cd (Address.ofWord (cd.toCall 4)).val 4)
  lltv : w.Free (hashPair cd (cd.toCall 4) 5)
  own : w.Free (allowedAt cd (Address.ofWord cd.sender).val (Address.ofWord (cd.toCall 4)).val)
  signed : w.Free (allowedAt cd (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val)
  nonce : nonceAt cd (Address.ofWord (cd.toCall 4)).val = w.nonce ∨
      w.Free (nonceAt cd (Address.ofWord (cd.toCall 4)).val)
  owner : ∀ o, w.owner = some o → Address.ofWord cd.sender ≠ o

private theorem market_args {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam}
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

private theorem one_address {cd : TxCall} {n : Nat} {ps : List ABI.AbiParam} {xs : ABI.ParamsType (.address :: ps)}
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
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro _ xs dec
  · change Run.wp _ ((supply _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.supply _ _ _ _) i
  · change Run.wp _ ((withdraw _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.withdraw _ _ _ _) i
  · change Run.wp _ ((borrow _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.borrow _ _ _ _) i
  · change Run.wp _ ((repay _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.repay _ _ _ _) i
  · change Run.wp _ ((External.quiet (supplyCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.supplyCollateral _ _ _) i
  · change Run.wp _ ((External.quiet (withdrawCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact Does.silent (market.withdrawCollateral _ _ _) i
  · change Run.wp _ ((liquidate _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact Does.whole (market.liquidate _ _ _ _) i
  · exact Does.silent (market.flashLoan _ _ _) i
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
    dsimp only [External.method, External.run]
    exact Does.reads i
end

/-! ### Every call, and every call that it leads to -/

/-- The entry, for the calls that `ok` picks. The others do nothing. -/
def calls (ok : TxCall → Bool) (cd : TxCall) (s : Own) : Run := cond (ok cd) (dispatch cd s) .halts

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
theorem kept {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves (Sound w)) := by
  refine Run.wp_reentered (Sound.same ap) (fun cd s i => ?_) (call_keeps ap c i)
  unfold calls
  cases e : ok cd
  · trivial
  · exact call_keeps ap (clean cd e) i

/-- No call of Morpho, and no call that one of its callees makes to it
    meanwhile, leaves a market that owes more than it was supplied with. -/
theorem solvent {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s)
      (Leaves fun t => borrowAssets t w.market ≤ supplyAssets t w.market) :=
  Run.wp_mono (fun _ _ _ h => h) (fun x h => by cases x <;> first | exact h.covered | trivial)
      (kept ap ok clean cd s c i)

/-! ### Who may do what -/

/-- The five methods of the owner revert for everybody else, in any state and
    whatever the arguments are. -/
theorem owner_only (cd : TxCall) (s : Own) (other : Address.ofWord cd.sender ≠ ownerOf s) :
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
  exact ⟨fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ _ => Ran.stopped no⟩

/-- The caller is `who`, or `who` lets it act for it. -/
def Trusted (cd : TxCall) (s : Own) (who : Address) : Prop :=
  Address.ofWord cd.sender = who ∨ s.slot (allowedAt cd who.val (Address.ofWord cd.sender).val) % W = 1

/-- `P` holds of the state that a call leaves, if it returns. -/
def Returned (P : Own → Prop) : Resolved → Prop
  | .returns _ t => P t
  | _ => True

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
private theorem reading [q : Quiet x] {k : α → Tx (List Nat)} (h : ∀ a, Run.wp allowed (k a cd s) (Returned P)) :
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
theorem strangers (allowed : Allowed) (cd : TxCall) (s : Own) (who : Address) (no : ¬ Trusted cd s who) :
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

/-- What an account owes, rounded up. -/
def debt (s : Own) (m q : Nat) : Nat :=
  (borrowShares s q * (borrowAssets s m + 1) + (borrowTotal s m + 1000000 - 1)) / (borrowTotal s m + 1000000)

/-- What its collateral lets an account owe, at a price with 36 decimals and a
    limit with 18. -/
def limit (s : Own) (q price lltv : Nat) : Nat :=
  collateral s q * price / 1000000000000000000000000000000000000 * lltv / 1000000000000000000

/-- `_isHealthy` of the original. -/
def Healthy (s : Own) (m q price lltv : Nat) : Prop := borrowShares s q = 0 ∨ debt s m q ≤ limit s q price lltv

/-- Callees that leave the storage of Morpho as it is, and an oracle that
    answers `price` where it answers. -/
def Quoted (oracle : Address) (price : Nat) : Allowed := fun q s a => (s.after q a).slot = s.slot ∧
  match q, a with
  | .static to _ _, r => to = oracle.val → r.1 = true → replyAt r.2 0 = price
  | _, _ => True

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

private theorem gives_toAssetsUp {x a n : U256} :
    Gives (toAssetsUp x a n) fun c => c.val = (x.val * (a.val + 1) + (n.val + 1000000 - 1)) / (n.val + 1000000) :=
  Gives.add.bind fun _ e => Gives.add.bind fun _ f => by
    rename_i y z
    have := Gives.mulDivUp (a := x) (b := y) (c := z)
    rw [e, f] at this
    exact this

/-- The word that an action gives, under what is known of it. -/
private theorem given {α : Type} {allowed : Allowed} {x : Tx α} {φ : α → Prop} {k : α → Tx (List Nat)} (g : Gives x φ)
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
  refine given gives_toAssetsUp fun owed e1 => ?_
  refine Ran.wp (v := ⟨collateral s q,Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩) rfl ?_
  refine given Gives.mulDivDown fun value e2 => given Gives.mulDivDown fun most e3 => ?_
  have same : decide (owed ≤ most) = decide (debt s m q ≤ limit s q unit.val p.lltv.val) := by
    have a : owed.val = debt s m q := by rw [e1, e]; rfl
    have b : most.val = limit s q unit.val p.lltv.val := by rw [e3, e2]; rfl
    exact decide_eq_decide.mpr (by rw [← a, ← b]; exact Iff.rfl)
  rw [Tx.pure_bind, same]
  exact h
end

section
variable {cd : TxCall} {s : Own} {p : MarketParams} {who : Address}
private theorem at_id : p.id cd s = .pure (Word256.ofNat (idOf cd p)) s := by
  unfold MarketParams.id Core.hashPacked; rfl
private theorem at_market : (liftM (Morpho.market.at (Word256.ofNat (idOf cd p))) : Tx _) cd s = .pure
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
theorem borrow_healthy (cd : TxCall) (s : Own) (p : MarketParams) (a n : U256) (who to : Address) (price : Nat)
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

theorem withdrawCollateral_healthy (cd : TxCall) (s : Own) (p : MarketParams) (a : U256) (who to : Address)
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

/-- Interest was accrued in this block already. -/
def Current (cd : TxCall) (s : Own) (m : Nat) : Prop := lastUpdate s m = cd.blockCtx.timestamp % W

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
theorem healthy_stays (cd : TxCall) (s : Own) (p : MarketParams) (who : Address) (a n : U256) (d : CallBytes)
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

def Pays (oracle : Address) (price : Nat) : Allowed := fun q s a => (s.after q a).slot = s.slot ∧
  match q, a with
  | .codeSize _, n => n % W ≠ 0
  | .call .., .ok data _ _ => data.length = 32 ∧ replyAt data 0 = 1
  | .call .., .failed _ => False
  | .static to _ _, r => to = oracle.val → r.1 = true ∧ r.2.length = 32 ∧ replyAt r.2 0 = price
  | _, _ => True

/-- There are such answers, so what is proved of them says something. -/
theorem pays_answers (oracle : Address) (price : Nat) (lt : price < W) (s : Own) :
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

/-- The largest `uint128`. -/
abbrev TOP : Nat := 340282366920938463463374607431768211455
private theorem top_lt {n : Nat} (h : n ≤ TOP) : n < W := Nat.lt_of_le_of_lt h (by decide)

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

/-- The market exists. -/
def Exists (s : Own) (m : Nat) : Prop := lastUpdate s m ≠ 0

/-- The slots that a call on the market at `m` and the account at `q` moves. -/
def Apart (m q : Nat) : Prop := [m, wadd m 1, wadd m 2, q, wadd q 1].Pairwise (· ≠ ·)

/-- A field of a market or of a position as a word. -/
private abbrev half (n : Nat) (h : n ≤ TOP) : U256 := ⟨n,top_lt h⟩
private theorem supplyAssets_le (s : Own) (m : Nat) : supplyAssets s m ≤ TOP := Nat.and_le_right
private theorem supplyTotal_le (s : Own) (m : Nat) : supplyTotal s m ≤ TOP := Nat.and_le_right
private theorem borrowAssets_le (s : Own) (m : Nat) : borrowAssets s m ≤ TOP := Nat.and_le_right
private theorem borrowTotal_le (s : Own) (m : Nat) : borrowTotal s m ≤ TOP := Nat.and_le_right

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

/-- The shares that `assets` buy: rounded down. -/
def sharesFor (s : Own) (m assets : Nat) : Nat := assets * (supplyTotal s m + 1000000) / (supplyAssets s m + 1)

/-- A supply goes through once the market exists and the totals have room for
    it. The account gets what the assets buy, and the market gets both. For a
    block where interest was accrued already, and without a callback. -/
theorem supply_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who : Address) (d : CallBytes)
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
  refine Ran.wp (ran_toUint128 (show minted ≤ TOP by omega)) (Ran.wp (ran_add128 fits2) (Ran.wp (Ran.pack live fits2) ?_))
  refine Ran.wp (ran_toUint128 (show assets.val ≤ TOP by omega)) (Ran.wp (ran_add128 fits1) (Ran.wp (Ran.pack live fits1) ?_))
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

/-- The shares that `assets` cost: rounded up. -/
def sharesOf (total shares assets : Nat) : Nat := (assets * (shares + 1000000) + (total + 1 - 1)) / (total + 1)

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
theorem withdraw_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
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
theorem repay_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who : Address) (d : CallBytes)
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
theorem setOwner_returns (cd : TxCall) (s : Own) (new : Address) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : new ≠ ownerOf s) :
    ∃ t, setOwner new cd s = .pure () t ∧ ownerOf t = new := by
  unfold setOwner onlyOwner
  simp only [Tx.bind_assoc]
  rw [Ran.next (v := cd.sender) (t := s) rfl, Ran.next (v := ownerOf s) (t := s) rfl,
    Ran.next (Ran.passes (decide_eq_true by_)), Ran.next (v := ownerOf s) (t := s) rfl,
    Ran.next (Ran.passes (decide_eq_true other))]
  refine ⟨_,(Ran.next (Ran.store live)).trans (Ran.log live),?_⟩
  simp only [ownerOf, tx_frame]

theorem setOwner_goes (allowed : Allowed) (cd : TxCall) (s : Own) (new : Address) (live : cd.static = false)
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
private theorem irm_zero {a : Address} (h : a.val = 0) : a = 0 := by
  cases a; cases h; rfl

/-- Anybody can make a market without a rate model that the owner has allowed.
    It starts empty, as `fresh` says. -/
theorem createMarket_goes (allowed : Allowed) (cd : TxCall) (s : Own) (p : MarketParams) :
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
  refine Ran.wp (v := decide (s.slot (hashPair cd p.lltv.val 5) % W = 1)) rfl (Ran.wp (Ran.passes (decide_eq_true on2)) ?_)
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
  refine Ran.wp (Ran.store live) (Ran.wp (Ran.store live) (Ran.wp (Ran.store live) (Ran.wp (Ran.store live) (Ran.wp (Ran.store live)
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
theorem borrow_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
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
    refine Ran.wp ran_borrowAssets (Ran.wp (v := half _ (supplyAssets_le u m)) rfl (Ran.wp (Ran.passes (decide_eq_true ?_)) ?_))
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

/-! ### Signatures -/

/-- The runtime with the domain separator that its constructor wrote after it. -/
def Deployed (cd : TxCall) (separator : Bytes32) : Prop :=
  cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ wordsBytes [separator.val]

/-- What an authorization is signed as (EIP-712). -/
def signedAs (cd : TxCall) (separator : Bytes32) (a : Authorization) : Nat :=
  keccakOf cd.toCall [(0x1901,30,2), (separator.val,0,32), (keccakOf cd.toCall [(AUTHORIZATION_TYPEHASH,0,32),
    (a.authorizer.val,0,32), (a.authorized.val,0,32), (boolWord a.isAuthorized,0,32), (a.nonce.val,0,32),
    (a.deadline.val,0,32)],0,32)]

/-- An authorization by signature that goes through came in time, with the
    nonce of the account and a signature from which ecrecover takes the
    account. The nonce is one higher afterwards and the flag is as signed, so
    the same signature does not go through again. -/
theorem signature_result (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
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

/-! ### What stays as it is -/

/-- Before the first market is made the invariant holds: the storage is empty
    but for the owner in slot 0. -/
theorem fresh {w : Watch} (ap : w.Apart) (s : Own) (empty : ∀ q, q ≠ 0 → s.slot q = 0) (none : w.least = 0)
    (o : ∀ o, w.owner = some o → ownerOf s = o) : Sound w s := by
  refine ⟨?_,none ▸ Nat.zero_le _,o⟩
  have one : s.slot (Market.totalBorrowAssets w.market) = 0 := empty _ (ap.owner 1 (by decide))
  unfold borrowAssets
  rw [one]
  exact Nat.zero_le _

/-- The constructor leaves just that, with the account that its first word
    names as the owner. -/
theorem created {w : Watch} (ap : w.Apart) (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own)
    (empty : ∀ q, s.slot q = 0) (none : w.least = 0) (o : ∀ o, w.owner = some o → Address.ofWord (wordAt args 0) = o) :
    Run.wp allowed (create image args cd s) (Leaves (Sound w)) := by
  have left {t : Own} (h : Sound w t) (bs : List Nat) : Run.wp allowed (output bs t) (Leaves (Sound w)) := by
    unfold output; split <;> exact h
  have arg {i : Nat} {k : U256 → Tx (List Nat)} {post : Resolved → Prop} :
      Run.wp allowed ((codeArg args i >>= k) cd s) post ↔
        Run.wp allowed (k ⟨wordAt args i,Kernel.loadWord_lt _ _⟩ cd s) post := Iff.rfl
  unfold create Constructor.unpaid Constructor.addr construct Morpho.owner.set SetOwner.emit
  simp only [Tx.bind_assoc, tx_wp, Tx.pure_bind, arg]
  intro _ fits _ _ _
  refine left (fresh ap _ (fun q ne => ?_) none fun a is => ?_) _
  · simp only [ne, tx_frame]
    exact empty q
  · rw [← o a is]
    simp only [ownerOf, tx_frame]
    exact congrArg Address.ofWord (Nat.mod_eq_of_lt (Nat.lt_of_le_pred (by decide) fits))

/-- The nonce of an account never falls, whatever is called meanwhile. -/
theorem nonce_rises {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => s.slot w.nonce % W ≤ t.slot w.nonce % W) := by
  have to {cd} (c : Clean w cd) : Clean {w with least := s.slot w.nonce % W} cd := ⟨c.1,c.2,c.3,c.4,c.5,c.6,c.7,
      c.8,c.9⟩
  have := kept (w := {w with least := s.slot w.nonce % W}) ⟨ap.1,ap.2,ap.3,ap.4⟩ ok (fun cd h =>
      to (clean cd h)) cd s (to c)
    ⟨i.covered,Nat.le_refl _,i.owned⟩
  exact Run.wp_mono (fun _ _ _ h => h) (fun x h => by cases x <;> first | exact h.used | trivial) this

/-- Who owns Morpho stays the owner through every call that others make. -/
theorem owner_stays {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) (o : Address) (is : w.owner = some o) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => ownerOf t = o) :=
  Run.wp_mono (fun _ _ _ h => h) (fun x h => by cases x <;> first | exact h.owned o is | trivial)
      (kept ap ok clean cd s c i)

/-! ### Of the deployed code -/

/-- What a call of a method has to look like: its selector, no ether and at
    least the words of its arguments. Bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector words : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  free : callValue cd.toCall = 0
  size : 4 + 32 * words ≤ dataSize cd.toCall

/-- The first five words of the calldata are a market. -/
def Named (cd : TxCall) : Prop :=
  cd.toCall 4 < 2^160 ∧ cd.toCall 36 < 2^160 ∧ cd.toCall 68 < 2^160 ∧ cd.toCall 100 < 2^160

/-- The deployed code keeps the invariant, whoever calls it with whatever, and
    whoever its callees call it for. -/
theorem runtime_kept {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator) (c : Clean w cd) (i : Sound w s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok)) (Leaves (Sound w)) :=
  ⟨_,Verified.bytecode _ rfl cd s own,kept ap ok clean cd s c i⟩

theorem runtime_setOwner (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator)
    (h : CallOf cd 0x13af4035 1) (new : cd.toCall 4 < 2^160) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : Address.ofWord (cd.toCall 4) ≠ ownerOf s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed fun r =>
      ∃ t, r = .returns [] t ∧ ownerOf t = Address.ofWord (cd.toCall 4) := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[13]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := External.quiet (setOwner (Address.ofWord (cd.toCall 4)))) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address new]
      rfl)]
  exact setOwner_goes allowed cd s _ live by_ other

private theorem read_address {α : Type} {x : Nat} (h : x < 2^160) (k : Nat → May α) :
    (Prelude.checkedAddress x).bind k = k x := by rw [External.checked_address h]; rfl

/-- The code of Morpho, called with `createMarket`. -/
theorem runtime_createMarket (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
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
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[9]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size (f := External.quiet (createMarket (paramsOf cd)))
    (by
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.2.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.2.2 _).trans ?_)
      rfl)]
  exact createMarket_goes allowed cd s p apart live irm on1 on2 new

/-- The code of Morpho, called with `borrow` for an amount of assets. -/
theorem runtime_borrow (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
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
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[2]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size (f := borrow (paramsOf cd) assets 0 who
        (Address.ofWord (cd.toCall 260)))
    (by
      rw [← exact_]
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.2.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.2.2 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address h1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address h2 _).trans ?_)
      rfl)]
  exact borrow_goes cd s p assets who _ price lt apart live made same some_ to_ may f0 f1 f2 free g1 g2 g3 ok

/-- The code of Morpho, called with `withdraw` for an amount of assets. -/
theorem runtime_withdraw (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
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
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[1]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size (f := withdraw (paramsOf cd) assets 0 who
        (Address.ofWord (cd.toCall 260)))
    (by
      rw [← exact_]
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.2.1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address named.2.2.2 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address h1 _).trans ?_)
      refine Eq.trans (show _ = (Prelude.checkedAddress _).bind _ from rfl) ((read_address h2 _).trans ?_)
      rfl)]
  exact withdraw_goes cd s p assets who _ o price apart live made same some_ to_ may f0 has all free

/-! ### The premises on slots hold together -/

/-- A hash for this check alone: of a pair it keeps the second word. -/
private def toy (bs : List Nat) : Nat := 100 + 10 * beNat (bs.drop 32) 0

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
theorem premises_hold : ∃ w : Watch, w.Apart ∧ ∀ cd : TxCall, cd.chain.hash = toy →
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

/-! ### A loan that goes through

`borrow_goes` has many premises. Here is a state in which all of them hold: a
market with 100 tokens supplied and 50 borrowed, one of these by an account
that has put up ten tokens of collateral, each as dear as a loan token. It
borrows one more. The hash is `toy` again. -/

private def E18 : Nat := 1000000000000000000

private def lent : Own where
  store.slot q :=
    if q = 130 then 100 * E18 + 100 * E18 * 1000000 * 2^128
    else if q = 131 then 50 * E18 + 50 * E18 * 1000000 * 2^128
    else if q = 132 then 1000
    else if q = 1301 then E18 * 1000000 + 10 * E18 * 2^128
    else 0
  store.temp _ := 0
  store.balance := 0
  logs := []

private def borrower : TxCall where
  data _ := 0
  size := 0
  value := 0
  chain.hash := toy
  caller := 1
  static := false
  self := 2
  blockCtx := ⟨1000,1,1,0,0,0,0,1,0,0,fun _ => 0,fun _ => 0,0⟩

/-- The loan token, the collateral, the oracle and the rate model, and a limit
    of 80%. -/
private def pair : MarketParams := ⟨⟨16,by decide⟩,⟨17,by decide⟩,⟨18,by decide⟩,⟨19,by decide⟩,
  ⟨800000000000000000,by decide⟩⟩

/-- The premises of `borrow_goes` hold together: here the loan goes through. -/
theorem borrow_premises : Run.wp (Pays ⟨18,by decide⟩ (E18 * E18))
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

/-! ### Axioms -/

/-- info: 'MorphoSpec.kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kept

/-- info: 'MorphoSpec.solvent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solvent

/-- info: 'MorphoSpec.nonce_rises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nonce_rises

/-- info: 'MorphoSpec.owner_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_stays

/-- info: 'MorphoSpec.fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fresh

/-- info: 'MorphoSpec.created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms created

/-- info: 'MorphoSpec.premises_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms premises_hold

/-- info: 'MorphoSpec.owner_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_only

/-- info: 'MorphoSpec.strangers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms strangers

/-- info: 'MorphoSpec.signature_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms signature_result

/-- info: 'MorphoSpec.borrow_healthy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms borrow_healthy

/-- info: 'MorphoSpec.withdrawCollateral_healthy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdrawCollateral_healthy

/-- info: 'MorphoSpec.healthy_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms healthy_stays

/-- info: 'MorphoSpec.pays_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pays_answers

/-- info: 'MorphoSpec.supply_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms supply_goes

/-- info: 'MorphoSpec.withdraw_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_goes

/-- info: 'MorphoSpec.borrow_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms borrow_goes

/-- info: 'MorphoSpec.borrow_premises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms borrow_premises

/-- info: 'MorphoSpec.repay_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repay_goes

/-- info: 'MorphoSpec.createMarket_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms createMarket_goes

/-- info: 'MorphoSpec.setOwner_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setOwner_returns

/-- info: 'MorphoSpec.setOwner_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setOwner_goes

/-- info: 'MorphoSpec.runtime_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_kept

/-- info: 'MorphoSpec.runtime_createMarket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_createMarket

/-- info: 'MorphoSpec.runtime_withdraw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_withdraw

/-- info: 'MorphoSpec.runtime_borrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_borrow

/-- info: 'MorphoSpec.runtime_setOwner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_setOwner

end MorphoSpec
