-- SPDX-License-Identifier: GPL-2.0-or-later
/- What is proved of Morpho Blue beyond what its code computes. Main.lean is
   the subject, and Statements.lean carries a claim about `dispatch` to the
   bytecode, as `runtime_claim` and the other theorems named `runtime_` show.

   Every call: `kept`, `solvent`, `nonce_rises` and `owner_stays` hold for any
   calldata and whatever the callees answer. They assume `Reentered`: a callee
   changes the storage of Morpho only by calling Morpho, to any depth, and each
   of these calls is `Clean`. `fresh` and `created` say where this starts.
   Every call, for a finite list of accounts: under the heading "The rules, for
   every call" the totals, the sums of the shares, the fee, the limits and what
   strangers cannot do to an account, named as the rules that Certora proves of
   the original. README.md says rule by rule where the two differ. Each call
   has to meet the `Site`, a few hashes of its calldata.
   `call_effects` goes through the methods once for all of them.
   Who may: `owner_only`, `strangers` and `signature_result`.
   Health: `borrow_healthy`, `withdrawCollateral_healthy` and `healthy_stays`.
   What goes through: the theorems named `_goes`, and
   `canWithdrawCollateralAll`. In `borrow_premises` all that `borrow_goes`
   asks for holds.
   What is refused, with its message: the theorems named `_refuses`, seven of
   them once more of the deployed bytes, as `runtime_withdraw_refuses` is.

   Not proved here: `Reentered` of the EVM, which the EthLib bridge replaces for
   `solid_upheld`, that Keccak-256 keeps the slots at hand
   apart, which the theorems ask for by name (`Apart`, `Clean`, `Meets`),
   anything of gas, and that the tokens hold what the totals say. -/
import Statements
import Tarn.Tx.DynamicProof
import Tarn.Tx.Spec.Apart
import Tarn.Tx.Spec.Backed
import Tarn.Tx.Spec.Invariant
import Tarn.Tx.Spec.Methods
import Tarn.Tx.Spec.Upholds

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx Tarn.Surface

/-! ### `extSloads` only reads -/

/-- So does a loop whose turns only read, with what comes after it. -/
private instance loop_reads {σ : Type} {n : Nat} {pos : 0 < 1} {init : σ} {f : Nat → σ → Tx (ForInStep σ)}
    {k : σ → Tx (List Nat)} [turn : ∀ i a, OnlyReads (f i a)] [rest : ∀ a, OnlyReads (k a)] :
    OnlyReads (forIn (m := Tx) (Std.Legacy.Range.mk 0 n 1 pos) init f >>= k) := ⟨fun cd s => by
  rw [Link.range]
  suffices ∀ r a, (∃ b, True ∧ Link.loopFrom n (fun i a next => f i a >>= Link.settle next k) k cd r a s = .pure b s) ∨
      (∃ e, Link.loopFrom n (fun i a next => f i a >>= Link.settle next k) k cd r a s = .reverts e) ∨
      Link.loopFrom n (fun i a next => f i a >>= Link.settle next k) k cd r a s = .halts from this n init
  intro r
  induction r with
  | zero => exact fun a => (rest a).ends cd s
  | succ r ih =>
    intro a
    rw [Link.loopFrom, Tx.bind_apply]
    rcases (turn (n - min (r+1) n) a).ends cd s with ⟨b,_,e⟩ | ⟨_,e⟩ | e <;> rw [e]
    · cases b with
      | done b => exact (rest b).ends cd s
      | yield b => exact ih b
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inr rfl)⟩

private instance answer_reads {ws : List Nat} : OnlyReads (returnBytes (encoded [.ofWords ws])) := ⟨fun _ s => by
  have whole : (encoded [.ofWords ws]).length % 32 = 0 := by
    rw [array_answer, wordsBytes_length]
    exact Nat.mul_mod_right ..
  exact .inl ⟨_,trivial,ite_eq_left whole⟩⟩

private instance extSloads_reads {slots : CallArray Bytes32} : OnlyReads (extSloads slots) := by
  unfold extSloads
  infer_instance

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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro _ xs dec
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
  (kept ap ok clean cd s c i).leaves fun _ h => h.covered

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
  exact ⟨fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ => Ran.stopped no,fun _ => Ran.stopped no,
    fun _ _ => Ran.stopped no⟩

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

private theorem yields_toAssetsUp {x a n : U256} :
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
theorem withdrawCollateral_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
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
theorem canWithdrawCollateralAll (cd : TxCall) (s : Own) (p : MarketParams) (who to : Address) (o : Address)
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
theorem created {w : Watch} (ap : w.Apart) (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own)
    (empty : ∀ q, s.slot q = 0) (none : w.least = 0) (o : ∀ o, w.owner = some o → Address.ofWord (wordAt args 0) = o) :
    Run.wp allowed (create image args cd s) (Leaves (Sound w)) :=
  construct_leaves allowed image args cd s empty fun t rest is => fresh ap t rest none fun a e => is.trans (o a e)

/-- The nonce of an account never falls, whatever is called meanwhile. -/
theorem nonce_rises {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => s.slot w.nonce % W ≤ t.slot w.nonce % W) := by
  have to {cd} (c : Clean w cd) : Clean {w with least := s.slot w.nonce % W} cd := ⟨c.1,c.2,c.3,c.4,c.5,c.6,c.7,
      c.8,c.9⟩
  have := kept (w := {w with least := s.slot w.nonce % W}) ⟨ap.1,ap.2,ap.3,ap.4⟩ ok (fun cd h =>
      to (clean cd h)) cd s (to c)
    ⟨i.covered,Nat.le_refl _,i.owned⟩
  exact this.leaves fun _ h => h.used

/-- Who owns Morpho stays the owner through every call that others make. -/
theorem owner_stays {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) (o : Address) (is : w.owner = some o) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => ownerOf t = o) :=
  (kept ap ok clean cd s c i).leaves fun _ h => h.owned o is

/-! ### What a call does to the storage

`kept` follows one pair of totals through the methods. This goes through them
once more for all words of a market and of the account that a method works for.
`call_effects` then has the invariants of a market from what they say of one
`Effect`, a claim about states alone. -/

def feeOf (s : Own) (m : Nat) : Nat := Market.fee.of (s.slot (Market.fee m) % W)
def recipientOf (s : Own) : Address := Address.ofWord (s.slot 1 % W)

/-- The words of a market and of one position in it. -/
structure Book where
  supplyAssets : Nat
  supplyTotal : Nat
  borrowAssets : Nat
  borrowTotal : Nat
  lastUpdate : Nat
  fee : Nat
  supplyShares : Nat
  borrowShares : Nat
  collateral : Nat

def bookOf (s : Own) (m q : Nat) : Book :=
  ⟨supplyAssets s m,supplyTotal s m,borrowAssets s m,borrowTotal s m,lastUpdate s m,feeOf s m,
    supplyShares s q,borrowShares s q,collateral s q⟩

/-- The account that a call names, for the seven methods that name one beside a
    market. -/
def accountOf (cd : TxCall) : Option Address :=
  let method := Prelude.selector cd.toCall
  if method = 0xa99aad89 ∨ method = 0x5c2bea49 ∨ method = 0x50d8cd4b ∨ method = 0x20b76e81 then
    some (Address.ofWord (cd.toCall 228))
  else if method = 0x238d6579 ∨ method = 0x8720316d then some (Address.ofWord (cd.toCall 196))
  else if method = 0xd8eabcb8 then some (Address.ofWord (cd.toCall 164))
  else none

/-- What `setAuthorizationWithSig` takes, and the separator that it hashes: the
    word after the runtime in the account. -/
def authorizationOf (cd : TxCall) : Authorization :=
  ⟨Address.ofWord (cd.toCall 4),Address.ofWord (cd.toCall 36),decide (cd.toCall 68 = 1),Word256.read cd.toCall 100,
    Word256.read cd.toCall 132⟩
def separatorOf (cd : TxCall) : Bytes32 := ⟨wordAt (ownData 1 cd) 0,Kernel.loadWord_lt _ _⟩

/-- The call carries a signature of the account whose authorization it sets. -/
def Signed (cd : TxCall) : Prop :=
  precompileWord cd.toCall .ecRecover ([signedAs cd (separatorOf cd) (authorizationOf cd),cd.toCall 164,cd.toCall 196,
    cd.toCall 228].flatMap wordBytes) = some (authorizationOf cd).authorizer.val

/-- What interest does to the books of a market and of the fee recipient. -/
structure Accrued (b b' : Book) : Prop where
  assets : b'.supplyAssets + b.borrowAssets = b.supplyAssets + b'.borrowAssets ∧ b.borrowAssets ≤ b'.borrowAssets
  shares : b'.supplyTotal + b.supplyShares = b.supplyTotal + b'.supplyShares ∧ b.supplyShares ≤ b'.supplyShares
  same : b'.borrowTotal = b.borrowTotal ∧ b'.fee = b.fee ∧ b'.borrowShares = b.borrowShares
      ∧ b'.collateral = b.collateral

/-- What a method does to the books of a market and of the account `who`, after
    interest. `seen` is the state when the method checked who calls it: a rate
    model is asked after that. A sum of shares moves with those of `who`. -/
inductive Change (cd : TxCall) (seen : Own) (who : Address) (b b' : Book) : Prop
  | supplied (more : b.supplyAssets ≤ b'.supplyAssets ∧ b.supplyShares ≤ b'.supplyShares)
      (sum : b'.supplyTotal + b.supplyShares = b.supplyTotal + b'.supplyShares)
      (same : b'.borrowAssets = b.borrowAssets ∧ b'.borrowTotal = b.borrowTotal ∧ b'.fee = b.fee ∧
        b'.borrowShares = b.borrowShares ∧ b'.collateral = b.collateral)
  | withdrawn (may : Trusted cd seen who) (left : b.borrowAssets ≤ b'.supplyAssets)
      (sum : b'.supplyTotal + b.supplyShares = b.supplyTotal + b'.supplyShares)
      (same : b'.borrowAssets = b.borrowAssets ∧ b'.borrowTotal = b.borrowTotal ∧ b'.fee = b.fee ∧
        b'.borrowShares = b.borrowShares ∧ b'.collateral = b.collateral)
  | borrowed (may : Trusted cd seen who) (left : b'.borrowAssets ≤ b.supplyAssets)
      (sum : b'.borrowTotal + b.borrowShares = b.borrowTotal + b'.borrowShares)
      (same : b'.supplyAssets = b.supplyAssets ∧ b'.supplyTotal = b.supplyTotal ∧ b'.fee = b.fee ∧
        b'.supplyShares = b.supplyShares ∧ b'.collateral = b.collateral)
  | repaid (less : b'.borrowAssets ≤ b.borrowAssets ∧ b'.borrowShares ≤ b.borrowShares)
      (sum : b'.borrowTotal + b.borrowShares = b.borrowTotal + b'.borrowShares)
      (same : b'.supplyAssets = b.supplyAssets ∧ b'.supplyTotal = b.supplyTotal ∧ b'.fee = b.fee ∧
        b'.supplyShares = b.supplyShares ∧ b'.collateral = b.collateral)
  | pledged (more : b.collateral ≤ b'.collateral) (same : {b with collateral := b'.collateral} = b')
  | released (may : Trusted cd seen who) (same : {b with collateral := b'.collateral} = b')
  /-- Of an account that owes something. What is written off is lost to those
      who supplied. -/
  | liquidated (called : Prelude.selector cd.toCall = 0xd8eabcb8) (owes : b.borrowShares ≠ 0)
      (less : b'.borrowShares ≤ b.borrowShares)
      (lost : b'.borrowAssets + b.supplyAssets ≤ b.borrowAssets + b'.supplyAssets)
      (sum : b'.borrowTotal + b.borrowShares = b.borrowTotal + b'.borrowShares)
      (same : b'.supplyTotal = b.supplyTotal ∧ b'.fee = b.fee ∧ b'.supplyShares = b.supplyShares)

/-- `t` is `s` but for the market at `m` and the position at `q`. -/
def Elsewhere (m q : Nat) (s t : Own) : Prop :=
  ∀ k, k ≠ m → k ≠ wadd m 1 → k ≠ wadd m 2 → k ≠ q → k ≠ wadd q 1 → t.slot k = s.slot k

/-- One step of a call, from `s` to `t`. A method makes at most two of them, the
    first for interest, and none after it has called anyone but the rate model. -/
inductive Effect (cd : TxCall) (seen s t : Own) : Prop
  | accrued (rest : Elsewhere (marketAt cd (idOf cd (paramsOf cd)))
        (positionAt cd (idOf cd (paramsOf cd)) (recipientOf s).val) s t)
      (change : let m := marketAt cd (idOf cd (paramsOf cd))
        let q := positionAt cd (idOf cd (paramsOf cd)) (recipientOf s).val
        Apart m q → Accrued (bookOf s m q) (bookOf t m q))
  | changed (who : Address) (named : accountOf cd = some who)
      (rest : Elsewhere (marketAt cd (idOf cd (paramsOf cd))) (positionAt cd (idOf cd (paramsOf cd)) who.val) s t)
      (change : let m := marketAt cd (idOf cd (paramsOf cd))
        let q := positionAt cd (idOf cd (paramsOf cd)) who.val
        Apart m q → Change cd seen who (bookOf s m q) (bookOf t m q))
  /-- `setFee`. -/
  | priced (rest : ∀ k, k ≠ wadd (marketAt cd (idOf cd (paramsOf cd))) 2 → t.slot k = s.slot k)
      (low : feeOf t (marketAt cd (idOf cd (paramsOf cd))) ≤ MAX_FEE.val)
  /-- `createMarket`. -/
  | created (rest : ∀ k, k ≠ wadd (marketAt cd (idOf cd (paramsOf cd))) 2 →
        (∀ i, i < 5 → k ≠ wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i) → t.slot k = s.slot k)
      (same : (∀ i, i < 5 → wadd (marketAt cd (idOf cd (paramsOf cd))) 2 ≠ wadd (hashPair cd (idOf cd
          (paramsOf cd)) 8) i) →
        feeOf t (marketAt cd (idOf cd (paramsOf cd))) = feeOf s (marketAt cd (idOf cd (paramsOf cd))))
  | owner (new : Address) (is : t.slot = (s.sstore 0 new.val).slot)
  | recipient (called : Prelude.selector cd.toCall = 0xe74b981b)
      (is : t.slot = (s.sstore 1 (Address.ofWord (cd.toCall 4)).val).slot)
  | model (is : t.slot = (s.sstore (hashPair cd (Address.ofWord (cd.toCall 4)).val 4) 1).slot)
  | ratio (low : cd.toCall 4 < WAD.val) (is : t.slot = (s.sstore (hashPair cd (cd.toCall 4) 5) 1).slot)
  | allowed (on : Bool) (is : t.slot = (s.sstore (allowedAt cd (Address.ofWord cd.sender).val
      (Address.ofWord (cd.toCall 4)).val) (boolWord on)).slot)
  | signed (ok : Signed cd) (next : Nat) (on : Bool)
      (is : t.slot = ((s.sstore (nonceAt cd (Address.ofWord (cd.toCall 4)).val) next).sstore (allowedAt cd
        (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val) (boolWord on)).slot)

/-- An invariant that each step keeps. -/
def Closed (I : Own → Prop) (cd : TxCall) : Prop := ∀ seen s t, I seen → I s → Effect cd seen s t → I t

/-- The slot of the fee recipient is none of those that interest writes. -/
def Low (I : Own → Prop) (cd : TxCall) : Prop := (∀ i, i < 3 → wadd (marketAt cd (idOf cd (paramsOf cd))) i ≠ 1) ∧
  ∀ s, I s → ∀ i, i < 2 → wadd (positionAt cd (idOf cd (paramsOf cd)) (recipientOf s).val) i ≠ 1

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
  refine .assoc (.step fun _ => .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.write
    (P' := fun t => t.slot = (s.sstore 0 o.val).slot) (fun _ e => e ▸ rfl) (Does.noted' (.done ?_))))))
  exact fun t e => closed s s t i i (.owner o e)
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
  refine .assoc (.step fun _ => .assoc (.req fun _ => .assoc (.step fun used => ?_)))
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
  exact fun t e => closed s s t i i (.signed ok _ _ e)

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
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs dec
  · change Run.wp _ ((supply _ _ _ _ _) cd s) _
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
  · change Run.wp _ ((repay _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (repay_does closed low (to (market_rest dec).word_eq.2.word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).run i
  · change Run.wp _ ((External.quiet (supplyCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact (supplyCollateral_does closed (to (market_rest dec).word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).quiet i
  · change Run.wp _ ((External.quiet (withdrawCollateral _ _ _ _)) cd s) _
    rw [market_args dec]
    exact (withdrawCollateral_does closed low (to (market_rest dec).word_eq.2.address_eq.1
      (by unfold accountOf; rw [sel]; rfl))).quiet i
  · change Run.wp _ ((liquidate _ _ _ _ _) cd s) _
    rw [market_args dec]
    exact (liquidate_does closed low (to (market_rest dec).address_eq.1
      (by unfold accountOf; rw [sel]; rfl)) sel).run i
  · exact (flashLoan_does closed).quiet i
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
    dsimp only [External.method, External.run]
    exact Does.reads i
end Walk

/-! ### Invariants of a market and of its accounts

Each is an `I` for `call_effects`. The accounts are a finite list, which has to
hold those that the calls name on the watched market and the fee recipients:
a sum over all 2^160 addresses would need all their slots to differ. -/

/-- What is watched: the market in slots from `market` on, the positions in it
    of `accounts`, each from `seat` of the account on, and more slots by
    themselves. -/
structure Site where
  market : Nat
  seat : Nat → Nat
  accounts : List Nat
  extra : List Nat

private theorem cut_address (n : Nat) : Address.ofWord (n % 2^160) = Address.ofWord n := by
  have := address_same (Address.ofWord n)
  rwa [address_word] at this

namespace Site
/-- A watched slot. Slot 1 has the fee recipient, whose shares interest adds to. -/
def Slot (w : Site) (k : Nat) : Prop := k ∈ 1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra ∨
  ∃ a ∈ w.accounts, k = w.seat a ∨ k = wadd (w.seat a) 1

/-- No two of the watched slots are the same, and the owner is in none. -/
structure Apart (w : Site) : Prop where
  market : w.market < W ∧ ∀ i, i < 3 → wadd w.market i ≠ 1
  seats : ∀ a ∈ w.accounts, w.seat a < W
  extra : ∀ q ∈ w.extra, q < W ∧ q ≠ 1 ∧ ∀ i, i < 3 → q ≠ wadd w.market i
  accounts : ApartOn w.seat 2 w.accounts (1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra)
  owner : ¬ w.Slot 0

/-- What is asked of a call. It works on the watched market, or on one with
    none of the watched slots, and the account that it names in the watched one
    is on the list. What else it can write is not watched. Each is about a few
    hashes of the calldata and of the accounts on the list. Nothing is asked of
    amounts, the value, the caller or the state. -/
structure Meets (w : Site) (cd : TxCall) : Prop where
  market : let m := marketAt cd (idOf cd (paramsOf cd)); let at_ := positionAt cd (idOf cd (paramsOf cd))
    (m = w.market ∧ (∀ a ∈ w.accounts, at_ a = w.seat a) ∧ ∀ who, accountOf cd = some who → who.val ∈ w.accounts) ∨
    (∀ i, i < 3 → ¬ w.Slot (wadd m i)) ∧
      ∀ who : Address, who.val ∈ w.accounts ∨ accountOf cd = some who → ∀ i, i < 2 → ¬ w.Slot (wadd (at_ who.val) i)
  recipient : Prelude.selector cd.toCall = 0xe74b981b → (Address.ofWord (cd.toCall 4)).val ∈ w.accounts
  params : ∀ i, i < 5 → ¬ w.Slot (wadd (hashPair cd (idOf cd (paramsOf cd)) 8) i)
  irm : ¬ w.Slot (hashPair cd (Address.ofWord (cd.toCall 4)).val 4)
  /-- A limit of 100% or more is refused. -/
  lltv : cd.toCall 4 < WAD.val → ¬ w.Slot (hashPair cd (cd.toCall 4) 5)
  own : ¬ w.Slot (allowedAt cd (Address.ofWord cd.sender).val (Address.ofWord (cd.toCall 4)).val)
  /-- An authorization without a signature is refused. -/
  signed : Signed cd → ¬ w.Slot (nonceAt cd (Address.ofWord (cd.toCall 4)).val) ∧
    ¬ w.Slot (allowedAt cd (Address.ofWord (cd.toCall 4)).val (Address.ofWord (cd.toCall 36)).val)

/-- The words that the invariants are about. -/
def words (w : Site) (s : Own) (a : Nat) : Nat × Nat × Nat :=
  (supplyShares s (w.seat a),borrowShares s (w.seat a),collateral s (w.seat a))

/-- What `t` still has of `s` when no market changed: all but the fee, which is
    in its range, and the recipient, who is on the list. -/
structure Still (w : Site) (s t : Own) : Prop where
  recipient : recipientOf t = recipientOf s ∨ (recipientOf t).val ∈ w.accounts
  extra : ∀ q ∈ w.extra, t.slot q % W = s.slot q % W
  words : ∀ a ∈ w.accounts, w.words t a = w.words s a
  totals : supplyTotal t w.market = supplyTotal s w.market ∧ borrowTotal t w.market = borrowTotal s w.market
  assets : supplyAssets t w.market = supplyAssets s w.market ∧ borrowAssets t w.market = borrowAssets s w.market
  fee : feeOf t w.market = feeOf s w.market ∨ feeOf t w.market ≤ MAX_FEE.val

/-- A step on the watched market and one account in it. -/
structure Moved (w : Site) (who : Address) (s t : Own) : Prop where
  listed : who.val ∈ w.accounts
  recipient : recipientOf t = recipientOf s
  extra : ∀ q ∈ w.extra, t.slot q % W = s.slot q % W
  others : ∀ a ∈ w.accounts, a ≠ who.val → w.words t a = w.words s a

variable {w : Site} {s t : Own}

theorem Slot.fixed {k : Nat} (h : k ∈ 1 :: w.market :: wadd w.market 1 :: wadd w.market 2 :: w.extra) : w.Slot k :=
    .inl h

/-- The words read the same where the watched slots do. -/
theorem still_but (ap : w.Apart) (same : ∀ k, w.Slot k → k ≠ 1 → t.slot k % W = s.slot k % W)
    (recipient : recipientOf t = recipientOf s ∨ (recipientOf t).val ∈ w.accounts) : w.Still s t := by
  have m0 := ap.market.2 0 (by decide)
  rw [first_slot ap.market.1] at m0
  refine ⟨recipient,fun q h => same q (.inl ?_) (ap.extra q h).2.1,fun a h => ?_,⟨?_,?_⟩,⟨?_,?_⟩,.inl ?_⟩
  · simp [h]
  · have g0 := ap.accounts.rest _ h 0 (by decide)
    have g1 := ap.accounts.rest _ h 1 (by decide)
    rw [first_slot (ap.seats a h)] at g0
    simp only [List.mem_cons, not_or] at g0 g1
    unfold words supplyShares borrowShares collateral
    rw [same (Position.supplyShares (w.seat a)) (.inr ⟨a,h,.inl rfl⟩) g0.1,
      same (Position.borrowShares (w.seat a)) (.inr ⟨a,h,.inr rfl⟩) g1.1]
  · unfold supplyTotal; rw [same (Market.totalSupplyShares w.market) (.inl (by simp [Market.totalSupplyShares])) m0]
  · unfold borrowTotal
    rw [same (Market.totalBorrowShares w.market) (.inl (by simp [Market.totalBorrowShares])) (ap.market.2 1
        (by decide))]
  · unfold supplyAssets; rw [same (Market.totalSupplyAssets w.market) (.inl (by simp [Market.totalSupplyAssets])) m0]
  · unfold borrowAssets
    rw [same (Market.totalBorrowAssets w.market) (.inl (by simp [Market.totalBorrowAssets])) (ap.market.2 1
        (by decide))]
  · unfold feeOf; rw [same (Market.fee w.market) (.inl (by simp [Market.fee])) (ap.market.2 2 (by decide))]
theorem still (ap : w.Apart) (same : ∀ k, w.Slot k → t.slot k % W = s.slot k % W) : w.Still s t :=
  still_but ap (fun k h _ => same k h) (.inl (by unfold recipientOf; rw [same 1 (.inl List.mem_cons_self)]))
end Site

namespace Site
variable {w : Site} {s t : Own} {cd : TxCall}

/-- The invariant of a site needs two things: that it reads the watched words
    alone, and that one step of interest or of a method keeps it. -/
theorem closed (ap : w.Apart) (c : w.Meets cd) {I : Own → Prop} (listed : ∀ s, I s → (recipientOf s).val ∈ w.accounts)
    (still : ∀ s t, I s → w.Still s t → I t)
    (moved : ∀ seen s t who, I seen → I s → w.Moved who s t →
      Accrued (bookOf s w.market (w.seat who.val)) (bookOf t w.market (w.seat who.val)) ∨ accountOf cd = some who ∧
        Change cd seen who (bookOf s w.market (w.seat who.val)) (bookOf t w.market (w.seat who.val)) → I t) :
    Closed I cd ∧ Low I cd := by
  -- A write of one slot that is not watched.
  have off {s t : Own} {k v : Nat} (free : ¬ w.Slot k) (is : t.slot = (s.sstore k v).slot) : w.Still s t :=
    Site.still ap fun x h => by rw [is, slot_other (q := k) fun e => free (e ▸ h)]
  have one : w.Slot 1 := .inl List.mem_cons_self
  have seat0 {a : Nat} (h : a ∈ w.accounts) : wadd (w.seat a) 0 = w.seat a := first_slot (ap.seats a h)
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
      have far (i : Nat) (lt : i < 2) := ap.accounts.rest _ mem i lt
      have f0 := far 0 (by decide)
      have f1 := far 1 (by decide)
      rw [seat0 mem] at f0
      simp only [List.mem_cons, not_or] at f0 f1
      have q01 : w.seat who.val ≠ wadd (w.seat who.val) 1 := (second (ap.seats _ mem)).1
      have m := second ap.market.1
      refine moved seen s t who j i ⟨mem,?_,fun q h => ?_,fun a h ne => ?_⟩ (change ?_)
      · have m0 := ap.market.2 0 (by decide)
        rw [first_slot ap.market.1] at m0
        unfold recipientOf
        rw [rest 1 m0.symm (ap.market.2 1 (by decide)).symm (ap.market.2 2 (by decide)).symm (Ne.symm f0.1)
            (Ne.symm f1.1)]
      · have m0 := (ap.extra q h).2.2 0 (by decide)
        rw [first_slot ap.market.1] at m0
        rw [rest q m0 ((ap.extra q h).2.2 1 (by decide)) ((ap.extra q h).2.2 2 (by decide))
          (fun e => f0.2.2.2.2 (e ▸ h)) (fun e => f1.2.2.2.2 (e ▸ h))]
      · have g0 := ap.accounts.rest _ h 0 (by decide)
        have g1 := ap.accounts.rest _ h 1 (by decide)
        have n (i j : Nat) (hi : i < 2) (hj : j < 2) := ap.accounts.ne h mem ne hi hj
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
      have m := second ap.market.1
      have two {k : Nat} (h : w.Slot k) (ne : k ≠ wadd w.market 2) : t.slot k = s.slot k := rest k h ne
      refine ⟨.inl ?_,fun q h => ?_,fun a h => ?_,⟨?_,?_⟩,⟨?_,?_⟩,fee⟩
      · unfold recipientOf; rw [two one (ap.market.2 2 (by decide)).symm]
      · rw [two (.inl (by simp [h])) ((ap.extra q h).2.2 2 (by decide))]
      · have g0 := ap.accounts.rest _ h 0 (by decide)
        have g1 := ap.accounts.rest _ h 1 (by decide)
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
    | owner new is => exact still s t i (off ap.owner is)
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
    | signed ok next on is =>
      obtain ⟨n,a⟩ := c.signed ok
      exact still s t i (Site.still ap fun x h => by
        rw [is, slot_other fun e : x = allowedAt cd _ _ => a (e ▸ h), slot_other fun e : x = nonceAt cd _ => n
            (e ▸ h)])
  · rcases c.market with ⟨em,_⟩ | ⟨fm,_⟩
    · rw [em]; exact ap.market.2 k lt
    · exact fun e => fm k lt (e ▸ one)
  · rcases c.market with ⟨_,eq,_⟩ | ⟨_,fq⟩
    · rw [eq _ (listed s i)]
      exact fun e => ap.accounts.rest _ (listed s i) k lt (e ▸ List.mem_cons_self)
    · exact fun e => fq _ (.inl (listed s i)) k lt (e ▸ one)
end Site

/-! What each invariant says of the state. All of them know that the fee
    recipient is on the list. -/

/-- Each total is the sum of what the accounts have. -/
structure Books (w : Site) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  supply : BackedOn (supplyTotal · w.market) (fun s a => supplyShares s (w.seat a)) w.accounts s
  borrow : BackedOn (borrowTotal · w.market) (fun s a => borrowShares s (w.seat a)) w.accounts s

/-- The market owes no more than it was supplied with. -/
structure Covered (w : Site) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  assets : borrowAssets s w.market ≤ supplyAssets s w.market

/-- The fee is in its range. -/
structure Fair (w : Site) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  fee : feeOf s w.market ≤ MAX_FEE.val

/-- `K` holds of the supply shares, the borrow shares and the collateral of
    `who`, and none of the flags in `extra` is set. -/
structure Holds (w : Site) (who : Address) (K : Nat → Nat → Nat → Prop) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1
  words : K (supplyShares s (w.seat who.val)) (borrowShares s (w.seat who.val)) (collateral s (w.seat who.val))

/-- A single watched slot keeps its word. -/
structure Stays (w : Site) (q v : Nat) (s : Own) : Prop where
  recipient : (recipientOf s).val ∈ w.accounts
  word : s.slot q % W = v

/-- Somebody else calls, whom `who` has not authorized: the flag is one of
    those that `Holds` says are not set. -/
def Stranger (w : Site) (who : Address) (cd : TxCall) : Prop :=
  Address.ofWord cd.sender ≠ who ∧ allowedAt cd who.val (Address.ofWord cd.sender).val ∈ w.extra

namespace Site
variable {w : Site} {s t : Own} {cd : TxCall}

private theorem Still.listed (h : w.Still s t) (r : (recipientOf s).val ∈ w.accounts) :
    (recipientOf t).val ∈ w.accounts :=
  h.recipient.elim (fun e => e ▸ r) fun r => r

theorem books_still (h : w.Still s t) (i : Books w s) : Books w t :=
  ⟨h.listed i.recipient,i.supply.kept h.totals.1 fun a m => congrArg (·.1) (h.words a m),
    i.borrow.kept h.totals.2 fun a m => congrArg (·.2.1) (h.words a m)⟩
theorem books_closed (ap : w.Apart) (c : w.Meets cd) : Closed (Books w) cd ∧ Low (Books w) cd := by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => books_still h i) fun seen s t who j i m h => ?_
  have nodup := ap.accounts.distinct (by decide)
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
theorem covered_closed (ap : w.Apart) (c : w.Meets cd) : Closed (Covered w) cd ∧ Low (Covered w) cd := by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => covered_still h i) fun seen s t who j i m h => ?_
  have le := i.assets
  suffices borrowAssets t w.market ≤ supplyAssets t w.market from ⟨m.recipient ▸ i.recipient,this⟩
  rcases h with ⟨x,_,_⟩ | ⟨_,h⟩
  · unfold bookOf at x; dsimp only at x; omega
  · cases h <;> unfold bookOf at * <;> simp only [Book.mk.injEq] at * <;> omega

theorem fair_still (h : w.Still s t) (i : Fair w s) : Fair w t :=
  ⟨h.listed i.recipient,h.fee.elim (fun e => e ▸ i.fee) fun le => le⟩
theorem fair_closed (ap : w.Apart) (c : w.Meets cd) : Closed (Fair w) cd ∧ Low (Fair w) cd := by
  refine closed ap c (fun _ i => i.recipient) (fun _ _ i h => fair_still h i) fun seen s t who j i m h => ?_
  suffices feeOf t w.market = feeOf s w.market from ⟨m.recipient ▸ i.recipient,this ▸ i.fee⟩
  rcases h with ⟨_,_,y⟩ | ⟨_,h⟩
  · unfold bookOf at y; dsimp only at y; omega
  · cases h <;> rename_i x <;> unfold bookOf at * <;> simp only [Book.mk.injEq, and_true] at * <;> omega

theorem stays_still {q v : Nat} (mem : q ∈ w.extra) (h : w.Still s t) (i : Stays w q v s) : Stays w q v t :=
  ⟨h.listed i.recipient,(h.extra q mem).trans i.word⟩
theorem stays_closed (ap : w.Apart) (c : w.Meets cd) {q v : Nat} (mem : q ∈ w.extra) :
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
theorem holds_closed (ap : w.Apart) (c : w.Meets cd) (mem : who.val ∈ w.accounts) (stranger : Stranger w who cd)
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
theorem Site.still_same {w : Site} (ap : w.Apart) {s t : Own} (same : Own.Same s t) : w.Still s t := by
  refine Site.still ap fun k h => same.slot k ?_
  rcases h with h | ⟨a,mem,rfl | rfl⟩
  · simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · decide
    · exact ap.market.1
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.mod_lt _ (by decide)
    · exact (ap.extra _ h).1
  · exact ap.seats a mem
  · exact Nat.mod_lt _ (by decide)

/-- An invariant that the steps of each picked call keep holds after every
    call and every call that its callees make meanwhile. -/
theorem every_call {w : Site} (ap : w.Apart) {I : Own → Prop} (still : ∀ {s t}, w.Still s t → I s → I t)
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
variable {w : Site} (ap : w.Apart) (ok : TxCall → Bool) (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall)
  (s : Own) (c : w.Meets cd)
include ap meets c

theorem books_kept (i : Books w s) : Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves (Books w)) :=
  every_call ap Site.books_still ok (fun _ h => Site.books_closed ap (meets _ h)) cd s (Site.books_closed ap c) i

/-- The total of the supply shares is the sum of what the accounts have. -/
theorem sumSupplySharesCorrect (i : Books w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => supplyTotal t w.market = (w.accounts.map fun a => supplyShares t (w.seat a)).sum) :=
  (books_kept ap ok meets cd s c i).leaves fun _ h => h.supply

/-- The same of the borrow shares, those of bad debt that is written off
    among them. -/
theorem sumBorrowSharesCorrect (i : Books w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => borrowTotal t w.market = (w.accounts.map fun a => borrowShares t (w.seat a)).sum) :=
  (books_kept ap ok meets cd s c i).leaves fun _ h => h.borrow

/-- `totalBorrowAssets <= totalSupplyAssets`. `solvent` says so too, with the
    nonces and the owner. Here nothing is asked of accounts off the list. -/
theorem borrowLessThanSupply (i : Covered w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => (recipientOf t).val ∈ w.accounts ∧ borrowAssets t w.market ≤ supplyAssets t w.market) :=
  (every_call ap Site.covered_still ok (fun _ h => Site.covered_closed ap (meets _ h)) cd s
    (Site.covered_closed ap c) i).leaves fun _ h => ⟨h.recipient,h.assets⟩

/-- The fee of a market is at most 25%. -/
theorem feeInRange (i : Fair w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => (recipientOf t).val ∈ w.accounts ∧ feeOf t w.market ≤ MAX_FEE.val) :=
  (every_call ap Site.fair_still ok (fun _ h => Site.fair_closed ap (meets _ h)) cd s
      (Site.fair_closed ap c) i).leaves
    fun _ h => ⟨h.recipient,h.fee⟩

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
theorem lltvSmallerThanWad (listed : (recipientOf s).val ∈ w.accounts) {L : Nat}
    (at_ : WAD.val ≤ L → hashPair cd L 5 ∈ w.extra) (i : s.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) := by
  by_cases big : WAD.val ≤ L
  · exact (limit_stays_off ap ok meets cd s c listed (at_ big) fun on => absurd (i on) (Nat.not_lt_of_le big)).leaves
      fun _ off on => absurd on off
  · exact wp_always fun r => by cases r <;> first | trivial | exact fun _ => Nat.lt_of_not_le big

/-- Whom `who` authorizes changes only by its own call or its signature:
    `Meets` asks that no call sets this flag in either way. -/
theorem authorizationStays (listed : (recipientOf s).val ∈ w.accounts) {who by_ : Address}
    (at_ : allowedAt cd who.val by_.val ∈ w.extra) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => t.slot (allowedAt cd who.val by_.val) % W = s.slot (allowedAt cd who.val by_.val) % W) :=
  (every_call ap (Site.stays_still at_) ok (fun _ h => Site.stays_closed ap (meets _ h) at_) cd s
    (Site.stays_closed ap c at_) ⟨listed,rfl⟩).leaves fun _ h => h.word

section
variable {who : Address} (mem : who.val ∈ w.accounts) (strangers : ∀ cd, ok cd = true → Stranger w who cd)
  (stranger : Stranger w who cd) (listed : (recipientOf s).val ∈ w.accounts) (flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1)
include mem strangers stranger listed flags

/-- Strangers take no supply shares from an account. -/
theorem userCannotLoseSupplyShares : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => supplyShares s (w.seat who.val) ≤ supplyShares t (w.seat who.val)) := by
  have rule {cd} (c : w.Meets cd) (h : Stranger w who cd) :=
    Site.holds_closed (K := fun a _ _ => supplyShares s (w.seat who.val) ≤ a) ap c mem h
      (fun k a _ _ => Nat.le_trans k a) fun _ _ {_ _ _ _ _} k _ _ => k
  exact (every_call ap (Site.holds_still mem) ok (fun _ h => rule (meets _ h) (strangers _ h)) cd s (rule c stranger)
    ⟨listed,flags,Nat.le_refl _⟩).leaves fun _ h => h.words

/-- Nor do they make it owe more shares. Interest makes a share dearer. -/
theorem userCannotGainBorrowShares : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => borrowShares t (w.seat who.val) ≤ borrowShares s (w.seat who.val)) := by
  have rule {cd} (c : w.Meets cd) (h : Stranger w who cd) :=
    Site.holds_closed (K := fun _ b _ => b ≤ borrowShares s (w.seat who.val)) ap c mem h
      (fun k _ b _ => Nat.le_trans b k) fun _ _ {_ _ _ _ _} k _ b => Nat.le_trans b k
  exact (every_call ap (Site.holds_still mem) ok (fun _ h => rule (meets _ h) (strangers _ h)) cd s (rule c stranger)
    ⟨listed,flags,Nat.le_refl _⟩).leaves fun _ h => h.words

/-- Collateral goes only where the account is liquidated. -/
theorem userCannotLoseCollateral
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
theorem userWithoutBorrowCannotLoseCollateral (none : borrowShares s (w.seat who.val) = 0) :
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
theorem books_fresh {w : Site} (ap : w.Apart) (zero : 0 ∈ w.accounts) (s : Own) (empty : ∀ q, q ≠ 0 → s.slot q = 0) :
    Books w s ∧ Fair w s ∧ Covered w s := by
  have none {k : Nat} (h : w.Slot k) : s.slot k = 0 := empty k fun e => ap.owner (e ▸ h)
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

theorem books_created {w : Site} (ap : w.Apart) (zero : 0 ∈ w.accounts) (allowed : Allowed) (image args : List Nat)
    (cd : TxCall) (s : Own) (empty : ∀ q, s.slot q = 0) :
    Run.wp allowed (create image args cd s) (Leaves fun t => Books w t ∧ Fair w t ∧ Covered w t) :=
  construct_leaves allowed image args cd s empty fun t none _ => books_fresh ap zero t none

/-- The constructor enables no limit. -/
theorem lltv_created (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own) (empty : ∀ q, s.slot q = 0)
    {L : Nat} (apart : hashPair cd L 5 ≠ 0) :
    Run.wp allowed (create image args cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :=
  construct_leaves allowed image args cd s empty fun t none _ on => by
    rw [none _ apart] at on; exact absurd on (by decide)

/-! ### For frames of EthLib

`tarn audit --ethlib --invariant Spec.MorphoSpec.solid_upheld` takes that
theorem to the deployed bytes in EthLib, where nothing is assumed of the callees
but that `Meets` holds of the messages that they send back to Morpho. -/

private theorem id_plain {p : MarketParams} : p.id.Plain := by tx_plain [MarketParams.id]
private theorem rate_plain {a : Address} {p : MarketParams} {m : MarketState} : (IIrm.borrowRate a p m).Plain := by
  tx_plain [IIrm.borrowRate]
private theorem state_plain {m : At Market} : (Market.state m).Plain := by tx_plain [Market.state]
private theorem accrue_plain {p : MarketParams} {id : Bytes32} {m : At Market} : (accrue p id m).Plain := by
  tx_plain [accrue, AccrueInterest.emit] using rate_plain, state_plain
private theorem answered_plain {d r : List Nat} : (answered d r).Plain := by tx_plain [answered]
private theorem pay_plain {t to : Address} {v : U256} : (safeTransfer t to v).Plain := by
  tx_plain [safeTransfer] using answered_plain
private theorem take_plain {t src : Address} {v : U256} : (safeTransferFrom t src v).Plain := by
  tx_plain [safeTransferFrom] using answered_plain
private theorem healthy_plain {p : MarketParams} {m : At Market} {q : At Position} : (requireHealthy p m q).Plain := by
  tx_plain [requireHealthy, IOracle.price]
private theorem sender_plain {a b : Address} : (senderAuthorized a b).Plain := by tx_plain [senderAuthorized]
private theorem supplied_plain {m id p o d a b x y} : (supplied m id p o d a b x y).Plain := by
  tx_plain [supplied, Supply.emit, ICallbacks.onMorphoSupply] using take_plain
private theorem withdrawn_plain {m id p o r a b x y} : (withdrawn m id p o r a b x y).Plain := by
  tx_plain [withdrawn, Withdraw.emit] using pay_plain
private theorem borrowed_plain {m id p o r a b x y} : (borrowed m id p o r a b x y).Plain := by
  tx_plain [borrowed, Borrow.emit] using healthy_plain, pay_plain
private theorem repaid_plain {m id p o d a b x y} : (repaid m id p o d a b x y).Plain := by
  tx_plain [repaid, Repay.emit, ICallbacks.onMorphoRepay] using take_plain
private theorem written_plain {m p} : (writeOff m p).Plain := by tx_plain [writeOff]
private theorem liquidated_plain {m q id p o d a b x y} : (liquidated m q id p o d a b x y).Plain := by
  tx_plain [liquidated, Liquidate.emit, ICallbacks.onMorphoLiquidate] using written_plain, pay_plain, take_plain

private theorem supply_plain {p a b o d} : (supply p a b o d).Plain := by
  tx_plain [supply] using id_plain, accrue_plain, supplied_plain
private theorem withdraw_plain {p a b o r} : (withdraw p a b o r).Plain := by
  tx_plain [withdraw] using id_plain, accrue_plain, sender_plain, withdrawn_plain
private theorem borrow_plain {p a b o r} : (borrow p a b o r).Plain := by
  tx_plain [borrow] using id_plain, accrue_plain, sender_plain, borrowed_plain
private theorem repay_plain {p a b o d} : (repay p a b o d).Plain := by
  tx_plain [repay] using id_plain, accrue_plain, repaid_plain
private theorem liquidate_plain {p o a b d} : (liquidate p o a b d).Plain := by
  tx_plain [liquidate, IOracle.price] using id_plain, accrue_plain, liquidated_plain
private theorem supplyCollateral_plain {a b c d} : (supplyCollateral a b c d).Plain := by
  tx_plain [supplyCollateral, SupplyCollateral.emit, ICallbacks.onMorphoSupplyCollateral] using id_plain, take_plain
private theorem withdrawCollateral_plain {a b c d} : (withdrawCollateral a b c d).Plain := by
  tx_plain [withdrawCollateral, WithdrawCollateral.emit] using
    id_plain, accrue_plain, sender_plain, healthy_plain, pay_plain
private theorem flashLoan_plain {a b c} : (flashLoan a b c).Plain := by
  tx_plain [flashLoan, FlashLoan.emit, ICallbacks.onMorphoFlashLoan] using pay_plain, take_plain
private theorem accrueInterest_plain {a} : (accrueInterest a).Plain := by
  tx_plain [accrueInterest] using id_plain, accrue_plain
private theorem createMarket_plain {a} : (createMarket a).Plain := by
  tx_plain [createMarket, CreateMarket.emit] using id_plain, rate_plain, state_plain
private theorem setFee_plain {a b} : (setFee a b).Plain := by
  tx_plain [setFee, SetFee.emit, onlyOwner] using id_plain, accrue_plain
private theorem setAuthorization_plain {a b} : (setAuthorization a b).Plain := by
  tx_plain [setAuthorization, Morpho.isAuthorized.set, SetAuthorization.emit]
private theorem setAuthorizationWithSig_plain {a b} : (setAuthorizationWithSig a b).Plain := by
  tx_plain [setAuthorizationWithSig, Morpho.nonce.set, Morpho.isAuthorized.set, IncrementNonce.emit,
    SetAuthorization.emit]
private theorem setOwner_plain {a} : (setOwner a).Plain := by
  tx_plain [setOwner, onlyOwner, Morpho.owner.set, SetOwner.emit]
private theorem enableIrm_plain {a} : (enableIrm a).Plain := by
  tx_plain [enableIrm, onlyOwner, Morpho.isIrmEnabled.set, EnableIrm.emit]
private theorem enableLltv_plain {a} : (enableLltv a).Plain := by
  tx_plain [enableLltv, onlyOwner, Morpho.isLltvEnabled.set, EnableLltv.emit]
private theorem setFeeRecipient_plain {a} : (setFeeRecipient a).Plain := by
  tx_plain [setFeeRecipient, onlyOwner, Morpho.feeRecipient.set, SetFeeRecipient.emit]

/-- No method makes a DELEGATECALL or a CALLCODE. -/
theorem dispatch_plain (cd : TxCall) (s : Own) :
    Run.allAsks (fun q _ => q.sharesStorage = false) (dispatch cd s) := by
  have loud {x : Tx (List Nat)} (h : x.Plain) : Run.allAsks (fun q _ => q.sharesStorage = false) (x cd s) :=
    h.ofRun cd s
  have quiet {x : Tx Unit} (h : x.Plain) :
      Run.allAsks (fun q _ => q.sharesStorage = false) (External.quiet x cd s) :=
    Tx.Asks.ofRun (h.bind fun _ => .pure _) cd s
  refine External.dispatch_all (P := fun r => r.allAsks _) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro _ xs _
  · exact loud supply_plain
  · exact loud withdraw_plain
  · exact loud borrow_plain
  · exact loud repay_plain
  · exact quiet supplyCollateral_plain
  · exact quiet withdrawCollateral_plain
  · exact loud liquidate_plain
  · exact quiet flashLoan_plain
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
    dsimp only [External.run]
    exact Tx.Plain.reads _

/-- Every invariant above by itself, for the calls that `ok` picks. -/
theorem Site.upholds {w : Site} (ap : w.Apart) {I : Own → Prop} {ok : TxCall → Prop}
    (still : ∀ {s t}, w.Still s t → I s → I t) (closed : ∀ cd, ok cd → Closed I cd ∧ Low I cd) :
    Upholds ok I dispatch where
  same same := still (Site.still_same ap same)
  plain cd s _ := dispatch_plain cd s
  ends cd _ picked i := call_effects (closed cd picked).1 (closed cd picked).2 i

/-- What is kept of a market at once: the totals are the sums of the shares,
    the market owes no more than it was supplied with, the fee is at most 25%
    and no watched flag is set, such as that of a limit of 100% or more. -/
structure Solid (w : Site) (s : Own) : Prop where
  books : Books w s
  fair : Fair w s
  covered : Covered w s
  flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1

private theorem unset_closed {w : Site} {cd : TxCall} (ap : w.Apart) (c : w.Meets cd) :
    Closed (fun s => (recipientOf s).val ∈ w.accounts ∧ ∀ q ∈ w.extra, s.slot q % W ≠ 1) cd :=
  (Site.closed ap c (fun _ i => i.1) (fun _ _ i h =>
      ⟨h.recipient.elim (fun e => e ▸ i.1) id,fun q mem => h.extra q mem ▸ i.2 q mem⟩)
    fun _ _ _ _ _ i m _ => ⟨m.recipient ▸ i.1,fun q mem => m.extra q mem ▸ i.2 q mem⟩).1

theorem solid_upheld (w : Site) (ap : w.Apart) : Upholds w.Meets (Solid w) dispatch := by
  refine Site.upholds ap (fun h i => ⟨Site.books_still h i.books,Site.fair_still h i.fair,Site.covered_still h i.covered,
    fun q mem => h.extra q mem ▸ i.flags q mem⟩) fun cd c => ?_
  have b := Site.books_closed ap c
  exact ⟨fun seen s t j i e => ⟨b.1 seen s t j.books i.books e,(Site.fair_closed ap c).1 seen s t j.fair i.fair e,
    (Site.covered_closed ap c).1 seen s t j.covered i.covered e,
    (unset_closed ap c seen s t ⟨j.fair.recipient,j.flags⟩ ⟨i.fair.recipient,i.flags⟩ e).2⟩,
    b.2.1,fun s i => b.2.2 s i.books⟩

/-- Before the first market is made. -/
theorem solid_fresh {w : Site} (ap : w.Apart) (zero : 0 ∈ w.accounts) (s : Own)
    (empty : ∀ q, q ≠ 0 → s.slot q = 0) : Solid w s :=
  have ⟨books,fair,covered⟩ := books_fresh ap zero s empty
  ⟨books,fair,covered,fun q mem => by
    rw [empty q fun e => ap.owner (e ▸ .inl (by simp [mem]))]; decide⟩

/-! ### What is refused, and with which message

The checks of each method in their order: each assumes that those before it
pass. They hold in any state and whatever the other arguments are. The checks
of the owner are in `owner_only` and that of a healthy account in
`healthy_stays`. -/

/-- The method reverts with this message. Nothing that it did stays. -/
def Refuses (cd : TxCall) (s : Own) {α : Type} (x : Tx α) (message : String) : Prop :=
  x cd s = .reverts (stringPayload message)

/-- One of the two amounts is given and the other is zero. -/
def OneOf (assets shares : U256) : Prop := ¬ (assets.val = 0 ↔ shares.val = 0)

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

theorem supply_refuses (assets shares : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (supply p assets shares who d) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (supply p assets shares who d) "inconsistent input") ∧
    (made → OneOf assets shares → who.val = 0 → Refuses cd s (supply p assets shares who d) "zero address") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no))),fun made one zero =>
    in_market made (pass (one_of.trans (decide_eq_true one)) (refuse (decide_eq_false (not_not_intro
        (address_zero.mpr zero)))))⟩

theorem repay_refuses (assets shares : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (repay p assets shares who d) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (repay p assets shares who d) "inconsistent input") ∧
    (made → OneOf assets shares → who.val = 0 → Refuses cd s (repay p assets shares who d) "zero address") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no))),fun made one zero =>
    in_market made (pass (one_of.trans (decide_eq_true one)) (refuse (decide_eq_false (not_not_intro
        (address_zero.mpr zero)))))⟩

theorem withdraw_refuses (assets shares : U256) (who to : Address) :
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

theorem borrow_refuses (assets shares : U256) (who to : Address) :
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

theorem supplyCollateral_refuses (assets : U256) (who : Address) (d : CallBytes) :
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

theorem withdrawCollateral_refuses (assets : U256) (who to : Address) :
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

theorem liquidate_refuses (who : Address) (seized repaid : U256) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (liquidate p who seized repaid d) "market not created") ∧
    (made → ¬ OneOf seized repaid → Refuses cd s (liquidate p who seized repaid d) "inconsistent input") :=
  ⟨no_market,fun made no => in_market made (refuse (one_of.trans (decide_eq_false no)))⟩

theorem accrueInterest_refuses (no : ¬ Exists s (marketAt cd (idOf cd p))) :
    Refuses cd s (accrueInterest p) "market not created" := no_market no

theorem flashLoan_refuses (token : Address) (assets : U256) (d : CallBytes) (zero : assets.val = 0) :
    Refuses cd s (flashLoan token assets d) "zero assets" := refuse (decide_eq_false (not_not_intro
        (word_zero.mpr zero)))

theorem createMarket_refuses :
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
theorem owner_refuses :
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

theorem setFee_refuses (p : MarketParams) (fee : U256) :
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

theorem setAuthorization_refuses (cd : TxCall) (s : Own) (who : Address) (on : Bool)
    (same : on = decide (s.slot (allowedAt cd (Address.ofWord cd.sender).val who.val) % W = 1)) :
    Refuses cd s (setAuthorization who on) "already set" :=
  onto (v := cd.sender) rfl (onto (v := decide _) rfl (refuse (decide_eq_false (not_not_intro (congrArg
      (boolWord ·) same)))))

/-- The last nonce of all ends in a panic before it is compared. An answer of
    ecrecover other than the account, or none, is refused. -/
theorem setAuthorizationWithSig_refuses (cd : TxCall) (s : Own) (a : Authorization) (g : Signature) :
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

/-- So does each rule above hold of the deployed code, as every claim about
    `dispatch` does. -/
theorem runtime_claim {allowed : Allowed} {post : Resolved → Prop} (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator) (h : Run.wp allowed (dispatch cd s) post) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed post :=
  ⟨_,Verified.bytecode _ rfl cd s own,h⟩

/-- The sums, the fee and the shares of the deployed code. -/
theorem runtime_books {w : Site} (ap : w.Apart) (ok : TxCall → Bool) (meets : ∀ cd, ok cd = true → w.Meets cd)
    (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator) (c : w.Meets cd) (i : Books w s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok)) (Leaves (Books w)) :=
  runtime_claim cd s separator own (books_kept ap ok meets cd s c i)

/-- The deployed code keeps `totalBorrowAssets <= totalSupplyAssets`. -/
theorem runtime_borrowLessThanSupply {w : Site} (ap : w.Apart) (ok : TxCall → Bool)
    (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator) (c : w.Meets cd) (i : Covered w s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok))
      (Leaves fun t => (recipientOf t).val ∈ w.accounts ∧ borrowAssets t w.market ≤ supplyAssets t w.market) :=
  runtime_claim cd s separator own (borrowLessThanSupply ap ok meets cd s c i)

/-- The deployed code enables no limit of 100% or more. -/
theorem runtime_lltvSmallerThanWad {w : Site} (ap : w.Apart) (ok : TxCall → Bool)
    (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator) (c : w.Meets cd) (listed : (recipientOf s).val ∈ w.accounts) {L : Nat}
    (at_ : WAD.val ≤ L → hashPair cd L 5 ∈ w.extra) (i : s.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok))
      (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :=
  runtime_claim cd s separator own (lltvSmallerThanWad ap ok meets cd s c listed at_ i)

theorem runtime_setOwner (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator)
    (h : CallOf cd 0x13af4035 1) (new : cd.toCall 4 < 2^160) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : Address.ofWord (cd.toCall 4) ≠ ownerOf s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed fun r =>
      ∃ t, r = .returns [] t ∧ ownerOf t = Address.ofWord (cd.toCall 4) := by
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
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
  rw [show dispatch cd s = External.quiet (createMarket (paramsOf cd)) cd s from
    External.dispatch_method (m := dispatch.methods[9]) dispatch.distinct (List.getElem_mem _) h.selected
        (.inr h.free)
      h.size (market_words named (.nil _))]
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
  rw [borrow_called h named h1 h2, exact_]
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
  rw [withdraw_called h named h1 h2, exact_]
  exact withdraw_goes cd s p assets who _ o price apart live made same some_ to_ may f0 has all free

/-- An account that owes nothing takes all of its collateral back from the
    deployed code, and the oracle is not asked. -/
theorem runtime_canWithdrawCollateralAll (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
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
  refine ⟨_,Verified.bytecode _ rfl cd s own,?_⟩
  rw [withdrawCollateral_called h named h1 h2, same_word (b := ⟨collateral s q,top_lt Nat.and_le_right⟩) all]
  exact canWithdrawCollateralAll cd s p who _ o price apart live made same to_ may none some_

/-! ### What the deployed code refuses

The checks above from calldata on, for the methods without a `bytes` argument
that have one of the messages first. The code reverts with exactly these bytes,
whatever is in the storage and whoever its callees are: none was called. -/

/-- The deployed code reverts with this message. -/
def CodeRefuses (cd : TxCall) (s : Own) (separator : Bytes32) (message : String) : Prop :=
  Runs cd s (Verified.code ++ wordsBytes [separator.val]) (.reverts (stringPayload message))

section
variable (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
include own

private theorem refused {message : String} (h : dispatch cd s = .reverts (stringPayload message)) :
    CodeRefuses cd s separator message := by
  have run := Verified.bytecode _ rfl cd s own
  rw [h] at run
  exact run

theorem runtime_withdraw_refuses (h : CallOf cd 0x5c2bea49 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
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

theorem runtime_borrow_refuses (h : CallOf cd 0x50d8cd4b 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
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

theorem runtime_withdrawCollateral_refuses (h : CallOf cd 0x8720316d 8) (named : Named cd)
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

theorem runtime_createMarket_refuses (h : CallOf cd 0x8c1358a2 5) (named : Named cd) :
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
theorem runtime_setFee_refuses (h : CallOf cd 0x2b4f013c 6) (named : Named cd) :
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
theorem runtime_enableLltv_refuses (h : CallOf cd 0x4d98a93b 1) :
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
theorem runtime_setAuthorizationWithSig_refuses (h : CallOf cd 0x8069218f 8) (h1 : cd.toCall 4 < 2^160)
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

/-- Another hash for this check alone. Of a pair it keeps the second word, and
    of the first whether it is odd where an account or its flags are named and
    whether it is 100% or more where a limit is. -/
private def parity (bs : List Nat) : Nat :=
  let b := beNat (bs.drop 32) 0
  let a := beNat (bs.take 32) 0
  100 + 10 * b + (if b = 120 then 2 * (a % 2) else if b = 6 then a % 2 else if b = 5 ∧ WAD.val ≤ a then 1 else 0)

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
theorem sites_hold : ∃ w : Site, w.Apart ∧ w.accounts = [0,1] ∧ ∀ cd : TxCall, cd.chain.hash = parity →
    (Address.ofWord cd.sender).val % 2 = 0 → (Address.ofWord (cd.toCall 4)).val = 0 →
    (∀ who, accountOf cd = some who → who.val ∈ [0,1]) →
    w.Meets cd ∧ Stranger w ⟨1,by decide⟩ cd ∧ (∀ id a, w.market = marketAt cd id ∧ w.seat a = positionAt cd id a) ∧
      ∀ L, WAD.val ≤ L → L < W → hashPair cd L 5 ∈ w.extra := by
  let w : Site := ⟨130,fun a => 1300 + 2 * (a % 2),[0,1],[1710,151]⟩
  have slot (k : Nat) : w.Slot k ↔ k ∈ [1,130,131,132,1710,151,1300,1301,1302,1303] := by
    unfold Site.Slot
    simp only [w, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    rw [show wadd 130 1 = 131 by decide, show wadd 130 2 = 132 by decide,
      show wadd (1300 + 2 * (0 % 2)) 1 = 1301 by decide, show wadd (1300 + 2 * (1 % 2)) 1 = 1303 by decide]
    constructor <;> intro h <;> omega
  refine ⟨w,⟨by decide,by decide,by decide,⟨by decide,by decide⟩,by rw [slot]; decide⟩,rfl,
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

/-- `lltvSmallerThanWad` says something where `L` is 100% or more: all of its
    premises hold together there, for any such `L`. -/
theorem lltv_premises (L : Nat) (big : WAD.val ≤ L) (lt : L < W) : ∃ (w : Site) (cd : TxCall) (s : Own),
    w.Apart ∧ w.Meets cd ∧ (recipientOf s).val ∈ w.accounts ∧ hashPair cd L 5 ∈ w.extra ∧
      s.slot (hashPair cd L 5) % W ≠ 1 := by
  obtain ⟨w,ap,on,all⟩ := sites_hold
  obtain ⟨meets,_,_,limits⟩ := all {borrower with chain.hash := parity, caller := 0} rfl (by decide) (by decide)
    fun _ e => by cases (show (none : Option Address) = some _ from e)
  exact ⟨w,_,{lent with store.slot := fun _ => 0},ap,meets,by rw [on]; decide,limits L big lt,fun e => nomatch (e : 0 = 1)⟩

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

/-- info: 'MorphoSpec.books_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms books_kept

/-- info: 'MorphoSpec.sumSupplySharesCorrect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumSupplySharesCorrect

/-- info: 'MorphoSpec.sumBorrowSharesCorrect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sumBorrowSharesCorrect

/-- info: 'MorphoSpec.feeInRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms feeInRange

/-- info: 'MorphoSpec.lltvSmallerThanWad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lltvSmallerThanWad

/-- info: 'MorphoSpec.authorizationStays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms authorizationStays

/-- info: 'MorphoSpec.userCannotLoseSupplyShares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms userCannotLoseSupplyShares

/-- info: 'MorphoSpec.userCannotGainBorrowShares' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms userCannotGainBorrowShares

/-- info: 'MorphoSpec.userCannotLoseCollateral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms userCannotLoseCollateral

/-- info: 'MorphoSpec.userWithoutBorrowCannotLoseCollateral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms userWithoutBorrowCannotLoseCollateral

/-- info: 'MorphoSpec.books_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms books_fresh

/-- info: 'MorphoSpec.solid_upheld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solid_upheld

/-- info: 'MorphoSpec.solid_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solid_fresh

/-- info: 'MorphoSpec.books_created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms books_created

/-- info: 'MorphoSpec.sites_hold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sites_hold

/-- info: 'MorphoSpec.lltv_premises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lltv_premises

/-- info: 'MorphoSpec.withdrawCollateral_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdrawCollateral_goes

/-- info: 'MorphoSpec.canWithdrawCollateralAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canWithdrawCollateralAll

/-- info: 'MorphoSpec.supply_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms supply_refuses

/-- info: 'MorphoSpec.repay_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repay_refuses

/-- info: 'MorphoSpec.withdraw_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdraw_refuses

/-- info: 'MorphoSpec.borrow_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms borrow_refuses

/-- info: 'MorphoSpec.supplyCollateral_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms supplyCollateral_refuses

/-- info: 'MorphoSpec.withdrawCollateral_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms withdrawCollateral_refuses

/-- info: 'MorphoSpec.liquidate_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms liquidate_refuses

/-- info: 'MorphoSpec.accrueInterest_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms accrueInterest_refuses

/-- info: 'MorphoSpec.flashLoan_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms flashLoan_refuses

/-- info: 'MorphoSpec.createMarket_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms createMarket_refuses

/-- info: 'MorphoSpec.owner_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owner_refuses

/-- info: 'MorphoSpec.setFee_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setFee_refuses

/-- info: 'MorphoSpec.setAuthorization_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setAuthorization_refuses

/-- info: 'MorphoSpec.setAuthorizationWithSig_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms setAuthorizationWithSig_refuses

/-- info: 'MorphoSpec.runtime_claim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_claim

/-- info: 'MorphoSpec.borrowLessThanSupply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms borrowLessThanSupply

/-- info: 'MorphoSpec.lltv_created' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lltv_created

/-- info: 'MorphoSpec.runtime_borrowLessThanSupply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_borrowLessThanSupply

/-- info: 'MorphoSpec.runtime_lltvSmallerThanWad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_lltvSmallerThanWad

/-- info: 'MorphoSpec.runtime_canWithdrawCollateralAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_canWithdrawCollateralAll

/-- info: 'MorphoSpec.runtime_withdraw_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_withdraw_refuses

/-- info: 'MorphoSpec.runtime_borrow_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_borrow_refuses

/-- info: 'MorphoSpec.runtime_withdrawCollateral_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_withdrawCollateral_refuses

/-- info: 'MorphoSpec.runtime_createMarket_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_createMarket_refuses

/-- info: 'MorphoSpec.runtime_setFee_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_setFee_refuses

/-- info: 'MorphoSpec.runtime_enableLltv_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_enableLltv_refuses

/-- info: 'MorphoSpec.runtime_setAuthorizationWithSig_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_setAuthorizationWithSig_refuses

/-- info: 'MorphoSpec.runtime_books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_books

end MorphoSpec
