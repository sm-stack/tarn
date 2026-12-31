-- SPDX-License-Identifier: MIT
/- What each part of the vault's methods does: what the asset is asked, what an
   answer of it counts for, and what a deposit and a withdrawal write. Spec.lean
   says what follows for every call. The shares are the token of TokenSpec.lean.

   The asset is foreign code. Whether it moves the balances that it says it
   moved is not covered: its answer to `balanceOf` is a parameter here. -/
import Tarn.Tx.Spec.Patterns
import Main
import TokenSpec
import Nested
import QuotientProof
import Tarn.Tx.Std.SafeERC20Proof
import Tarn.Tx.Spec.May

namespace VaultSpec
open Tarn hiding dispatch
open Tarn.Surface Tarn.Tx Token TokenSpec Vault4626 Nested

/-! ### What a share is worth

`S` is the number of shares and `h` what the asset says that the vault has. One
more of each is what the original calls virtual. -/

def toShares (S h assets : Nat) : Nat := assets * (S + 1) / (h + 1)
def toSharesUp (S h assets : Nat) : Nat := (assets * (S + 1) + h) / (h + 1)
def toAssets (S h shares : Nat) : Nat := shares * (h + 1) / (S + 1)
def toAssetsUp (S h shares : Nat) : Nat := (shares * (h + 1) + S) / (S + 1)

/-- A share is worth no less with `S'` and `h'` than with `S` and `h`. -/
def NoLess (S h S' h' : Nat) : Prop := (h + 1) * (S' + 1) ≤ (h' + 1) * (S + 1)

private theorem down {n d : Nat} : n / (d + 1) * (d + 1) ≤ n := Nat.div_mul_le_self ..
private theorem up {n d : Nat} : n ≤ (n + d) / (d + 1) * (d + 1) := by
  have a := Nat.div_add_mod (n + d) (d + 1)
  have b := Nat.mod_lt (n + d) (show 0 < d + 1 by omega)
  rw [Nat.mul_comm] at a
  omega

/-- More for more. -/
theorem toShares_mono {S h a b : Nat} (le : a ≤ b) : toShares S h a ≤ toShares S h b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ le)
theorem toAssets_mono {S h a b : Nat} (le : a ≤ b) : toAssets S h a ≤ toAssets S h b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ le)

/-- What comes in is worth what is made of it, or more. -/
theorem price_in {S h assets shares : Nat} (fair : shares * (h + 1) ≤ assets * (S + 1)) :
    NoLess S h (S + shares) (h + assets) := by
  unfold NoLess
  rw [show S + shares + 1 = (S + 1) + shares by omega, show h + assets + 1 = (h + 1) + assets by omega,
    Nat.mul_add, Nat.add_mul (h + 1) assets, Nat.mul_comm (h + 1) shares]
  omega

/-- What goes out is worth what is burned for it, or less, and is there. -/
theorem price_out {S h assets shares : Nat} (fair : assets * (S + 1) ≤ shares * (h + 1)) (some_ : shares ≤ S) :
    assets ≤ h ∧ NoLess S h (S - shares) (h - assets) := by
  have there : assets ≤ h := Nat.le_of_not_lt fun over => by
    have a := Nat.mul_le_mul_right (S + 1) (show h + 1 ≤ assets from over)
    have b := Nat.mul_le_mul_right (h + 1) some_
    rw [Nat.mul_comm (h + 1), Nat.add_mul S 1] at a
    omega
  refine ⟨there,?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le there
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le some_
  unfold NoLess
  rw [hm, hu] at fair ⊢
  simp only [Nat.add_sub_cancel_left, Nat.mul_add, Nat.add_mul, Nat.mul_comm] at fair ⊢
  omega

/-- What was just bought brings back no more than was paid for it. -/
theorem no_gain {S h assets shares : Nat} (fair : shares * (h + 1) ≤ assets * (S + 1)) :
    toAssets (S + shares) (h + assets) shares ≤ assets := by
  refine Nat.div_le_of_le_mul ?_
  rw [show h + assets + 1 = (h + 1) + assets by omega, show S + shares + 1 = (S + 1) + shares by omega,
    Nat.mul_add, Nat.add_mul, Nat.mul_comm (S + 1) assets]
  omega

/-! ### The asset -/

/-- The account runs this runtime with the word of the asset after it. -/
def Deployed (runtime : List Nat) (cd : TxCall) (asset : Address) : Prop :=
  cd.chain.codeAt (cd.self % 2^160) = runtime ++ wordsBytes [asset.val]

/-- The asset that a method calls is the one of the constructor. -/
def Named (cd : TxCall) (token : Address) : Prop := ∀ code asset, Deployed code cd asset → token = asset

/-- What an answer to `balanceOf` says: a word, or zero where there is none. -/
def said (r : Bool × List Nat) : Nat := if r.1 = true ∧ 32 ≤ r.2.length % W then replyAt r.2 0 else 0

/-- `balanceOf(this)`. -/
def asks (cd : TxCall) : List Nat := callData 0x70a08231 [cd.self % 2^160]

/-- The asset said in this state that the vault has `h`. -/
def Said (allowed : Allowed) (cd : TxCall) (s : Own) (token : Address) (h : Nat) : Prop :=
  ∃ r, allowed (.static token.val (W - 2) (asks cd)) s r ∧ h = said r

/-- The asset took this call, which left the vault as `t`. -/
def Took (allowed : Allowed) (token : Address) (input : List Nat) (s t : Own) : Prop :=
  ∃ g data st added, allowed (.call token.val 0 g input) s (.ok data st added) ∧ t = s.afterCall st added ∧
    Std.SafeERC20.Counts allowed token t data

section
variable {allowed : Allowed} {cd : TxCall} {s : Own} {post : Resolved → Prop}

private theorem slot_lt (s : Own) (q : Nat) : s.slot q % W < W := Nat.mod_lt _ (by decide)
private theorem low (a : Address) : a.val % 2^160 = a.val := Nat.mod_eq_of_lt a.bound
private theorem ofWord_val (n : Nat) : (Address.ofWord n).val = n % 2^160 := by simp only [tx_frame]
private theorem word_ext {a b : U256} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl
private theorem address_ext {a b : Address} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl

private theorem asset_eq {code : List Nat} {asset : Address} (own : Deployed code cd asset) : Config.asset cd s = .ok asset := by
  have own : cd.chain.codeAt (cd.self % 2^160) = code ++ wordsBytes [asset.val] := own
  have run : Run.wp (fun _ _ _ => False) ((Config.asset.toTx >>= fun a => pure [a.val]) cd s) fun
      | .returns out _ => out = [asset.val] | _ => False := by
    simp only [Config.asset, Run.wp_immutable own, tx_wp]
    rw [ofWord_val, Nat.mod_eq_of_lt (Nat.lt_trans asset.bound (show 2^160 < W by decide)), low]
  rw [Tx.bind_apply] at run
  unfold View.toTx at run
  split at run
  · rename_i a e
    rw [e]
    exact congrArg _ (address_ext (List.head_eq_of_cons_eq run))
  · exact run.elim

theorem asset_wp {k : Address → Tx (List Nat)} (no : ∀ e, post (.reverts e))
    (goes : ∀ token, Named cd token → Run.wp allowed (k token cd s) post) :
    Run.wp allowed ((Config.asset.toTx >>= k) cd s) post := by
  rw [Tx.bind_apply]
  unfold View.toTx
  split
  · rename_i token e
    exact goes token fun code asset own => Except.ok.inj (e.symm.trans (asset_eq own))
  · exact no _

theorem held_wp {k : U256 → Tx (List Nat)} (no : ∀ e, post (.reverts e))
    (goes : ∀ token (h : U256), Named cd token → Said allowed cd s token h.val → Run.wp allowed (k h cd s) post) :
    Run.wp allowed ((assetsHeld.toTx >>= k) cd s) post := by
  simp only [assetsHeld, Query.bind_eq, Query.view_eq, Tx.bind_assoc]
  refine asset_wp no fun token named => ?_
  simp only [Query.static_eq, Query.replySize_eq, View.address_eq, tx_wp]
  rw [low]
  intro r gave
  split
  · rename_i h
    have long : 0 + 32 ≤ r.2.length := by have := Nat.mod_le r.2.length W; have := h.2; omega
    simp only [Query.replyWord_eq, tx_wp]
    exact ⟨fun _ => goes token _ named ⟨r,gave,(ite_eq_left h).symm⟩,fun n => absurd long (Nat.not_le.mpr n)⟩
  · rename_i h
    exact goes token 0 named ⟨r,gave,(ite_eq_right h).symm⟩

/-- The quotients of Main.lean before any continuation. -/
theorem quotient_wp {x y d : U256} {k : U256 → Tx (List Nat)} (no : ∀ e, post (.reverts e))
    (goes : ∀ n : U256, d.val ≠ 0 → n.val = x.val * y.val / d.val → Run.wp allowed (k n cd s) post) :
    Run.wp allowed (((Solady.quotient x y d).toTx >>= k) cd s) post := by
  rw [Solady.quotient_exact]
  split
  · rename_i h; exact goes _ h.1 rfl
  · exact no _

theorem quotientUp_wp {x y d : U256} {k : U256 → Tx (List Nat)} (no : ∀ e, post (.reverts e))
    (goes : ∀ n : U256, d.val ≠ 0 → n.val = (x.val * y.val + (d.val - 1)) / d.val → Run.wp allowed (k n cd s) post) :
    Run.wp allowed (((Solady.quotientUp x y d).toTx >>= k) cd s) post := by
  rw [Solady.quotientUp_exact]
  split
  · rename_i h; exact goes _ h.1 rfl
  · exact no _

private theorem inc_val {x : U256} (h : (Solady.inc x).val ≠ 0) : (Solady.inc x).val = x.val + 1 := by
  have := x.bound
  change (x.val + 1) % 2^256 ≠ 0 at h
  change (x.val + 1) % 2^256 = _
  omega

section
variable {k : U256 → Tx (List Nat)} (no : ∀ e, post (.reverts e))
include no

/-! What an amount is converted to, before any continuation. -/

theorem sharesOf_wp {assets : U256} (goes : ∀ token h (n : U256), Named cd token → Said allowed cd s token h →
      n.val = toShares (supply s) h assets.val → Run.wp allowed (k n cd s) post) :
    Run.wp allowed (((sharesOf assets).toTx >>= k) cd s) post := by
  simp only [sharesOf, Query.bind_eq, Query.view_eq, Tx.bind_assoc, View.slot_eq, tx_wp]
  refine ⟨fun fits => held_wp no fun token h named gave => quotient_wp no fun n nz eq => goes token h.val n named gave ?_,
    fun _ => no _⟩
  rw [eq, inc_val nz]; rfl

theorem sharesOfUp_wp {assets : U256} (goes : ∀ token h (n : U256), Named cd token → Said allowed cd s token h →
      n.val = toSharesUp (supply s) h assets.val → Run.wp allowed (k n cd s) post) :
    Run.wp allowed (((sharesOfUp assets).toTx >>= k) cd s) post := by
  simp only [sharesOfUp, Query.bind_eq, Query.view_eq, Tx.bind_assoc, View.slot_eq, tx_wp]
  refine ⟨fun fits => held_wp no fun token h named gave => quotientUp_wp no fun n nz eq => goes token h.val n named gave ?_,
    fun _ => no _⟩
  rw [eq, inc_val nz]; rfl

theorem assetsOf_wp {shares : U256} (goes : ∀ token h (n : U256), Named cd token → Said allowed cd s token h →
      n.val = toAssets (supply s) h shares.val → Run.wp allowed (k n cd s) post) :
    Run.wp allowed (((assetsOf shares).toTx >>= k) cd s) post := by
  simp only [assetsOf, Query.bind_eq, Query.view_eq, Tx.bind_assoc, View.slot_eq]
  refine held_wp no fun token h named gave => ?_
  simp only [tx_wp]
  refine ⟨fun fits => quotient_wp no fun n nz eq => goes token h.val n named gave ?_,fun _ => no _⟩
  rw [eq, inc_val nz]; rfl

theorem assetsOfUp_wp {shares : U256} (goes : ∀ token h (n : U256), Named cd token → Said allowed cd s token h →
      n.val = toAssetsUp (supply s) h shares.val → Run.wp allowed (k n cd s) post) :
    Run.wp allowed (((assetsOfUp shares).toTx >>= k) cd s) post := by
  simp only [assetsOfUp, Query.bind_eq, Query.view_eq, Tx.bind_assoc, View.slot_eq]
  refine held_wp no fun token h named gave => ?_
  simp only [tx_wp]
  refine ⟨fun fits => quotientUp_wp no fun n nz eq => goes token h.val n named gave ?_,fun _ => no _⟩
  rw [eq, inc_val nz]; rfl
end

/-! ### Payments -/

private theorem gas_wp {k : Nat → Tx (List Nat)} :
    Run.wp allowed ((Tx.gas >>= k) cd s) post ↔ ∀ g, allowed .gas s g → Run.wp allowed (k (g % W) cd (s.after .gas g)) post :=
  Iff.rfl

section
variable {k : Unit → Tx (List Nat)} (no : ∀ e, post (.reverts e)) (halts : post .halts)
include no

/-- What follows a call of the asset runs only after one that counts. -/
theorem call_wp {selector : Nat} {args refusal : List Nat}
    (goes : ∀ token t, Named cd token → Took allowed token (callData selector args) s t → Run.wp allowed (k () cd t) post) :
    Run.wp allowed ((callAsset selector args refusal >>= k) cd s) post := by
  simp only [callAsset, Tx.bind_assoc]
  refine asset_wp no fun token named => ?_
  refine gas_wp.mpr fun g _ => ?_
  simp only [tx_wp]
  rw [low]
  refine ⟨fun d _ => no _,fun d st added gave => ?_⟩
  exact Std.SafeERC20.wp_answered (no _) fun counts => goes token _ named ⟨_,d,st,added,gave,rfl,counts⟩

include halts

/-- A deposit is paid first and then makes the shares. -/
theorem enter_wp {to : Address} {assets shares : U256} (apart : held cd to.val ≠ SUPPLY)
    (goes : ∀ token m t, Named cd token →
      Took allowed token (callData 0x23b872dd [cd.sender, cd.self % 2^160, assets.val]) s m →
      Minted cd m to.val shares.val t →
      Run.wp allowed (k () cd (t.emit ⟨[Deposit.topic, cd.sender, to.val],bytesOf 32 assets.val ++ bytesOf 32 shares.val⟩)) post) :
    Run.wp allowed ((enter to assets shares >>= k) cd s) post := by
  simp only [enter, Tx.bind_assoc, tx_wp]
  refine call_wp no fun token m named took => mint_wp allowed cd m to shares apart (fun _ => no _) (fun _ => halts) fun live t minted => ?_
  simp only [Deposit.emit, live, address_val (sender_lt cd), tx_wp]
  exact goes token m t named took minted
end

/-- `shares` of `owner` are burned, and the sender may do that. -/
structure Gone (cd : TxCall) (s : Own) (owner shares : Nat) (t : Own) : Prop where
  leave : owner = cd.sender ∨ Unlimited cd s owner ∨ shares ≤ limit cd s owner cd.sender
  stays : owner = cd.sender ∨ Unlimited cd s owner → limit cd t owner cd.sender = limit cd s owner cd.sender
  used : owner ≠ cd.sender → ¬ Unlimited cd s owner → limit cd t owner cd.sender = limit cd s owner cd.sender - shares
  covered : shares ≤ balance cd s owner
  supply : supply t = wsub (supply s) shares
  debited : balance cd t owner = balance cd s owner - shares
  others : ∀ q, q ∉ [SUPPLY, held cd owner, limitKey cd owner cd.sender] → t.slot q = s.slot q
  event : t.logs = s.logs ++ [⟨[Transfer.topic, owner, 0],bytesOf 32 shares⟩]

/-- A withdrawal burns the shares first and then pays. -/
theorem leave_wp {k : Unit → Tx (List Nat)} (no : ∀ e, post (.reverts e)) (halts : post .halts)
    {to owner : Address} {assets shares : U256} (apart : held cd owner.val ≠ SUPPLY)
    (a : limitKey cd owner.val cd.sender ≠ held cd owner.val) (b : limitKey cd owner.val cd.sender ≠ SUPPLY)
    (goes : ∀ token m t, Named cd token → Gone cd s owner.val shares.val m →
      Took allowed token (callData 0xa9059cbb [to.val, assets.val]) m t →
      Run.wp allowed (k () cd (t.emit ⟨[Withdraw.topic, cd.sender, to.val, owner.val],
        bytesOf 32 assets.val ++ bytesOf 32 shares.val⟩)) post) :
    Run.wp allowed ((leave to owner assets shares >>= k) cd s) post := by
  simp only [leave, spend, Tx.bind_assoc, tx_wp]
  have me := address_val (sender_lt cd)
  have last (m : Own) (same : ∀ q, q ≠ limitKey cd owner.val cd.sender → m.slot q = s.slot q) (logs : m.logs = s.logs)
      (fine : owner.val = cd.sender ∨ Unlimited cd s owner.val ∨ shares.val ≤ limit cd s owner.val cd.sender)
      (stays : owner.val = cd.sender ∨ Unlimited cd s owner.val →
        m.slot (limitKey cd owner.val cd.sender) % W = limit cd s owner.val cd.sender)
      (used : owner.val ≠ cd.sender → ¬ Unlimited cd s owner.val →
        m.slot (limitKey cd owner.val cd.sender) % W = limit cd s owner.val cd.sender - shares.val) :
      Run.wp allowed ((burnFrom owner shares >>= fun _ => callAsset 0xa9059cbb [to.val, assets.val] TransferFailed >>= fun _ =>
        Withdraw.emit (Address.ofWord cd.sender) to owner assets shares >>= k) cd m) post := by
    have balance_same : balance cd m owner.val = balance cd s owner.val := congrArg (· % W) (same _ a.symm)
    have supply_same : supply m = supply s := congrArg (· % W) (same _ b.symm)
    refine burn_wp allowed cd m owner shares apart (fun _ => no _) (fun _ => halts) fun live u burned => ?_
    have key : u.slot (limitKey cd owner.val cd.sender) = m.slot (limitKey cd owner.val cd.sender) := burned.others _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨b,a⟩)
    have gone : Gone cd s owner.val shares.val u := by
      refine ⟨fine,fun h => ?_,fun h n => ?_,balance_same ▸ burned.covered,supply_same ▸ burned.supply,
        balance_same ▸ burned.debited,fun q out => ?_,logs ▸ burned.event⟩
      · unfold limit; rw [key]; exact stays h
      · unfold limit; rw [key]; exact used h n
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
        refine (burned.others q ?_).trans (same q out.2.2)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨out.1,out.2.1⟩
    refine call_wp no fun token t named took => ?_
    simp only [Withdraw.emit, live, me, tx_wp]
    exact goes token u t named gone took
  simp only [Query.lift_eq, limit_wp, me, tx_wp, decide_eq_true_eq, decide_eq_false_iff_not]
  have ne {h : ¬ Address.ofWord cd.sender = owner} : owner.val ≠ cd.sender := fun e => h (address_ext (me.trans e.symm))
  refine ⟨fun h => ⟨fun p => ⟨fun inf => ⟨fun enough => ⟨fun _ => halts,fun _ => ?_⟩,fun _ => no _⟩,fun inf => ?_⟩,fun p => ?_⟩,fun h => ?_⟩
  · have finite : ¬ Unlimited cd s owner.val := fun u => u.elim p fun e => inf (word_ext e)
    have enough : shares.val ≤ limit cd s owner.val cd.sender := enough
    have small : limit cd s owner.val cd.sender < W := slot_lt ..
    refine last _ (fun q n => by simp only [n, tx_frame]) rfl (.inr (.inr enough))
      (fun h' => absurd h' fun u => u.elim (ne (h := h)) finite) fun _ _ => ?_
    simp only [tx_frame]
    show wsub (limit cd s owner.val cd.sender) shares.val % W = _
    unfold wsub W at *
    omega
  · have u : Unlimited cd s owner.val := .inr (congrArg Word256.val (Decidable.not_not.mp inf))
    exact last s (fun _ _ => rfl) rfl (.inr (.inl u)) (fun _ => rfl) fun _ n => absurd u n
  · have u : Unlimited cd s owner.val := .inl (Decidable.not_not.mp p)
    exact last s (fun _ _ => rfl) rfl (.inr (.inl u)) (fun _ => rfl) fun _ n => absurd u n
  · have e : owner.val = cd.sender := by rw [← Decidable.not_not.mp h]; exact me
    exact last s (fun _ _ => rfl) rfl (.inl e) (fun _ => rfl) fun n _ => absurd e n

/-! ### The four methods that move assets -/

/-- An asset that says that the vault has `h` and does not call it back: a call
    of the asset leaves the storage of the vault as it was. -/
def Quiet (cd : TxCall) (asset : Address) (h : Nat) : Allowed := fun q s a =>
  match q, a with
  | .static to _ input, r => to = asset.val → input = asks cd → said r = h
  | .call .., .ok _ st _ => ∀ k, k < W → st.slot k % W = s.slot k % W
  | _, _ => True

/-- `assets` were asked for by `transferFrom` and `shares` made for `to`. -/
structure Deposited (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h to assets shares : Nat) (t : Own) :
    Prop where
  paid : ∃ m, Took allowed asset (callData 0x23b872dd [cd.sender, cd.self % 2^160, assets]) s m
  fair : shares * (h + 1) ≤ assets * (supply s + 1)
  supply : supply t = supply s + shares
  credited : balance cd t to = (balance cd s to + shares) % W
  others : ∀ k, k < W → k ∉ [SUPPLY, held cd to] → t.slot k % W = s.slot k % W
  event : ∃ added, t.logs = s.logs ++ added ++
    [⟨[Transfer.topic, 0, to],bytesOf 32 shares⟩, ⟨[Deposit.topic, cd.sender, to],bytesOf 32 assets ++ bytesOf 32 shares⟩]

/-- `shares` of `owner` were burned, which the sender may do, and `to` was sent
    `assets` by `transfer`. -/
structure Withdrawn (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h to owner assets shares : Nat)
    (t : Own) : Prop where
  leave : owner = cd.sender ∨ Unlimited cd s owner ∨ shares ≤ limit cd s owner cd.sender
  stays : owner = cd.sender ∨ Unlimited cd s owner → limit cd t owner cd.sender = limit cd s owner cd.sender
  used : owner ≠ cd.sender → ¬ Unlimited cd s owner → limit cd t owner cd.sender = limit cd s owner cd.sender - shares
  paid : ∃ m n, Gone cd s owner shares m ∧ Took allowed asset (callData 0xa9059cbb [to, assets]) m n
  fair : assets * (supply s + 1) ≤ shares * (h + 1)
  covered : shares ≤ balance cd s owner
  supply : supply t = wsub (supply s) shares
  debited : balance cd t owner = balance cd s owner - shares
  others : ∀ k, k < W → k ∉ [SUPPLY, held cd owner, limitKey cd owner cd.sender] → t.slot k % W = s.slot k % W
  event : ∃ added, t.logs = s.logs ++ [⟨[Transfer.topic, owner, 0],bytesOf 32 shares⟩] ++ added ++
    [⟨[Withdraw.topic, cd.sender, to, owner],bytesOf 32 assets ++ bytesOf 32 shares⟩]

private theorem key_lt (cd : TxCall) (parts : List (Nat × Nat × Nat)) : keccakOf cd.toCall parts < W := Nat.mod_lt _ (by decide)

section
variable {asset : Address} {h : Nat} {code : List Nat} (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a)
  (own : Deployed code cd asset)
include quiet own

private theorem said_is {token : Address} {n : Nat} (named : Named cd token) (gave : Said allowed cd s token n) : n = h := by
  obtain ⟨r,gave,e⟩ := gave
  rw [named code asset own] at gave
  exact e.trans (quiet _ _ _ gave rfl rfl)

omit own in
private theorem took_same {token : Address} {input : List Nat} {t : Own} (took : Took allowed token input s t) :
    (∀ k, k < W → t.slot k % W = s.slot k % W) ∧ ∃ added, t.logs = s.logs ++ added := by
  obtain ⟨g,d,st,added,gave,rfl,_⟩ := took
  exact ⟨quiet _ _ _ gave,added,rfl⟩

private theorem entered {token to : Address} {assets shares : U256} {m t : Own} (named : Named cd token)
    (took : Took allowed token (callData 0x23b872dd [cd.sender, cd.self % 2^160, assets.val]) s m)
    (minted : Minted cd m to.val shares.val t) (fair : shares.val * (h + 1) ≤ assets.val * (supply s + 1)) :
    Deposited allowed cd s asset h to.val assets.val shares.val
      (t.emit ⟨[Deposit.topic, cd.sender, to.val],bytesOf 32 assets.val ++ bytesOf 32 shares.val⟩) := by
  obtain ⟨same,added,logs⟩ := took_same quiet took
  have e := named code asset own
  subst e
  refine ⟨⟨m,took⟩,fair,?_,?_,fun k lt out => ?_,added,?_⟩
  · exact minted.supply.trans (congrArg (· + shares.val) (same _ (by decide)))
  · exact minted.credited.trans (congrArg (fun n => (n + shares.val) % W) (same _ (key_lt ..)))
  · exact (congrArg (· % W) (minted.others k out)).trans (same k lt)
  · show t.logs ++ _ = _
    rw [minted.event, logs, List.append_assoc]; rfl

private theorem left {token to owner : Address} {assets shares : U256} {m t : Own} (named : Named cd token)
    (gone : Gone cd s owner.val shares.val m) (took : Took allowed token (callData 0xa9059cbb [to.val, assets.val]) m t)
    (fair : assets.val * (supply s + 1) ≤ shares.val * (h + 1)) :
    Withdrawn allowed cd s asset h to.val owner.val assets.val shares.val
      (t.emit ⟨[Withdraw.topic, cd.sender, to.val, owner.val],bytesOf 32 assets.val ++ bytesOf 32 shares.val⟩) := by
  obtain ⟨same,added,logs⟩ := took_same quiet took
  have e := named code asset own
  subst e
  have key : limit cd t owner.val cd.sender = limit cd m owner.val cd.sender := same _ (key_lt ..)
  refine ⟨gone.leave,fun h => key.trans (gone.stays h),fun h n => key.trans (gone.used h n),⟨m,t,gone,took⟩,fair,gone.covered,
    ?_,?_,fun k lt out => ?_,added,?_⟩
  · exact (show supply t = supply m from same _ (by decide)).trans gone.supply
  · exact (show balance cd t owner.val = balance cd m owner.val from same _ (key_lt ..)).trans gone.debited
  · exact (same k lt).trans (congrArg (· % W) (gone.others k out))
  · show t.logs ++ _ = _
    rw [logs, gone.event]

/-- What a method that moves assets may end in besides a return: a revert, of
    which all is undone, or the halt of a write in a static frame. -/
def Undone : Resolved → Prop
  | .reverts _ | .halts => True
  | _ => False

/-- A `deposit` that returns made the shares that the assets are worth, rounded
    down, for a payment that the asset took. -/
theorem deposit_result (assets : U256) (to : Address) (apart : held cd to.val ≠ SUPPLY) :
    (deposit assets to cd s).ends allowed (fun out t => out.val = toShares (supply s) h assets.val ∧
      Deposited allowed cd s asset h to.val assets.val out.val t) Undone := by
  refine RunWith.ends_iff.mpr ?_
  simp only [deposit, Query.lift_eq, Tx.bind_assoc]
  refine sharesOf_wp (fun _ => trivial) fun token n shares named gave eq => ?_
  obtain rfl := said_is quiet own named gave
  exact enter_wp (fun _ => trivial) trivial apart fun token m t named took minted =>
    seen_returns.mpr ⟨eq,entered quiet own named took minted (eq ▸ down)⟩

/-- A `mint` that returns made exactly the shares asked for and took the assets
    that they are worth, rounded up. -/
theorem mint_result (shares : U256) (to : Address) (apart : held cd to.val ≠ SUPPLY) :
    (Vault4626.mint shares to cd s).ends allowed (fun out t => out.val = toAssetsUp (supply s) h shares.val ∧
      Deposited allowed cd s asset h to.val out.val shares.val t) Undone := by
  refine RunWith.ends_iff.mpr ?_
  simp only [Vault4626.mint, Query.lift_eq, Tx.bind_assoc]
  refine assetsOfUp_wp (fun _ => trivial) fun token n assets named gave eq => ?_
  obtain rfl := said_is quiet own named gave
  exact enter_wp (fun _ => trivial) trivial apart fun token m t named took minted =>
    seen_returns.mpr ⟨eq,entered quiet own named took minted (eq ▸ up)⟩

/-- A `withdraw` that returns sent exactly the assets asked for and burned the
    shares that they are worth, rounded up. -/
theorem withdraw_result (assets : U256) (to owner : Address) (apart : held cd owner.val ≠ SUPPLY)
    (a : limitKey cd owner.val cd.sender ≠ held cd owner.val) (b : limitKey cd owner.val cd.sender ≠ SUPPLY) :
    (withdraw assets to owner cd s).ends allowed (fun out t => out.val = toSharesUp (supply s) h assets.val ∧
      Withdrawn allowed cd s asset h to.val owner.val assets.val out.val t) Undone := by
  refine RunWith.ends_iff.mpr ?_
  simp only [withdraw, sharesHeld, balanceSlot, Query.lift_eq, Query.bind_eq, Query.view_eq, View.slot_eq, Tx.bind_assoc,
    slot_wp, tx_wp]
  refine assetsOf_wp (fun _ => trivial) fun _ _ most _ _ _ => ?_
  simp only [tx_wp]
  refine ⟨fun _ => ?_,fun _ => trivial⟩
  refine sharesOfUp_wp (fun _ => trivial) fun token n shares named gave eq => ?_
  obtain rfl := said_is quiet own named gave
  exact leave_wp (fun _ => trivial) trivial apart a b fun token m t named gone took =>
    seen_returns.mpr ⟨eq,left quiet own named gone took (eq ▸ up)⟩

/-- A `redeem` that returns burned exactly the shares asked for and sent the
    assets that they are worth, rounded down. -/
theorem redeem_result (shares : U256) (to owner : Address) (apart : held cd owner.val ≠ SUPPLY)
    (a : limitKey cd owner.val cd.sender ≠ held cd owner.val) (b : limitKey cd owner.val cd.sender ≠ SUPPLY) :
    (redeem shares to owner cd s).ends allowed (fun out t => out.val = toAssets (supply s) h shares.val ∧
      Withdrawn allowed cd s asset h to.val owner.val out.val shares.val t) Undone := by
  refine RunWith.ends_iff.mpr ?_
  simp only [redeem, sharesHeld, balanceSlot, Query.lift_eq, Query.bind_eq, Query.view_eq, View.slot_eq, Tx.bind_assoc,
    slot_wp, tx_wp]
  refine ⟨fun _ => ?_,fun _ => trivial⟩
  refine assetsOf_wp (fun _ => trivial) fun token n assets named gave eq => ?_
  obtain rfl := said_is quiet own named gave
  exact leave_wp (fun _ => trivial) trivial apart a b fun token m t named gone took =>
    seen_returns.mpr ⟨eq,left quiet own named gone took (eq ▸ down)⟩

/-! The six methods that only say what an amount is worth. -/

theorem sharesOf_result (n : U256) : (sharesOf n).toTx cd s |>.ends allowed
    (fun out t => out.val = toShares (supply s) h n.val ∧ t = s) Undone := by
  refine RunWith.ends_iff.mpr (sharesOf_wp (fun _ => trivial) fun token _ out named gave eq => ?_)
  obtain rfl := said_is quiet own named gave
  exact seen_returns.mpr ⟨eq,rfl⟩
theorem sharesOfUp_result (n : U256) : (sharesOfUp n).toTx cd s |>.ends allowed
    (fun out t => out.val = toSharesUp (supply s) h n.val ∧ t = s) Undone := by
  refine RunWith.ends_iff.mpr (sharesOfUp_wp (fun _ => trivial) fun token _ out named gave eq => ?_)
  obtain rfl := said_is quiet own named gave
  exact seen_returns.mpr ⟨eq,rfl⟩
theorem assetsOf_result (n : U256) : (assetsOf n).toTx cd s |>.ends allowed
    (fun out t => out.val = toAssets (supply s) h n.val ∧ t = s) Undone := by
  refine RunWith.ends_iff.mpr (assetsOf_wp (fun _ => trivial) fun token _ out named gave eq => ?_)
  obtain rfl := said_is quiet own named gave
  exact seen_returns.mpr ⟨eq,rfl⟩
theorem assetsOfUp_result (n : U256) : (assetsOfUp n).toTx cd s |>.ends allowed
    (fun out t => out.val = toAssetsUp (supply s) h n.val ∧ t = s) Undone := by
  refine RunWith.ends_iff.mpr (assetsOfUp_wp (fun _ => trivial) fun token _ out named gave eq => ?_)
  obtain rfl := said_is quiet own named gave
  exact seen_returns.mpr ⟨eq,rfl⟩
end
end
end VaultSpec

axioms_within [propext, Quot.sound] for
  VaultSpec.toShares_mono VaultSpec.toAssets_mono VaultSpec.price_in
  VaultSpec.price_out VaultSpec.no_gain VaultSpec.asset_wp
  VaultSpec.held_wp VaultSpec.quotient_wp VaultSpec.quotientUp_wp
  VaultSpec.sharesOf_wp VaultSpec.sharesOfUp_wp VaultSpec.assetsOf_wp
  VaultSpec.assetsOfUp_wp VaultSpec.call_wp VaultSpec.enter_wp
  VaultSpec.leave_wp VaultSpec.deposit_result VaultSpec.mint_result
  VaultSpec.withdraw_result VaultSpec.redeem_result VaultSpec.sharesOf_result
  VaultSpec.sharesOfUp_result VaultSpec.assetsOf_result VaultSpec.assetsOfUp_result
