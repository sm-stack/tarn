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
import Spec.Runtime

set_option maxRecDepth 16000

namespace MorphoSpec
open Tarn hiding dispatch
open Tarn.Tx
open Tarn.Surface hiding CallBytes

theorem kept {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves (Sound w)) :=
  @Proof.kept w ap ok clean cd s c i

theorem solvent {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s)
      (Leaves fun t => borrowAssets t w.market ≤ supplyAssets t w.market) :=
  @Proof.solvent w ap ok clean cd s c i

theorem owner_only (cd : TxCall) (s : Own) (other : Address.ofWord cd.sender ≠ ownerOf s) :
    (∀ who, setOwner who cd s = .reverts (stringPayload "not owner")) ∧
    (∀ who, setFeeRecipient who cd s = .reverts (stringPayload "not owner")) ∧
    (∀ irm, enableIrm irm cd s = .reverts (stringPayload "not owner")) ∧
    (∀ lltv, enableLltv lltv cd s = .reverts (stringPayload "not owner")) ∧
    ∀ p fee, setFee p fee cd s = .reverts (stringPayload "not owner") :=
  @Proof.owner_only cd s other

theorem strangers (allowed : Allowed) (cd : TxCall) (s : Own) (who : Address) (no : ¬ Trusted cd s who) :
    (∀ p assets shares to, Run.wp allowed (withdraw p assets shares who to cd s) (Returned fun _ => False)) ∧
    (∀ p assets shares to, Run.wp allowed (borrow p assets shares who to cd s) (Returned fun _ => False)) ∧
    ∀ p assets to, Run.wp allowed ((withdrawCollateral p assets who to >>= fun _ => pure []) cd s)
        (Returned fun _ => False) :=
  @Proof.strangers allowed cd s who no

theorem borrow_healthy (cd : TxCall) (s : Own) (p : MarketParams) (a n : U256) (who to : Address) (price : Nat)
    (lt : price < W) :
    Run.wp (Quoted p.oracle price) (borrow p a n who to cd s) (Returned fun t =>
      Healthy t (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) :=
  @Proof.borrow_healthy cd s p a n who to price lt

theorem withdrawCollateral_healthy (cd : TxCall) (s : Own) (p : MarketParams) (a : U256) (who to : Address)
    (price : Nat)
    (lt : price < W) :
    Run.wp (Quoted p.oracle price) ((withdrawCollateral p a who to >>= fun _ => pure []) cd s) (Returned fun t =>
      Healthy t (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) :=
  @Proof.withdrawCollateral_healthy cd s p a who to price lt

theorem healthy_stays (cd : TxCall) (s : Own) (p : MarketParams) (who : Address) (a n : U256) (d : CallBytes)
    (price : Nat)
    (lt : price < W) (same : Current cd s (marketAt cd (idOf cd p)))
    (ok : Healthy s (marketAt cd (idOf cd p)) (positionAt cd (idOf cd p) who.val) price p.lltv.val) :
    Run.wp (Quoted p.oracle price) (liquidate p who a n d cd s) (Returned fun _ => False) :=
  @Proof.healthy_stays cd s p who a n d price lt same ok

theorem pays_answers (oracle : Address) (price : Nat) (lt : price < W) (s : Own) :
    (∀ to, ∃ n, Pays oracle price (.codeSize to) s n) ∧
    (∀ to v g i, ∃ r, Pays oracle price (.call to v g i) s r) ∧
    ∀ to g i, ∃ r, Pays oracle price (.static to g i) s r :=
  @Proof.pays_answers oracle price lt s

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
      supplyShares t q = supplyShares s q + minted ∧ borrowAssets t m = borrowAssets s m :=
  @Proof.supply_goes cd s p assets who d o price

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
      supplyShares t q = supplyShares s q - burned ∧ borrowAssets t m = borrowAssets s m :=
  @Proof.withdraw_goes cd s p assets who to o price

theorem repay_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who : Address) (d : CallBytes)
    (o : Address) (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    let cleared := assets.val * (borrowTotal s m + 1000000) / (borrowAssets s m + 1)
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → who.val ≠ 0 → d.len = 0 →
    assets.val * (borrowTotal s m + 1000000) < W → cleared ≤ borrowShares s q → cleared ≤ borrowTotal s m →
    Run.wp (Pays o price) (repay p assets 0 who d cd s) fun r => ∃ t, r = .returns [assets.val,cleared] t ∧
      borrowAssets t m = borrowAssets s m - assets.val ∧ borrowTotal t m = borrowTotal s m - cleared ∧
      borrowShares t q = borrowShares s q - cleared ∧ supplyAssets t m = supplyAssets s m :=
  @Proof.repay_goes cd s p assets who d o price

theorem setOwner_returns (cd : TxCall) (s : Own) (new : Address) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : new ≠ ownerOf s) :
    ∃ t, setOwner new cd s = .pure () t ∧ ownerOf t = new :=
  @Proof.setOwner_returns cd s new live by_ other

theorem setOwner_goes (allowed : Allowed) (cd : TxCall) (s : Own) (new : Address) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : new ≠ ownerOf s) :
    Run.wp allowed ((setOwner new >>= fun _ => pure []) cd s) fun r =>
      ∃ t, r = .returns [] t ∧ ownerOf t = new :=
  @Proof.setOwner_goes allowed cd s new live by_ other

theorem createMarket_goes (allowed : Allowed) (cd : TxCall) (s : Own) (p : MarketParams) :
    let m := marketAt cd (idOf cd p)
    let q := hashPair cd (idOf cd p) 8
    [m, wadd m 1, wadd m 2, q, wadd q 1, wadd q 2, wadd q 3, wadd q 4].Pairwise (· ≠ ·) → cd.static = false →
    p.irm.val = 0 → s.slot (hashPair cd p.irm.val 4) % W = 1 → s.slot (hashPair cd p.lltv.val 5) % W = 1 →
    lastUpdate s m = 0 →
    Run.wp allowed ((createMarket p >>= fun _ => pure []) cd s) fun r => ∃ t, r = .returns [] t ∧
      lastUpdate t m = cd.blockCtx.timestamp % W % 2^128 ∧ s.slot m = t.slot m ∧
          s.slot (wadd m 1) = t.slot (wadd m 1) ∧
      (Address.ofWord (t.slot q % W)) = p.loanToken :=
  @Proof.createMarket_goes allowed cd s p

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
      borrowShares t q = borrowShares s q + owed ∧ supplyAssets t m = supplyAssets s m :=
  @Proof.borrow_goes cd s p assets who to price lt

theorem withdrawCollateral_goes (cd : TxCall) (s : Own) (p : MarketParams) (assets : U256) (who to : Address)
    (o : Address) (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → assets.val ≠ 0 → to.val ≠ 0 → Trusted cd s who →
    borrowShares s q = 0 → assets.val ≤ collateral s q →
    Run.wp (Pays o price) ((withdrawCollateral p assets who to >>= fun _ => pure []) cd s) fun r =>
      ∃ t, r = .returns [] t ∧ collateral t q = collateral s q - assets.val ∧ borrowShares t q = 0 ∧
        supplyShares t q = supplyShares s q ∧ t.slot m = s.slot m ∧ t.slot (wadd m 1) = s.slot (wadd m 1) :=
  @Proof.withdrawCollateral_goes cd s p assets who to o price

theorem canWithdrawCollateralAll (cd : TxCall) (s : Own) (p : MarketParams) (who to : Address) (o : Address)
    (price : Nat) :
    let m := marketAt cd (idOf cd p)
    let q := positionAt cd (idOf cd p) who.val
    Apart m q → cd.static = false → Exists s m → Current cd s m → to.val ≠ 0 → Trusted cd s who →
    borrowShares s q = 0 → collateral s q ≠ 0 →
    Run.wp (Pays o price) ((withdrawCollateral p ⟨collateral s q,top_lt Nat.and_le_right⟩ who to >>= fun _ => pure
        []) cd s)
      fun r => ∃ t, r = .returns [] t ∧ collateral t q = 0 :=
  @Proof.canWithdrawCollateralAll cd s p who to o price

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
      t.slot (allowedAt cd a.authorizer.val a.authorized.val) = boolWord a.isAuthorized) :=
  @Proof.signature_result allowed cd s separator own a g apart

theorem fresh {w : Watch} (ap : w.Apart) (s : Own) (empty : ∀ q, q ≠ 0 → s.slot q = 0) (none : w.least = 0)
    (o : ∀ o, w.owner = some o → ownerOf s = o) : Sound w s :=
  @Proof.fresh w ap s empty none o

theorem created {w : Watch} (ap : w.Apart) (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own)
    (empty : ∀ q, s.slot q = 0) (none : w.least = 0) (o : ∀ o, w.owner = some o → Address.ofWord (wordAt args 0) = o) :
    Run.wp allowed (create image args cd s) (Leaves (Sound w)) :=
  @Proof.created w ap allowed image args cd s empty none o

theorem nonce_rises {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => s.slot w.nonce % W ≤ t.slot w.nonce % W) :=
  @Proof.nonce_rises w ap ok clean cd s c i

theorem owner_stays {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (c : Clean w cd) (i : Sound w s) (o : Address) (is : w.owner = some o) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => ownerOf t = o) :=
  @Proof.owner_stays w ap ok clean cd s c i o is

section Rules
variable {w : Site} (ap : SlotsApart w.spans) (ok : TxCall → Bool) (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall)
  (s : Own) (c : w.Meets cd)
include ap meets c

theorem books_kept (i : Books w s) : Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves (Books w)) :=
  @Proof.books_kept w ap ok meets cd s c i

theorem sumSupplySharesCorrect (i : Books w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => supplyTotal t w.market = (w.accounts.map fun a => supplyShares t (w.seat a)).sum) :=
  @Proof.sumSupplySharesCorrect w ap ok meets cd s c i

theorem sumBorrowSharesCorrect (i : Books w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => borrowTotal t w.market = (w.accounts.map fun a => borrowShares t (w.seat a)).sum) :=
  @Proof.sumBorrowSharesCorrect w ap ok meets cd s c i

theorem borrowLessThanSupply (i : Covered w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => (recipientOf t).val ∈ w.accounts ∧ borrowAssets t w.market ≤ supplyAssets t w.market) :=
  @Proof.borrowLessThanSupply w ap ok meets cd s c i

theorem feeInRange (i : Fair w s) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => (recipientOf t).val ∈ w.accounts ∧ feeOf t w.market ≤ MAX_FEE.val) :=
  @Proof.feeInRange w ap ok meets cd s c i

theorem lltvSmallerThanWad (listed : (recipientOf s).val ∈ w.accounts) {L : Nat}
    (at_ : WAD.val ≤ L → hashPair cd L 5 ∈ w.extra) (i : s.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :=
  @Proof.lltvSmallerThanWad w ap ok meets cd s c listed L at_ i

theorem authorizationStays (listed : (recipientOf s).val ∈ w.accounts) {who by_ : Address}
    (at_ : allowedAt cd who.val by_.val ∈ w.extra) : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => t.slot (allowedAt cd who.val by_.val) % W = s.slot (allowedAt cd who.val by_.val) % W) :=
  @Proof.authorizationStays w ap ok meets cd s c listed who by_ at_

section
variable {who : Address} (mem : who.val ∈ w.accounts) (strangers : ∀ cd, ok cd = true → Stranger w who cd)
  (stranger : Stranger w who cd) (listed : (recipientOf s).val ∈ w.accounts) (flags : ∀ q ∈ w.extra, s.slot q % W ≠ 1)
include mem strangers stranger listed flags

theorem userCannotLoseSupplyShares : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => supplyShares s (w.seat who.val) ≤ supplyShares t (w.seat who.val)) :=
  @Proof.userCannotLoseSupplyShares w ap ok meets cd s c who mem strangers stranger listed flags

theorem userCannotGainBorrowShares : Run.wp (Reentered (calls ok)) (dispatch cd s)
    (Leaves fun t => borrowShares t (w.seat who.val) ≤ borrowShares s (w.seat who.val)) :=
  @Proof.userCannotGainBorrowShares w ap ok meets cd s c who mem strangers stranger listed flags

theorem userCannotLoseCollateral
    (spared : ∀ cd, ok cd = true → Prelude.selector cd.toCall = 0xd8eabcb8 → accountOf cd ≠ some who)
    (spares : Prelude.selector cd.toCall = 0xd8eabcb8 → accountOf cd ≠ some who) :
    Run.wp (Reentered (calls ok)) (dispatch cd s)
      (Leaves fun t => collateral s (w.seat who.val) ≤ collateral t (w.seat who.val)) :=
  @Proof.userCannotLoseCollateral w ap ok meets cd s c who mem strangers stranger listed flags spared spares

theorem userWithoutBorrowCannotLoseCollateral (none : borrowShares s (w.seat who.val) = 0) :
    Run.wp (Reentered (calls ok)) (dispatch cd s) (Leaves fun t => borrowShares t (w.seat who.val) = 0 ∧
      collateral s (w.seat who.val) ≤ collateral t (w.seat who.val)) :=
  @Proof.userWithoutBorrowCannotLoseCollateral w ap ok meets cd s c who mem strangers stranger listed flags none

end

end Rules

theorem books_fresh {w : Site} (ap : SlotsApart w.spans) (zero : 0 ∈ w.accounts) (s : Own) (empty : ∀ q, q ≠ 0 → s.slot q = 0) :
    Books w s ∧ Fair w s ∧ Covered w s :=
  @Proof.books_fresh w ap zero s empty

theorem books_created {w : Site} (ap : SlotsApart w.spans) (zero : 0 ∈ w.accounts) (allowed : Allowed) (image args : List Nat)
    (cd : TxCall) (s : Own) (empty : ∀ q, s.slot q = 0) :
    Run.wp allowed (create image args cd s) (Leaves fun t => Books w t ∧ Fair w t ∧ Covered w t) :=
  @Proof.books_created w ap zero allowed image args cd s empty

theorem lltv_created (allowed : Allowed) (image args : List Nat) (cd : TxCall) (s : Own) (empty : ∀ q, s.slot q = 0)
    {L : Nat} (apart : hashPair cd L 5 ≠ 0) :
    Run.wp allowed (create image args cd s) (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :=
  @Proof.lltv_created allowed image args cd s empty L apart

theorem solid_upheld (w : Site) (ap : SlotsApart w.spans) : Upholds w.Meets (Solid w) dispatch :=
  @Proof.solid_upheld w ap

theorem solid_fresh {w : Site} (ap : SlotsApart w.spans) (zero : 0 ∈ w.accounts) (s : Own)
    (empty : ∀ q, q ≠ 0 → s.slot q = 0) : Solid w s :=
  @Proof.solid_fresh w ap zero s empty

section
variable (cd : TxCall) (s : Own) (p : MarketParams)

theorem supply_refuses (assets shares : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (supply p assets shares who d) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (supply p assets shares who d) "inconsistent input") ∧
    (made → OneOf assets shares → who.val = 0 → Refuses cd s (supply p assets shares who d) "zero address") :=
  @Proof.supply_refuses cd s p assets shares who d

theorem repay_refuses (assets shares : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (repay p assets shares who d) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (repay p assets shares who d) "inconsistent input") ∧
    (made → OneOf assets shares → who.val = 0 → Refuses cd s (repay p assets shares who d) "zero address") :=
  @Proof.repay_refuses cd s p assets shares who d

theorem withdraw_refuses (assets shares : U256) (who to : Address) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (withdraw p assets shares who to) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (withdraw p assets shares who to) "inconsistent input") ∧
    (made → OneOf assets shares → to.val = 0 → Refuses cd s (withdraw p assets shares who to) "zero address") ∧
    (made → OneOf assets shares → to.val ≠ 0 → ¬ Trusted cd s who →
      Refuses cd s (withdraw p assets shares who to) "unauthorized") :=
  @Proof.withdraw_refuses cd s p assets shares who to

theorem borrow_refuses (assets shares : U256) (who to : Address) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (borrow p assets shares who to) "market not created") ∧
    (made → ¬ OneOf assets shares → Refuses cd s (borrow p assets shares who to) "inconsistent input") ∧
    (made → OneOf assets shares → to.val = 0 → Refuses cd s (borrow p assets shares who to) "zero address") ∧
    (made → OneOf assets shares → to.val ≠ 0 → ¬ Trusted cd s who →
      Refuses cd s (borrow p assets shares who to) "unauthorized") :=
  @Proof.borrow_refuses cd s p assets shares who to

theorem supplyCollateral_refuses (assets : U256) (who : Address) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (supplyCollateral p assets who d) "market not created") ∧
    (made → assets.val = 0 → Refuses cd s (supplyCollateral p assets who d) "zero assets") ∧
    (made → assets.val ≠ 0 → who.val = 0 → Refuses cd s (supplyCollateral p assets who d) "zero address") :=
  @Proof.supplyCollateral_refuses cd s p assets who d

theorem withdrawCollateral_refuses (assets : U256) (who to : Address) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (withdrawCollateral p assets who to) "market not created") ∧
    (made → assets.val = 0 → Refuses cd s (withdrawCollateral p assets who to) "zero assets") ∧
    (made → assets.val ≠ 0 → to.val = 0 → Refuses cd s (withdrawCollateral p assets who to) "zero address") ∧
    (made → assets.val ≠ 0 → to.val ≠ 0 → ¬ Trusted cd s who →
      Refuses cd s (withdrawCollateral p assets who to) "unauthorized") :=
  @Proof.withdrawCollateral_refuses cd s p assets who to

theorem liquidate_refuses (who : Address) (seized repaid : U256) (d : CallBytes) :
    let made := Exists s (marketAt cd (idOf cd p))
    (¬ made → Refuses cd s (liquidate p who seized repaid d) "market not created") ∧
    (made → ¬ OneOf seized repaid → Refuses cd s (liquidate p who seized repaid d) "inconsistent input") :=
  @Proof.liquidate_refuses cd s p who seized repaid d

theorem accrueInterest_refuses (no : ¬ Exists s (marketAt cd (idOf cd p))) :
    Refuses cd s (accrueInterest p) "market not created" :=
  @Proof.accrueInterest_refuses cd s p no

theorem flashLoan_refuses (token : Address) (assets : U256) (d : CallBytes) (zero : assets.val = 0) :
    Refuses cd s (flashLoan token assets d) "zero assets" :=
  @Proof.flashLoan_refuses cd s token assets d zero

theorem createMarket_refuses :
    let irm := s.slot (hashPair cd p.irm.val 4) % W = 1
    let lltv := s.slot (hashPair cd p.lltv.val 5) % W = 1
    (¬ irm → Refuses cd s (createMarket p) "IRM not enabled") ∧
    (irm → ¬ lltv → Refuses cd s (createMarket p) "LLTV not enabled") ∧
    (irm → lltv → Exists s (marketAt cd (idOf cd p)) → Refuses cd s (createMarket p) "market already created") :=
  @Proof.createMarket_refuses cd s p

end

section
variable (cd : TxCall) (s : Own) (own : Address.ofWord cd.sender = ownerOf s)
include own

theorem owner_refuses :
    (∀ who, who = ownerOf s → Refuses cd s (setOwner who) "already set") ∧
    (∀ who, who = recipientOf s → Refuses cd s (setFeeRecipient who) "already set") ∧
    (∀ irm : Address, s.slot (hashPair cd irm.val 4) % W = 1 → Refuses cd s (enableIrm irm) "already set") ∧
    (∀ lltv : U256, s.slot (hashPair cd lltv.val 5) % W = 1 → Refuses cd s (enableLltv lltv) "already set") ∧
    (∀ lltv : U256, s.slot (hashPair cd lltv.val 5) % W ≠ 1 → WAD.val ≤ lltv.val →
      Refuses cd s (enableLltv lltv) "max LLTV exceeded") :=
  @Proof.owner_refuses cd s own

theorem setFee_refuses (p : MarketParams) (fee : U256) :
    let m := marketAt cd (idOf cd p)
    (¬ Exists s m → Refuses cd s (setFee p fee) "market not created") ∧
    (Exists s m → fee.val = feeOf s m → Refuses cd s (setFee p fee) "already set") ∧
    (Exists s m → fee.val ≠ feeOf s m → MAX_FEE.val < fee.val → Refuses cd s (setFee p fee) "max fee exceeded") :=
  @Proof.setFee_refuses cd s own p fee

end

theorem setAuthorization_refuses (cd : TxCall) (s : Own) (who : Address) (on : Bool)
    (same : on = decide (s.slot (allowedAt cd (Address.ofWord cd.sender).val who.val) % W = 1)) :
    Refuses cd s (setAuthorization who on) "already set" :=
  @Proof.setAuthorization_refuses cd s who on same

theorem setAuthorizationWithSig_refuses (cd : TxCall) (s : Own) (a : Authorization) (g : Signature) :
    let used := s.slot (nonceAt cd a.authorizer.val) % W
    let due := cd.blockCtx.timestamp % W ≤ a.deadline.val
    (¬ due → Refuses cd s (setAuthorizationWithSig a g) "signature expired") ∧
    (due → used + 1 < W → a.nonce.val ≠ used → Refuses cd s (setAuthorizationWithSig a g) "invalid nonce") ∧
    (due → used + 1 < W → a.nonce.val = used → cd.static = false → ∀ signer,
      precompileWord cd.toCall .ecRecover ([signedAs cd
          (separatorOf cd) a,g.v.val,g.r.val,g.s.val].flatMap wordBytes) =
        some signer → signer = 0 ∨ signer ≠ a.authorizer.val →
      Refuses cd s (setAuthorizationWithSig a g) "invalid signature") :=
  @Proof.setAuthorizationWithSig_refuses cd s a g

theorem runtime_kept {w : Watch} (ap : w.Apart) (ok : TxCall → Bool) (clean : ∀ cd, ok cd = true → Clean w cd)
    (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator) (c : Clean w cd) (i : Sound w s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok)) (Leaves (Sound w)) := by
  tx_runtime (kept ap ok clean cd s c i)

theorem runtime_claim {allowed : Allowed} {post : Resolved → Prop} (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator) (h : Run.wp allowed (dispatch cd s) post) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed post := by
  tx_runtime h

theorem runtime_books {w : Site} (ap : SlotsApart w.spans) (ok : TxCall → Bool) (meets : ∀ cd, ok cd = true → w.Meets cd)
    (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator) (c : w.Meets cd) (i : Books w s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok)) (Leaves (Books w)) := by
  tx_runtime (books_kept ap ok meets cd s c i)

theorem runtime_borrowLessThanSupply {w : Site} (ap : SlotsApart w.spans) (ok : TxCall → Bool)
    (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator) (c : w.Meets cd) (i : Covered w s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok))
      (Leaves fun t => (recipientOf t).val ∈ w.accounts ∧ borrowAssets t w.market ≤ supplyAssets t w.market) := by
  tx_runtime (borrowLessThanSupply ap ok meets cd s c i)

theorem runtime_lltvSmallerThanWad {w : Site} (ap : SlotsApart w.spans) (ok : TxCall → Bool)
    (meets : ∀ cd, ok cd = true → w.Meets cd) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator) (c : w.Meets cd) (listed : (recipientOf s).val ∈ w.accounts) {L : Nat}
    (at_ : WAD.val ≤ L → hashPair cd L 5 ∈ w.extra) (i : s.slot (hashPair cd L 5) % W = 1 → L < WAD.val) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp (Reentered (calls ok))
      (Leaves fun t => t.slot (hashPair cd L 5) % W = 1 → L < WAD.val) := by
  tx_runtime (lltvSmallerThanWad ap ok meets cd s c listed at_ i)

theorem runtime_setOwner (allowed : Allowed) (cd : TxCall) (s : Own) (separator : Bytes32)
    (own : Deployed cd separator)
    (h : CallOf cd 0x13af4035 1) (new : cd.toCall 4 < 2^160) (live : cd.static = false)
    (by_ : Address.ofWord cd.sender = ownerOf s) (other : Address.ofWord (cd.toCall 4) ≠ ownerOf s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [separator.val]) r ∧ r.wp allowed fun r =>
      ∃ t, r = .returns [] t ∧ ownerOf t = Address.ofWord (cd.toCall 4) :=
  @Proof.runtime_setOwner allowed cd s separator own h new live by_ other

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
      (Address.ofWord (t.slot q % W)) = p.loanToken :=
  @Proof.runtime_createMarket allowed cd s separator own h named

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
      borrowShares t q = borrowShares s q + owed ∧ supplyAssets t m = supplyAssets s m :=
  @Proof.runtime_borrow cd s separator own h named h1 h2 exact_ price lt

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
      supplyShares t q = supplyShares s q - burned ∧ borrowAssets t m = borrowAssets s m :=
  @Proof.runtime_withdraw cd s separator own h named h1 h2 exact_ o price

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
      ∃ t, r = .returns [] t ∧ collateral t q = 0 :=
  @Proof.runtime_canWithdrawCollateralAll cd s separator own h named h1 h2 o price

section
variable (cd : TxCall) (s : Own) (separator : Bytes32) (own : Deployed cd separator)
include own

theorem runtime_withdraw_refuses (h : CallOf cd 0x5c2bea49 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
    (h2 : cd.toCall 260 < 2^160) :
    let made := Exists s (marketAt cd (idOf cd (paramsOf cd)))
    let one := OneOf (Word256.read cd.toCall 164) (Word256.read cd.toCall 196)
    let to := (Address.ofWord (cd.toCall 260)).val
    let refuses := CodeRefuses cd s separator
    (¬ made → refuses "market not created") ∧ (made → ¬ one → refuses "inconsistent input") ∧
    (made → one → to = 0 → refuses "zero address") ∧
    (made → one → to ≠ 0 → ¬ Trusted cd s (Address.ofWord (cd.toCall 228)) → refuses "unauthorized") :=
  @Proof.runtime_withdraw_refuses cd s separator own h named h1 h2

theorem runtime_borrow_refuses (h : CallOf cd 0x50d8cd4b 9) (named : Named cd) (h1 : cd.toCall 228 < 2^160)
    (h2 : cd.toCall 260 < 2^160) :
    let made := Exists s (marketAt cd (idOf cd (paramsOf cd)))
    let one := OneOf (Word256.read cd.toCall 164) (Word256.read cd.toCall 196)
    let to := (Address.ofWord (cd.toCall 260)).val
    let refuses := CodeRefuses cd s separator
    (¬ made → refuses "market not created") ∧ (made → ¬ one → refuses "inconsistent input") ∧
    (made → one → to = 0 → refuses "zero address") ∧
    (made → one → to ≠ 0 → ¬ Trusted cd s (Address.ofWord (cd.toCall 228)) → refuses "unauthorized") :=
  @Proof.runtime_borrow_refuses cd s separator own h named h1 h2

theorem runtime_withdrawCollateral_refuses (h : CallOf cd 0x8720316d 8) (named : Named cd)
    (h1 : cd.toCall 196 < 2^160) (h2 : cd.toCall 228 < 2^160) :
    let made := Exists s (marketAt cd (idOf cd (paramsOf cd)))
    let assets := (Word256.read cd.toCall 164 : U256).val
    let to := (Address.ofWord (cd.toCall 228)).val
    let refuses := CodeRefuses cd s separator
    (¬ made → refuses "market not created") ∧ (made → assets = 0 → refuses "zero assets") ∧
    (made → assets ≠ 0 → to = 0 → refuses "zero address") ∧
    (made → assets ≠ 0 → to ≠ 0 → ¬ Trusted cd s (Address.ofWord (cd.toCall 196)) → refuses "unauthorized") :=
  @Proof.runtime_withdrawCollateral_refuses cd s separator own h named h1 h2

theorem runtime_createMarket_refuses (h : CallOf cd 0x8c1358a2 5) (named : Named cd) :
    let p := paramsOf cd
    let irm := s.slot (hashPair cd p.irm.val 4) % W = 1
    let lltv := s.slot (hashPair cd p.lltv.val 5) % W = 1
    let refuses := CodeRefuses cd s separator
    (¬ irm → refuses "IRM not enabled") ∧ (irm → ¬ lltv → refuses "LLTV not enabled") ∧
    (irm → lltv → Exists s (marketAt cd (idOf cd p)) → refuses "market already created") :=
  @Proof.runtime_createMarket_refuses cd s separator own h named

theorem runtime_setFee_refuses (h : CallOf cd 0x2b4f013c 6) (named : Named cd) :
    let m := marketAt cd (idOf cd (paramsOf cd))
    let owner := Address.ofWord cd.sender = ownerOf s
    let fee := (Word256.read cd.toCall 164 : U256).val
    let refuses := CodeRefuses cd s separator
    (¬ owner → refuses "not owner") ∧ (owner → ¬ Exists s m → refuses "market not created") ∧
    (owner → Exists s m → fee = feeOf s m → refuses "already set") ∧
    (owner → Exists s m → fee ≠ feeOf s m → MAX_FEE.val < fee → refuses "max fee exceeded") :=
  @Proof.runtime_setFee_refuses cd s separator own h named

theorem runtime_enableLltv_refuses (h : CallOf cd 0x4d98a93b 1) :
    let L := (Word256.read cd.toCall 4 : U256).val
    let owner := Address.ofWord cd.sender = ownerOf s
    let on := s.slot (hashPair cd L 5) % W = 1
    let refuses := CodeRefuses cd s separator
    (¬ owner → refuses "not owner") ∧ (owner → on → refuses "already set") ∧
    (owner → ¬ on → WAD.val ≤ L → refuses "max LLTV exceeded") :=
  @Proof.runtime_enableLltv_refuses cd s separator own h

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
      refuses "invalid signature") :=
  @Proof.runtime_setAuthorizationWithSig_refuses cd s separator own h h1 h2 h3 h4

end

theorem premises_hold : ∃ w : Watch, w.Apart ∧ ∀ cd : TxCall, cd.chain.hash = toy →
    Clean w cd ∧ ∀ id who, w.market = marketAt cd id ∧ Apart (marketAt cd id) (positionAt cd id who) :=
  @Proof.premises_hold

theorem sites_hold : ∃ w : Site, SlotsApart w.spans ∧ w.accounts = [0,1] ∧ ∀ cd : TxCall, cd.chain.hash = parity →
    (Address.ofWord cd.sender).val % 2 = 0 → (Address.ofWord (cd.toCall 4)).val = 0 →
    (∀ who, accountOf cd = some who → who.val ∈ [0,1]) →
    w.Meets cd ∧ Stranger w ⟨1,by decide⟩ cd ∧ (∀ id a, w.market = marketAt cd id ∧ w.seat a = positionAt cd id a) ∧
      ∀ L, WAD.val ≤ L → L < W → hashPair cd L 5 ∈ w.extra :=
  @Proof.sites_hold

theorem borrow_premises : Run.wp (Pays ⟨18,by decide⟩ (E18 * E18))
    (borrow pair ⟨E18,by decide⟩ 0 ⟨1,by decide⟩ ⟨1,by decide⟩ borrower lent) fun r => ∃ t,
      r = .returns [E18,E18 * 1000000] t ∧ borrowAssets t 130 = 51 * E18 ∧
      borrowShares t 1300 = 2 * E18 * 1000000 :=
  @Proof.borrow_premises

theorem lltv_premises (L : Nat) (big : WAD.val ≤ L) (lt : L < W) : ∃ (w : Site) (cd : TxCall) (s : Own),
    SlotsApart w.spans ∧ w.Meets cd ∧ (recipientOf s).val ∈ w.accounts ∧ hashPair cd L 5 ∈ w.extra ∧
      s.slot (hashPair cd L 5) % W ≠ 1 :=
  @Proof.lltv_premises L big lt

axioms_within [propext, Quot.sound] for
  kept solvent owner_only strangers borrow_healthy
  withdrawCollateral_healthy healthy_stays pays_answers supply_goes withdraw_goes
  repay_goes setOwner_returns setOwner_goes createMarket_goes borrow_goes
  withdrawCollateral_goes canWithdrawCollateralAll signature_result fresh created
  nonce_rises owner_stays books_kept sumSupplySharesCorrect sumBorrowSharesCorrect
  borrowLessThanSupply feeInRange lltvSmallerThanWad authorizationStays userCannotLoseSupplyShares
  userCannotGainBorrowShares userCannotLoseCollateral userWithoutBorrowCannotLoseCollateral books_fresh books_created
  lltv_created solid_upheld solid_fresh supply_refuses repay_refuses
  withdraw_refuses borrow_refuses supplyCollateral_refuses withdrawCollateral_refuses liquidate_refuses
  accrueInterest_refuses flashLoan_refuses createMarket_refuses owner_refuses setFee_refuses
  setAuthorization_refuses setAuthorizationWithSig_refuses runtime_kept runtime_claim runtime_books
  runtime_borrowLessThanSupply runtime_lltvSmallerThanWad runtime_setOwner runtime_createMarket runtime_borrow
  runtime_withdraw runtime_canWithdrawCollateralAll runtime_withdraw_refuses runtime_borrow_refuses runtime_withdrawCollateral_refuses
  runtime_createMarket_refuses runtime_setFee_refuses runtime_enableLltv_refuses runtime_setAuthorizationWithSig_refuses premises_hold
  sites_hold borrow_premises lltv_premises

end MorphoSpec
