-- SPDX-License-Identifier: MIT
/- What holds of every call of the vault, and what its deployed code does.
   VaultSpec.lean has what each part of a method does, and Statements.lean
   carries it to the bytecode: both speak of the same `dispatch`. The asset may
   answer what it likes and call the vault back as often and as deep as it
   likes, except where a theorem says `Quiet`. -/
import Spec.Proofs

namespace VaultSpec
open Tarn hiding dispatch
open Tarn.Surface Tarn.Tx Token TokenSpec Vault4626 Nested

theorem one_call {cd : TxCall} {hs : List Nat} {s : Own} {I : Own → Prop} (apart : Apart cd hs) (named : ∀ a ∈ accounts cd, a ∈ hs) (books : ∀ s, I s → Books cd hs s)
    (quiet : ∀ s l, I s → I (s.emit l)) (step : ∀ s t, I s → Step cd hs s t → I t) (start : I s) :
    Run.wp (Preserves I) (dispatch cd s) (Leaves I) :=
  @Proof.one_call cd hs s I apart named books quiet step start

theorem every_call (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs) (fine : Among cd hs cd)
    (b : Books cd hs s) : Run.wp (Touched dispatch (Among cd hs)) (dispatch cd s) (Leaves (Books cd hs)) :=
  @Proof.every_call cd hs s apart fine b

theorem stranger (cd : TxCall) (hs trusted : List Nat) (owner least : Nat) (s : Own) (apart : Apart cd hs)
    (lone : Lone cd hs) (fine : Among cd hs cd) (other : cd.sender ∉ trusted) (unsigned : ¬ Permits cd owner)
    (has : owner ∈ hs) (self : owner ∈ trusted) (permit2 : PERMIT2 ∈ trusted) (b : Books cd hs s)
    (g : Guarded cd hs trusted owner least s) :
    Run.wp (Touched dispatch fun c => Among cd hs c ∧ c.sender ∉ trusted ∧ ¬ Permits c owner) (dispatch cd s)
      (Leaves fun t => Books cd hs t ∧ Guarded cd hs trusted owner least t) :=
  @Proof.stranger cd hs trusted owner least s apart lone fine other unsigned has self permit2 b g

theorem fresh_books (cd : TxCall) (hs : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Books cd hs s :=
  @Proof.fresh_books cd hs s empty

theorem runtime_every_call (cd : TxCall) (hs : List Nat) (s : Own) (asset : Address) (own : Deployed Verified.code cd asset)
    (apart : Apart cd hs) (fine : Among cd hs cd) (b : Books cd hs s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧
      r.wp (Touched dispatch (Among cd hs)) (Leaves (Books cd hs)) :=
  @Proof.runtime_every_call cd hs s asset own apart fine b

theorem runtime_stranger (cd : TxCall) (hs trusted : List Nat) (owner least : Nat) (s : Own) (asset : Address)
    (own : Deployed Verified.code cd asset) (apart : Apart cd hs) (lone : Lone cd hs) (fine : Among cd hs cd)
    (other : cd.sender ∉ trusted) (unsigned : ¬ Permits cd owner) (has : owner ∈ hs) (self : owner ∈ trusted)
    (permit2 : PERMIT2 ∈ trusted) (b : Books cd hs s) (g : Guarded cd hs trusted owner least s) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧
      r.wp (Touched dispatch fun c => Among cd hs c ∧ c.sender ∉ trusted ∧ ¬ Permits c owner)
        (Leaves fun t => Books cd hs t ∧ Guarded cd hs trusted owner least t) :=
  @Proof.runtime_stranger cd hs trusted owner least s asset own apart lone fine other unsigned has self permit2 b g

theorem runtime_deposit (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a) (own : Deployed Verified.code cd asset)
    (c : CallOf cd 0x6e553f65 2) (to : cd.toCall 36 < 2^160) (apart : held cd (cd.toCall 36) ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ shares, out = [shares] ∧ shares = toShares (supply s) h (cd.toCall 4) ∧
          Deposited allowed cd s asset h (cd.toCall 36) (cd.toCall 4) shares t ∧
          NoLess (supply s) h (supply t) (h + cd.toCall 4)
      | x => Undone x :=
  @Proof.runtime_deposit allowed cd s asset h quiet own c to apart

theorem runtime_mint (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a) (own : Deployed Verified.code cd asset)
    (c : CallOf cd 0x94bf804d 2) (to : cd.toCall 36 < 2^160) (apart : held cd (cd.toCall 36) ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ assets, out = [assets] ∧ assets = toAssetsUp (supply s) h (cd.toCall 4) ∧
          Deposited allowed cd s asset h (cd.toCall 36) assets (cd.toCall 4) t ∧ NoLess (supply s) h (supply t) (h + assets)
      | x => Undone x :=
  @Proof.runtime_mint allowed cd s asset h quiet own c to apart

theorem runtime_withdraw (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a) (own : Deployed Verified.code cd asset)
    (c : CallOf cd 0xb460af94 3) (to : cd.toCall 36 < 2^160) (o : cd.toCall 68 < 2^160)
    (apart : held cd (cd.toCall 68) ≠ SUPPLY) (a : limitKey cd (cd.toCall 68) cd.sender ≠ held cd (cd.toCall 68))
    (b : limitKey cd (cd.toCall 68) cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ shares, out = [shares] ∧ shares = toSharesUp (supply s) h (cd.toCall 4) ∧
          Withdrawn allowed cd s asset h (cd.toCall 36) (cd.toCall 68) (cd.toCall 4) shares t ∧
          (balance cd s (cd.toCall 68) ≤ supply s →
            cd.toCall 4 ≤ h ∧ NoLess (supply s) h (supply t) (h - cd.toCall 4))
      | x => Undone x :=
  @Proof.runtime_withdraw allowed cd s asset h quiet own c to o apart a b

theorem runtime_redeem (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a) (own : Deployed Verified.code cd asset)
    (c : CallOf cd 0xba087652 3) (to : cd.toCall 36 < 2^160) (o : cd.toCall 68 < 2^160)
    (apart : held cd (cd.toCall 68) ≠ SUPPLY) (a : limitKey cd (cd.toCall 68) cd.sender ≠ held cd (cd.toCall 68))
    (b : limitKey cd (cd.toCall 68) cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => ∃ assets, out = [assets] ∧ assets = toAssets (supply s) h (cd.toCall 4) ∧
          Withdrawn allowed cd s asset h (cd.toCall 36) (cd.toCall 68) assets (cd.toCall 4) t ∧
          (balance cd s (cd.toCall 68) ≤ supply s → assets ≤ h ∧ NoLess (supply s) h (supply t) (h - assets))
      | x => Undone x :=
  @Proof.runtime_redeem allowed cd s asset h quiet own c to o apart a b

theorem runtime_worth (allowed : Allowed) (cd : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a) (own : Deployed Verified.code cd asset)
    (selector : Nat)
    (one : selector ∈ [0xc6e6f592, 0xef8b30f7, 0x07a2d13a, 0x4cdad506, 0xb3d7f6b9, 0x0a28a477]) (c : CallOf cd selector 1) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => out = [worth selector (supply s) h (cd.toCall 4)] ∧ t = s
      | x => Undone x :=
  @Proof.runtime_worth allowed cd s asset h quiet own selector one c

theorem runtime_round_trip (allowed later : Allowed) (cd next : TxCall) (s : Own) (asset : Address) (h : Nat)
    (quiet : ∀ q s a, allowed q s a → Quiet cd asset h q s a)
    (quiet' : ∀ q s a, later q s a → Quiet next asset (h + cd.toCall 4) q s a)
    (own : Deployed Verified.code cd asset) (own' : Deployed Verified.code next asset)
    (c : CallOf cd 0x6e553f65 2) (to : cd.toCall 36 < 2^160) (apart : held cd (cd.toCall 36) ≠ SUPPLY)
    (c' : CallOf next 0xba087652 3) (to' : next.toCall 36 < 2^160) (o : next.toCall 68 < 2^160)
    (apart' : held next (next.toCall 68) ≠ SUPPLY)
    (a : limitKey next (next.toCall 68) next.sender ≠ held next (next.toCall 68))
    (b : limitKey next (next.toCall 68) next.sender ≠ SUPPLY) :
    ∃ r, Runs cd s (Verified.code ++ wordsBytes [asset.val]) r ∧ r.wp allowed fun
      | .returns out t => out = [next.toCall 4] →
          ∃ r', Runs next t (Verified.code ++ wordsBytes [asset.val]) r' ∧ r'.wp later fun
            | .returns back _ => ∃ assets, back = [assets] ∧ assets ≤ cd.toCall 4
            | x => Undone x
      | x => Undone x :=
  @Proof.runtime_round_trip allowed later cd next s asset h quiet quiet' own own' c to apart c' to' o apart' a b

theorem runtime_create (cd : TxCall) (s : Own) (asset : Address) (rest : List Nat) (free : callValue cd.toCall = 0) :
    let args := wordsBytes [asset.val] ++ rest
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
      returnedBytes out = some (Verified.code ++ wordsBytes [asset.val],s) :=
  @Proof.runtime_create cd s asset rest free

end VaultSpec

axioms_within [propext, Quot.sound] for
  VaultSpec.one_call VaultSpec.every_call VaultSpec.stranger
  VaultSpec.fresh_books VaultSpec.runtime_every_call VaultSpec.runtime_stranger
  VaultSpec.runtime_deposit VaultSpec.runtime_mint VaultSpec.runtime_withdraw
  VaultSpec.runtime_redeem VaultSpec.runtime_worth VaultSpec.runtime_round_trip
  VaultSpec.runtime_create
