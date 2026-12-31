-- SPDX-License-Identifier: MIT
/- What holds of every call of WETH, and what its deployed code does. Above all
   it is solvent: the ether that it has is at least the supply, whoever a
   withdrawal pays and however often that one calls back. TokenSpec.lean has
   what each method of the token does, and Statements.lean carries it to the
   bytecode: both speak of the same `dispatch`. -/
import Spec.Proofs

namespace WETHSpec
open Tarn hiding dispatch
open Tarn.Tx Token TokenSpec

theorem deposit_result (allowed : Allowed) (cd : TxCall) (s : Own) (low : held cd cd.sender ≠ SUPPLY) :
    Run.wp allowed (External.quiet deposit cd s) fun
      | .returns out t => out = [] ∧ Minted cd s cd.sender (callValue cd.toCall) t
      | .reverts e => W ≤ supply s + callValue cd.toCall ∧ e = TotalSupplyOverflow
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False :=
  @Proof.deposit_result allowed cd s low

theorem receive_deposits (cd : TxCall) (s : Own) (empty : dataSize cd.toCall = 0) :
    dispatch cd s = External.quiet deposit cd s :=
  @Proof.receive_deposits cd s empty

theorem withdraw_result (cd : TxCall) (s : Own) (amount : U256) (low : held cd cd.sender ≠ SUPPLY)
    (live : cd.static = false) :
    External.quiet (withdraw amount) cd s = .reverts InsufficientBalance ∧ balance cd s cd.sender < amount.val ∨
    ∃ m, Burned cd s cd.sender amount.val m ∧
      External.quiet (withdraw amount) cd s = payout cd amount.val m :=
  @Proof.withdraw_result cd s amount low live

theorem call_keeps (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (h : Entered cd hs s) :
    Run.wp (Keeping cd hs) (dispatch cd s) (Leaves (Solvent cd hs)) :=
  @Proof.call_keeps cd hs s apart named h

theorem touches_keeps {cd : TxCall} {hs : List Nat} (apart : Apart cd hs) {s t : Own}
    (h : Touches (Among cd hs) s t) : Solvent cd hs s → Solvent cd hs t :=
  @Proof.touches_keeps cd hs apart s t h

theorem always_solvent (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (h : Entered cd hs s) :
    Run.wp (Touched (Among cd hs)) (dispatch cd s) (Leaves (Solvent cd hs)) :=
  @Proof.always_solvent cd hs s apart named h

theorem redeemable {cd : TxCall} {hs : List Nat} {s : Own} (h : Solvent cd hs s) {who : Nat} (mem : who ∈ hs) :
    balance cd s who ≤ s.store.balance :=
  @Proof.redeemable cd hs s h who mem

theorem fresh_solvent (cd : TxCall) (hs : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Solvent cd hs s :=
  @Proof.fresh_solvent cd hs s empty

theorem runtime_solvent (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (h : Entered cd hs s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (Touched (Among cd hs)) (Leaves (Solvent cd hs)) :=
  @Proof.runtime_solvent cd hs s apart named h

theorem runtime_receive (cd : TxCall) (s : Own) (empty : dataSize cd.toCall = 0) (low : held cd cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [] ∧ Minted cd s cd.sender (callValue cd.toCall) t
      | .reverts e => W ≤ supply s + callValue cd.toCall ∧ e = TotalSupplyOverflow
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False :=
  @Proof.runtime_receive cd s empty low

theorem runtime_withdraw (cd : TxCall) (s : Own) (selected : wshr 224 (cd.toCall 0) = 0x2e1a7d4d)
    (free : callValue cd.toCall = 0) (size : 36 ≤ dataSize cd.toCall) (live : cd.static = false)
    (low : held cd cd.sender ≠ SUPPLY) :
    ∃ r, Runs cd s Verified.code r ∧ (r = .reverts InsufficientBalance ∧ balance cd s cd.sender < cd.toCall 4 ∨
      ∃ m, Burned cd s cd.sender (cd.toCall 4) m ∧
        r = payout cd (cd.toCall 4) m) :=
  @Proof.runtime_withdraw cd s selected free size live low

end WETHSpec

axioms_within [propext, Quot.sound] for
  WETHSpec.deposit_result WETHSpec.receive_deposits WETHSpec.withdraw_result
  WETHSpec.call_keeps WETHSpec.touches_keeps WETHSpec.always_solvent
  WETHSpec.redeemable WETHSpec.fresh_solvent WETHSpec.runtime_solvent
  WETHSpec.runtime_receive WETHSpec.runtime_withdraw
