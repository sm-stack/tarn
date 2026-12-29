-- SPDX-License-Identifier: MIT
/- What holds of every call of the token, and what its deployed code does.
   TokenSpec.lean has what each method does, and Statements.lean carries it to
   the bytecode: both speak of the same `dispatch`. The token calls nobody but
   ecrecover, so nothing is assumed of other contracts. -/
import Statements
import TokenSpec
import Tarn.Tx.Spec.Methods

namespace ERC20Spec
open Tarn hiding dispatch
open Tarn.Tx Token TokenSpec

/-! ### Every call -/

/-- What a call of any kind leaves: books that balance, and nobody but the
    sender has lost more than they allowed. Only `mint` and `burn` change the
    supply, and no ether moves out. -/
theorem every_call (allowed : Allowed) (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (b : Books cd hs s) :
    Run.wp allowed (dispatch cd s) (Leaves fun t => Books cd hs t ∧ Safe cd hs s t ∧
      (Prelude.selector cd.toCall ∉ [0x40c10f19, 0x42966c68] → supply t = supply s) ∧
      t.store.balance = s.store.balance) := by
  have calm {r : Run} (h : r.wp allowed (Leaves (Calm cd hs s))) : r.wp allowed (Leaves fun t =>
      Books cd hs t ∧ Safe cd hs s t ∧ (Prelude.selector cd.toCall ∉ [0x40c10f19, 0x42966c68] → supply t = supply s) ∧
      t.store.balance = s.store.balance) :=
    h.imp fun r h => by cases r <;> first | trivial | exact ⟨h.books,h.safe,fun _ => h.supply,h.ether⟩
  have sender : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  have me := names_sender named
  have one := names_one named
  have two := names_two named
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro sel xs dec
  · exact calm (view_calm (x := name) (f := id) b)
  · exact calm (view_calm (x := symbol) (f := id) b)
  · exact calm (view_calm (x := decimals) (f := id) b)
  · exact calm (view_calm (x := totalSupply) (f := fun a => [a.val]) b)
  · exact calm (read_calm balanceOf_result b)
  · exact calm (read_calm allowance_result b)
  · obtain ⟨e,_⟩ := dec.address_eq
    refine calm (approve_calm apart me (e ▸ one (by rw [sel]; decide)) b)
  · obtain ⟨e,_⟩ := dec.address_eq
    refine calm (transfer_calm apart me (e ▸ one (by rw [sel]; decide)) b)
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    refine calm (transferFrom_calm apart me (e ▸ (two (by rw [sel]; decide)).1) (f ▸ (two (by rw [sel]; decide)).2) b)
  · exact calm (read_calm nonces_result b)
  · obtain ⟨e,dec⟩ := dec.address_eq
    obtain ⟨f,_⟩ := dec.address_eq
    refine calm (permit_calm apart (e ▸ (two (by rw [sel]; decide)).1) (f ▸ (two (by rw [sel]; decide)).2) b)
  · refine calm ?_
    change Run.wp _ ((separator.toTx) cd s) _
    simp only [separator, Query.bind_eq, Query.pure_eq, domain_wp, tx_wp]
    exact Calm.same b
  · obtain ⟨e,_⟩ := dec.address_eq
    have to : xs.1.val ∈ hs := e ▸ one (by rw [sel]; decide)
    refine mint_wp allowed cd s xs.1 xs.2.1 (apart.supply _ to) (fun _ => trivial) (fun _ => trivial) fun _ t h => ?_
    obtain ⟨x,_,z⟩ := mint_keeps h apart to b
    exact ⟨x,z,fun no => absurd (by rw [sel]; decide) no,h.ether⟩
  · refine Run.wp_bind.mpr ?_
    change Run.wp _ ((burnFrom (Address.ofWord cd.sender) xs.1 >>= fun _ => pure []) cd s) _
    refine burn_wp allowed cd s _ _ (sender.symm ▸ apart.supply _ me) (fun _ => trivial) (fun _ => trivial) fun _ t h => ?_
    rw [sender] at h
    obtain ⟨x,_,z⟩ := burn_keeps h apart me b
    exact ⟨x,fun who mem ne => .inr (z who mem ne ▸ Nat.le_add_right ..),fun no => absurd (by rw [sel]; decide) no,
      h.ether⟩

/-- A new token has no storage, and its books balance. -/
theorem fresh_books (cd : TxCall) (hs : List Nat) (s : Own) (empty : ∀ k, s.slot k % W = 0) : Books cd hs s :=
  BackedOn.empty (empty _) fun _ _ => empty _

/-- `mint` ends in one of these ways and no other. -/
theorem mint_result (allowed : Allowed) (cd : TxCall) (s : Own) (dst : Address) (amount : U256)
    (low : held cd dst.val ≠ SUPPLY) :
    Run.wp allowed (External.quiet (mint dst amount) cd s) fun
      | .returns out t => out = [] ∧ Minted cd s dst.val amount.val t
      | .reverts e => W ≤ supply s + amount.val ∧ e = TotalSupplyOverflow
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False :=
  mint_wp allowed cd s dst amount low (fun h => ⟨h,rfl⟩) id fun _ _ h => ⟨rfl,h⟩

/-- `burn` ends in one of these ways and no other. -/
theorem burn_result (allowed : Allowed) (cd : TxCall) (s : Own) (amount : U256) (low : held cd cd.sender ≠ SUPPLY) :
    Run.wp allowed (External.quiet (burn amount) cd s) fun
      | .returns out t => out = [] ∧ Burned cd s cd.sender amount.val t
      | .reverts e => balance cd s cd.sender < amount.val ∧ e = InsufficientBalance
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have sender : (Address.ofWord cd.sender).val = cd.sender := address_val (sender_lt cd)
  refine Run.wp_bind.mpr ?_
  change Run.wp _ ((burnFrom (Address.ofWord cd.sender) amount >>= fun _ => pure []) cd s) _
  exact burn_wp allowed cd s _ _ (sender.symm ▸ low) (fun h => ⟨sender ▸ h,rfl⟩) id fun _ _ h => ⟨rfl,sender ▸ h⟩

/-! ### Of the deployed code -/

/-- Whatever anyone sends to the runtime. -/
theorem runtime_every_call (cd : TxCall) (hs : List Nat) (s : Own) (apart : Apart cd hs)
    (named : ∀ a ∈ names cd, a ∈ hs) (b : Books cd hs s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) (Leaves fun t => Books cd hs t ∧ Safe cd hs s t ∧
      (Prelude.selector cd.toCall ∉ [0x40c10f19, 0x42966c68] → supply t = supply s) ∧
      t.store.balance = s.store.balance) :=
  ⟨_,Verified.bytecode cd s,every_call _ cd hs s apart named b⟩

/-- A call of a method: its selector, no ether and at least the words of its
    arguments. Bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector words : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  free : callValue cd.toCall = 0
  size : 4 + 32 * words ≤ dataSize cd.toCall

/-- The runtime called with `transfer(address,uint256)`. -/
theorem runtime_transfer (cd : TxCall) (s : Own) (h : CallOf cd 0xa9059cbb 2) (to : cd.toCall 4 < 2^160)
    (apart : cd.sender ≠ cd.toCall 4 → held cd cd.sender ≠ held cd (cd.toCall 4)) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [1] ∧ Moved cd s cd.sender (cd.toCall 4) (cd.toCall 36) [] t
      | .reverts e => balance cd s cd.sender < cd.toCall 36 ∧ e = InsufficientBalance
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have val := address_val to
  refine ⟨_,Verified.bytecode cd s,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[7]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := transfer (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36)) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  have := transfer_result (fun _ _ _ => True) cd s (Address.ofWord (cd.toCall 4)) (Word256.read cd.toCall 36)
    (by rwa [val])
  rwa [val] at this

set_option maxRecDepth 2000 in
/-- The runtime called with `transferFrom(address,address,uint256)`. -/
theorem runtime_transferFrom (cd : TxCall) (s : Own) (h : CallOf cd 0x23b872dd 3) (from_ : cd.toCall 4 < 2^160)
    (to : cd.toCall 36 < 2^160) (apart : cd.toCall 4 ≠ cd.toCall 36 → held cd (cd.toCall 4) ≠ held cd (cd.toCall 36))
    (a : limitKey cd (cd.toCall 4) cd.sender ≠ held cd (cd.toCall 4))
    (b : limitKey cd (cd.toCall 4) cd.sender ≠ held cd (cd.toCall 36)) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [1] ∧ Spent cd s (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) t
      | .reverts e =>
          (¬ Unlimited cd s (cd.toCall 4) ∧ limit cd s (cd.toCall 4) cd.sender < cd.toCall 68 ∧
            e = InsufficientAllowance) ∨ (balance cd s (cd.toCall 4) < cd.toCall 68 ∧ e = InsufficientBalance)
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  have x := address_val from_
  have y := address_val to
  refine ⟨_,Verified.bytecode cd s,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[8]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := transferFrom (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36)) (Word256.read cd.toCall 68)) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address from_]
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address to]
      rfl)]
  have := transferFrom_result (fun _ _ _ => True) cd s (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36))
    (Word256.read cd.toCall 68) (by rwa [x, y]) (by rwa [x]) (by rwa [x, y])
  rwa [x, y] at this

set_option maxRecDepth 2000 in
/-- The runtime called with `permit(address,address,uint256,uint256,uint8,bytes32,bytes32)`:
    `permit_result` with the words of the calldata. A `v` of 256 or more is
    refused before the method runs, as by Solidity's decoder. -/
theorem runtime_permit (cd : TxCall) (s : Own) (h : CallOf cd 0xd505accf 7) (owner : cd.toCall 4 < 2^160)
    (spender : cd.toCall 36 < 2^160) (small : cd.toCall 132 < 256)
    (apart : counter cd (cd.toCall 4) ≠ limitKey cd (cd.toCall 4) (cd.toCall 36)) :
    let signer := signerOf cd s NAME_HASH (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100) (cd.toCall 132)
      (cd.toCall 164) (cd.toCall 196)
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [] ∧ cd.blockCtx.timestamp % W ≤ cd.toCall 100 ∧ signer = some (cd.toCall 4) ∧
          cd.toCall 4 ≠ 0 ∧ (cd.toCall 36 = PERMIT2 → cd.toCall 68 = W - 1) ∧
          nonce cd t (cd.toCall 4) = (nonce cd s (cd.toCall 4) + 1) % W ∧
          Approved cd s (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) [counter cd (cd.toCall 4)] t
      | .reverts e =>
          (cd.toCall 36 = PERMIT2 ∧ cd.toCall 68 ≠ W - 1 ∧ e = Permit2AllowanceIsFixedAtInfinity) ∨
          (cd.toCall 100 < cd.blockCtx.timestamp % W ∧ e = PermitExpired) ∨
          ((signer ≠ some (cd.toCall 4) ∨ cd.toCall 4 = 0) ∧ e = InvalidPermit) ∨ (signer = none ∧ e = [])
      | .halts => cd.static = true
      | .raw .. | .destroys .. => False := by
  intro signer
  have x := address_val owner
  have y := address_val spender
  have z : (External.small (Fp.ofWord (cd.toCall 132))).val = cd.toCall 132 := Nat.mod_eq_of_lt small
  refine ⟨_,Verified.bytecode cd s,?_⟩
  rw [show dispatch cd s = _ from External.dispatch_hit (m := dispatch.methods[10]) dispatch.distinct
    (List.getElem_mem _) h.selected (.inr h.free) h.size
    (f := External.quiet (permit (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36))
      (Word256.read cd.toCall 68) (Word256.read cd.toCall 100) (External.small (Fp.ofWord (cd.toCall 132)))
      (Word256.read cd.toCall 164) (Word256.read cd.toCall 196))) (by
      change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
      rw [External.checked_address owner]
      change (Prelude.checkedAddress (cd.toCall 36)).bind _ = _
      rw [External.checked_address spender]
      change (Prelude.checkedWord (cd.toCall 132) 256).bind _ = _
      rw [show Prelude.checkedWord (cd.toCall 132) 256 = .ok (cd.toCall 132) by
        simp [Prelude.checkedWord, wlt, small]]
      rfl)]
  have zero : Address.ofWord (cd.toCall 4) = 0 ↔ cd.toCall 4 = 0 :=
    ⟨fun e => x.symm.trans (congrArg (·.val) e),fun e => by rw [e]; rfl⟩
  have most : Word256.read cd.toCall 68 = INFINITE ↔ cd.toCall 68 = W - 1 :=
    ⟨congrArg Word256.val,fun e => (Word256.mk.injEq (domain := .uint) (cd.toCall 68) _ (W - 1) _).mpr e⟩
  have := permit_result (fun _ _ _ => True) cd s NAME_HASH (Address.ofWord (cd.toCall 4)) (Address.ofWord (cd.toCall 36))
    (Word256.read cd.toCall 68) (Word256.read cd.toCall 100) (External.small (Fp.ofWord (cd.toCall 132)))
    (Word256.read cd.toCall 164) (Word256.read cd.toCall 196) (by rwa [x, y])
  rw [x, y, z] at this
  refine (this.returns fun _ => []).imp fun r h => ?_
  cases r with
  | returns out t => obtain ⟨_,rfl,a,b,c,d,e⟩ := h; exact ⟨rfl,a,b,fun n => c (zero.mpr n),fun p => most.mp (d p),e⟩
  | reverts e =>
    rcases h with ⟨p,n,q⟩ | late | ⟨n,q⟩ | none_
    · exact .inl ⟨p,fun m => n (most.mpr m),q⟩
    · exact .inr (.inl late)
    · exact .inr (.inr (.inl ⟨n.imp id zero.mp,q⟩))
    · exact .inr (.inr (.inr none_))
  | _ => exact h

/-! ### That the hypotheses can hold

A hash that keeps small accounts and the seeds apart, three accounts and a
state in which all that `every_call` asks holds at once. Account 3 spends 5 of
the 40 that account 1 allows it, for account 2. -/

namespace Toy

/-- 20 bytes of an account, 12 of a seed and for an allowance 20 of a spender. -/
private def hash (bytes : List Nat) : Nat :=
  2^200 + beNat (bytes.take 20) 0 + 1024 * beNat (bytes.drop 32) 0 + 2^20 * beNat ((bytes.drop 20).take 12) 0

/-- The words of `transferFrom(1,2,5)`. -/
private def cd : TxCall where
  data i := if i < 4 then [0x23, 0xb8, 0x72, 0xdd].getD i 0 else if i = 35 then 1 else if i = 67 then 2
    else if i = 99 then 5 else 0
  size := 100
  value := 0
  chain := {hash}
  caller := 3
  static := false
  self := 9
  blockCtx := ⟨0,0,0,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,0⟩

private def accounts : List Nat := [1,2,3]

/-- The supply is 60: 10, 20 and 30. -/
private def state : Own where
  store := {
    slot := fun k => if k = SUPPLY then 60 else if k = held cd 1 then 10 else if k = held cd 2 then 20
      else if k = held cd 3 then 30 else if k = limitKey cd 1 3 then 40 else 0
    temp := fun _ => 0
    balance := 0 }
  logs := []

/-- What `every_call` asks, all at once. -/
example : Apart cd accounts ∧ (∀ a ∈ names cd, a ∈ accounts) ∧ Books cd accounts state :=
  ⟨⟨by decide +kernel,by decide +kernel,by unfold Clear; decide +kernel,by unfold Clear; decide +kernel,
    by decide +kernel⟩,by decide +kernel,by unfold Books; decide +kernel⟩

/-- And the call returns, so the conclusion is of a transfer that happens. -/
example : (match dispatch cd state with
    | .pure out t => out == [1] && balance cd t 1 == 5 && balance cd t 2 == 25 && balance cd t 3 == 30 &&
        limit cd t 1 3 == 35 && supply t == 60
    | _ => false) = true := by decide +kernel

end Toy

#guard hashed "Token" = NAME_HASH

/-! No other axiom in any of it. -/

/-- info: 'ERC20Spec.every_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.every_call

/-- info: 'ERC20Spec.fresh_books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.fresh_books

/-- info: 'ERC20Spec.mint_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.mint_result

/-- info: 'ERC20Spec.burn_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.burn_result

/-- info: 'ERC20Spec.runtime_every_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.runtime_every_call

/-- info: 'ERC20Spec.runtime_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.runtime_transfer

/-- info: 'ERC20Spec.runtime_transferFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.runtime_transferFrom

/-- info: 'ERC20Spec.runtime_permit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ERC20Spec.runtime_permit

end ERC20Spec
