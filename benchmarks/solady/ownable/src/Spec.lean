-- SPDX-License-Identifier: MIT
/- What holds of every call of the contract, and what its deployed code does.
   OwnedSpec.lean has what each method does, and Statements.lean carries it to
   the bytecode: both speak of the same `dispatch`. The contract calls nobody,
   so nothing is assumed of others. -/
import Statements
import OwnedSpec

namespace OwnableSpec
open Tarn hiding dispatch
open Tarn.Tx Owned OwnedSpec

/-! ### Nobody but the owner -/

/-- A call by anyone but the owner, with any calldata and any value, changes no
    slot but that of the caller's own request. So it changes neither the owner
    nor what another account has asked for. -/
theorem stranger (allowed : Allowed) (cd : TxCall) (s : Own) (other : cd.sender ≠ ownerOf s) :
    Run.wp allowed (dispatch cd s) (Leaves fun t => ∀ k, k ≠ request cd cd.sender → t.slot k = s.slot k) := by
  unfold ownerOf at other
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro _ xs _
  · change Run.wp _ (External.quiet (transferOwnership _) cd s) _
    tarn_spec [External.quiet]
  · change Run.wp _ (External.quiet renounceOwnership cd s) _
    tarn_spec [External.quiet]
  · change Run.wp _ (External.quiet requestOwnershipHandover cd s) _
    tarn_spec [External.quiet, -slotOf, slot_wp, Query.lift_eq, request]
  · change Run.wp _ (External.quiet cancelOwnershipHandover cd s) _
    tarn_spec [External.quiet, -slotOf, slot_wp, Query.lift_eq, request]
  · change Run.wp _ (External.quiet (completeOwnershipHandover _) cd s) _
    tarn_spec [External.quiet]
  · change Run.wp _ (owner.toTx cd s) _
    tarn_spec
  · change Run.wp _ (((ownershipHandoverExpiresAt _).toTx >>= fun x => pure [x.val]) cd s) _
    simp only [ownershipHandoverExpiresAt, handoverSlot, Query.bind_eq, Query.view_eq, tx_wp]
    exact slot_wp.mpr fun _ _ => rfl

/-- So the owner stays, unless the caller's request lies in the owner's slot,
    which would be a hash with 224 bits given. -/
theorem owner_stays (allowed : Allowed) (cd : TxCall) (s : Own) (other : cd.sender ≠ ownerOf s)
    (apart : request cd cd.sender ≠ OWNER) :
    Run.wp allowed (dispatch cd s) (Leaves fun t => ownerOf t = ownerOf s) :=
  (stranger allowed cd s other).imp fun r h => by
    cases r <;> first | trivial | exact congrArg (· % W) (h _ apart.symm)

/-! ### Of the deployed code -/

/-- Whatever anyone but the owner sends to the runtime. -/
theorem runtime_stranger (cd : TxCall) (s : Own) (other : cd.sender ≠ ownerOf s) :
    ∃ r, Runs cd s Verified.code r ∧
      r.wp (fun _ _ _ => True) (Leaves fun t => ∀ k, k ≠ request cd cd.sender → t.slot k = s.slot k) :=
  ⟨_,Verified.bytecode cd s,stranger _ cd s other⟩

/-- A call of a method: its selector and at least the words of its arguments.
    Ether and bytes after them are allowed. -/
structure CallOf (cd : TxCall) (selector words : Nat) : Prop where
  selected : wshr 224 (cd.toCall 0) = selector
  size : 4 + 32 * words ≤ dataSize cd.toCall

/-- The runtime called with `transferOwnership(address)` by the owner. -/
theorem runtime_transfer (cd : TxCall) (s : Own) (h : CallOf cd 0xf2fde38b 1) (to : cd.toCall 4 < 2^160)
    (some_ : cd.toCall 4 ≠ 0) (byOwner : cd.sender = ownerOf s) (live : cd.static = false) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [] ∧ Passed s (cd.toCall 4) [OWNER] t
      | _ => False := by
  have val := address_val to
  obtain ⟨r,runs,ends⟩ := (transfer_result (fun _ _ _ => True) (Address.ofWord (cd.toCall 4))).runs (fun _ => [])
    (Verified.bytecode cd s) (External.dispatch_hit (m := dispatch.methods[0]) dispatch.distinct
      (List.getElem_mem _) h.selected (.inl rfl) h.size (by
        change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
        rw [External.checked_address to]
        rfl)) ⟨byOwner,fun e => some_ (by rw [← val, e]; rfl),live⟩
  refine ⟨r,runs,ends.imp fun r h => ?_⟩
  cases r with
  | returns => exact h.elim fun _ h => ⟨h.1,val ▸ h.2⟩
  | _ => exact h

private theorem codeBytes : ∀ b ∈ Verified.code, b < 256 := by decide +kernel

/-- The constructor returns the runtime, and the contract has the owner that
    its argument names. Zero is taken, as by the original. -/
theorem runtime_create (cd : TxCall) (s : Own) (first : Address) (rest : List Nat)
    (free : callValue cd.toCall = 0) (live : cd.static = false) :
    let args := wordsBytes [first.val] ++ rest
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
    ∃ t, returnedBytes out = some (Verified.code,t) ∧ ownerOf t = first.val ∧
      (∀ k, k ≠ OWNER → t.slot k = s.slot k) ∧
      t.logs = s.logs ++ [⟨[OwnershipTransferred.topic, 0, first.val], []⟩] := by
  dsimp only
  refine ⟨Created.bytecode _ cd s,?_⟩
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  have a0 : wordAt _ 0 = first.val := (wordAt_words rest [first.val] 0 Nat.zero_lt_one).trans (address_mod first)
  have low : first.val ≤ 2^160-1 := Nat.le_of_lt_succ first.bound
  refine ⟨(s.sstore OWNER first.val).emit ⟨[OwnershipTransferred.topic, 0, first.val],[]⟩,?_,?_,?_,?_⟩
  · have eq : create Verified.code (wordsBytes [first.val] ++ rest) cd s =
        deploy Verified.code [] cd ((s.sstore OWNER first.val).emit ⟨[OwnershipTransferred.topic, 0, first.val],[]⟩) := by
      simp only [create, Constructor.unpaid, value, free, decide_true, Tx.bind_apply, req_apply, ite_true, Run.bind,
        Constructor.addr, codeArg, a0, low, address_same, construct, setFirst,
        OwnershipTransferred.emit, logWords, Tx.emit, sstore, write, live, Bool.false_eq_true, ite_false]
      rfl
    rw [eq]
    exact (returned_deploy codeBytes _ _ _).trans (by simp only [wordsBytes, List.append_nil])
  · simp only [ownerOf, tx_frame]
  · exact fun k ne => by simp only [ne, tx_frame]
  · simp only [tx_frame]

/-! No other axiom in any of it. -/

/-- info: 'OwnedSpec.owner_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.owner_only

/-- info: 'OwnedSpec.transfer_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.transfer_result

/-- info: 'OwnedSpec.transfer_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.transfer_zero

/-- info: 'OwnedSpec.renounce_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.renounce_result

/-- info: 'OwnedSpec.request_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.request_result

/-- info: 'OwnedSpec.cancel_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.cancel_result

/-- info: 'OwnedSpec.complete_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.complete_result

/-- info: 'OwnedSpec.complete_late' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnedSpec.complete_late

/-- info: 'OwnableSpec.stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnableSpec.stranger

/-- info: 'OwnableSpec.owner_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnableSpec.owner_stays

/-- info: 'OwnableSpec.runtime_stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnableSpec.runtime_stranger

/-- info: 'OwnableSpec.runtime_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnableSpec.runtime_transfer

/-- info: 'OwnableSpec.runtime_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OwnableSpec.runtime_create

end OwnableSpec
