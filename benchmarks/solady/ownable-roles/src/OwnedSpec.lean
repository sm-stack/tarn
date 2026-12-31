-- SPDX-License-Identifier: MIT
/- What Owned.lean promises, method by method. Spec.lean says what follows for
   every call of the contract. ownable-roles has a copy of this file.

   The hash is a parameter of the model, so a claim that needs two slots apart
   says so. That nobody finds a collision of Keccak-256 is not proved here. -/
import Tarn.Tx.Spec.Patterns
import Owned

namespace OwnedSpec
open Tarn hiding dispatch
open Tarn.Tx Owned

/-! ### What the storage says -/

/-- The slot of a seed and an account. -/
def seeded (cd : TxCall) (seed who : Nat) : Nat := keccakOf cd.toCall [(who, 12, 20), (seed, 20, 12)]

def ownerOf (s : Own) : Nat := s.slot OWNER % W
def request (cd : TxCall) (who : Nat) : Nat := seeded cd 0x389a75e1 who
def expires (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (request cd who) % W

/-- `next` owns the contract, one event says so and only `slots` differ. -/
structure Passed (s : Own) (next : Nat) (slots : List Nat) (t : Own) : Prop where
  owner : ownerOf t = next
  others : ∀ k, k ∉ slots → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[OwnershipTransferred.topic, ownerOf s % 2^160, next], []⟩]

/-- The slot helper of the source answers with that slot and asks nothing. -/
theorem slot_wp {allowed : Allowed} {cd : TxCall} {s : Own} {seed : Nat} {who : Address} {k : Nat → Tx (List Nat)}
    {post : Resolved → Prop} : Run.wp allowed (((slotOf seed who).toTx >>= k) cd s) post ↔
      Run.wp allowed (k (seeded cd seed who.val) cd s) post := by
  rw [slotOf, Query.hash_eq]
  unfold Core.hashPacked
  exact Iff.rfl

/-! ### The owner alone -/

/-- For anyone else the three methods of the owner revert, whatever the
    arguments are. -/
theorem owner_only (allowed : Allowed) :
    let other := fun (cd : TxCall) (s : Own) => cd.sender ≠ ownerOf s
    let refused := fun (_ : TxCall) (_ : Own) => Unauthorized
    (∀ next, Tx.RevertsWith allowed other (transferOwnership next) refused) ∧
    Tx.RevertsWith allowed other renounceOwnership refused ∧
    ∀ next, Tx.RevertsWith allowed other (completeOwnershipHandover next) refused := by
  refine ⟨fun _ => ?_,?_,fun _ => ?_⟩ <;> tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf]

/-- The owner hands the contract over at once, to anyone but zero. -/
theorem transfer_result (allowed : Allowed) (next : Address) :
    Tx.Succeeds allowed (fun cd s => cd.sender = ownerOf s ∧ next ≠ 0 ∧ cd.static = false) (transferOwnership next)
      fun _ s _ t => Passed s next.val [OWNER] t := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf]
  constructor <;> tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf]

theorem transfer_zero (allowed : Allowed) :
    Tx.RevertsWith allowed (fun cd s => cd.sender = ownerOf s) (transferOwnership 0)
      fun _ _ => NewOwnerIsZeroAddress := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf]

theorem renounce_result (allowed : Allowed) :
    Tx.Succeeds allowed (fun cd s => cd.sender = ownerOf s ∧ cd.static = false) renounceOwnership
      fun _ s _ t => Passed s 0 [OWNER] t := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf]
  constructor <;> tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf, show (0 : Address).val = 0 from rfl]

/-! ### The handover -/

/-- Anyone may ask, for 48 hours from now and for itself alone. -/
theorem request_result (allowed : Allowed) :
    Tx.Succeeds allowed (fun cd _ => cd.static = false) requestOwnershipHandover fun cd s _ t =>
      expires cd t cd.sender = (cd.blockCtx.timestamp % W + 172800) % W ∧
      (∀ k, k ≠ request cd cd.sender → t.slot k = s.slot k) ∧
      t.logs = s.logs ++ [⟨[OwnershipHandoverRequested.topic, cd.sender], []⟩] := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, expires, request, handoverValidFor, wadd]

theorem cancel_result (allowed : Allowed) :
    Tx.Succeeds allowed (fun cd _ => cd.static = false) cancelOwnershipHandover fun cd s _ t =>
      expires cd t cd.sender = 0 ∧ (∀ k, k ≠ request cd cd.sender → t.slot k = s.slot k) ∧
      t.logs = s.logs ++ [⟨[OwnershipHandoverCanceled.topic, cd.sender], []⟩] := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, expires, request]

/-- The owner completes a request that is still open, and it is used up. -/
theorem complete_result (allowed : Allowed) (next : Address) :
    Tx.Succeeds allowed (fun cd s => cd.sender = ownerOf s ∧ cd.static = false ∧ request cd next.val ≠ OWNER ∧
        cd.blockCtx.timestamp % W ≤ expires cd s next.val) (completeOwnershipHandover next)
      fun cd s _ t => Passed s next.val [OWNER, request cd next.val] t ∧ expires cd t next.val = 0 := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf, expires, request]
  constructor <;> tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf, expires, request]

/-- With no request, or one that is over, the owner cannot. -/
theorem complete_late (allowed : Allowed) (next : Address) :
    Tx.RevertsWith allowed (fun cd s => cd.sender = ownerOf s ∧
        expires cd s next.val < cd.blockCtx.timestamp % W) (completeOwnershipHandover next)
      fun _ _ => NoHandoverRequest := by
  tarn_spec [-slotOf, slot_wp, Query.lift_eq, ownerOf, expires, request]

end OwnedSpec

axioms_within [propext, Quot.sound] for
  OwnedSpec.slot_wp OwnedSpec.owner_only OwnedSpec.transfer_result
  OwnedSpec.transfer_zero OwnedSpec.renounce_result OwnedSpec.request_result
  OwnedSpec.cancel_result OwnedSpec.complete_result OwnedSpec.complete_late
