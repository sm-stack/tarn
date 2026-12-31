-- SPDX-License-Identifier: MIT
/- What the roles promise, method by method, and what holds of every call of the
   contract. OwnedSpec.lean has the methods of the owner, and Statements.lean
   carries all of it to the bytecode: both speak of the same `dispatch`. The
   contract calls nobody, so nothing is assumed of others.

   A role is one bit, so what an account has is said bit by bit. -/
import Statements
import OwnedSpec

namespace RolesSpec
open Tarn hiding dispatch
open Tarn.Tx Owned Roles OwnedSpec

-- What a method that only reads is as one of `Tx`.
attribute [local tx_wp] Query.lift_eq Query.bind_eq Query.pure_eq Query.view_eq Query.req_eq Link.query_split slot_wp

def held (cd : TxCall) (who : Nat) : Nat := seeded cd 0x8b78c6d8 who
def rolesAt (cd : TxCall) (s : Own) (who : Nat) : Nat := s.slot (held cd who) % W

theorem or_bit (a b i : Nat) : (wor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem cut_bit (a b i : Nat) : (wxor a (wand a b)).testBit i = (a.testBit i && !b.testBit i) := by
  unfold wxor wand
  rw [show Nat.xor a (Nat.land a b) = a ^^^ (a &&& b) from rfl, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem or_lt {a b : Nat} (h : a < W) (g : b < W) : wor a b < W := Nat.or_lt_two_pow h g
theorem cut_lt {a b : Nat} (h : a < W) : wxor a (wand a b) < W :=
  Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt Nat.and_le_left h)

/-! ### What the owner does -/

/-- Only the owner gives roles or takes them from others. -/
theorem admin_only (allowed : Allowed) (user : Address) (roles : U256) :
    let other := fun (cd : TxCall) (s : Own) => cd.sender ≠ ownerOf s
    let refused := fun (_ : TxCall) (_ : Own) => Unauthorized
    Tx.RevertsWith allowed other (grantRoles user roles) refused ∧
    Tx.RevertsWith allowed other (revokeRoles user roles) refused := by
  refine ⟨?_,?_⟩ <;> tarn_spec [ownerOf]

/-- `user` has every role with `now i`, one event says so and no other slot
    differs. -/
structure Changed (cd : TxCall) (s : Own) (user : Nat) (now : Nat → Bool) (t : Own) : Prop where
  roles : ∀ i, (rolesAt cd t user).testBit i = now i
  others : ∀ k, k ≠ held cd user → t.slot k = s.slot k
  event : t.logs = s.logs ++ [⟨[RolesUpdated.topic, user, rolesAt cd t user], []⟩]

private theorem changed {cd : TxCall} {s : Own} {user n : Nat} {now : Nat → Bool} (lt : n < W)
    (bits : ∀ i, n.testBit i = now i) :
    Changed cd s user now ((s.sstore (held cd user) n).emit ⟨[RolesUpdated.topic, user, n],[]⟩) := by
  have at_ : rolesAt cd ((s.sstore (held cd user) n).emit ⟨[RolesUpdated.topic, user, n],[]⟩) user = n := by
    simp only [rolesAt, lt, tx_frame]
  exact ⟨by rw [at_]; exact bits,fun k ne => by simp only [ne, tx_frame],by rw [at_]; simp only [tx_frame]⟩

private theorem of_nat {n : Nat} (h : n < W) : (Word256.ofNat n : U256).val = n := Nat.mod_eq_of_lt h
private theorem slot_lt (s : Own) (q : Nat) : s.slot q % W < W := Nat.mod_lt _ (by decide)

theorem grant_result (allowed : Allowed) (user : Address) (roles : U256) :
    Tx.Succeeds allowed (fun cd s => cd.sender = ownerOf s ∧ cd.static = false) (grantRoles user roles)
      fun cd s _ t => Changed cd s user.val (fun i => (rolesAt cd s user.val).testBit i || roles.val.testBit i) t := by
  tarn_spec [-slotOf, ownerOf]
  have lt := or_lt (slot_lt s (seeded cd 0x8b78c6d8 user.val)) roles.bound
  rw [of_nat lt]
  exact changed lt fun i => or_bit ..

theorem revoke_result (allowed : Allowed) (user : Address) (roles : U256) :
    Tx.Succeeds allowed (fun cd s => cd.sender = ownerOf s ∧ cd.static = false) (revokeRoles user roles)
      fun cd s _ t => Changed cd s user.val (fun i => (rolesAt cd s user.val).testBit i && !roles.val.testBit i) t := by
  tarn_spec [-slotOf, ownerOf]
  have lt := cut_lt (b := roles.val) (slot_lt s (seeded cd 0x8b78c6d8 user.val))
  rw [of_nat lt]
  exact changed lt fun i => cut_bit ..

/-- Anyone gives up roles of its own. -/
theorem renounce_result (allowed : Allowed) (roles : U256) :
    Tx.Succeeds allowed (fun cd _ => cd.static = false) (renounceRoles roles)
      fun cd s _ t => Changed cd s cd.sender (fun i => (rolesAt cd s cd.sender).testBit i && !roles.val.testBit i) t := by
  tarn_spec [-slotOf]
  have lt := cut_lt (b := roles.val) (slot_lt s (seeded cd 0x8b78c6d8 cd.sender))
  rw [of_nat lt]
  exact changed lt fun i => cut_bit ..

/-! ### What the checks let through -/

/-- `onlyRoles`: whoever has one of the roles, the owner or not. -/
theorem roles_check (allowed : Allowed) (roles : U256) :
    Tx.Succeeds allowed (fun cd s => wand (rolesAt cd s cd.sender) roles.val ≠ 0) (checkRoles roles).toTx
      (fun _ s out t => out = [] ∧ t = s) ∧
    Tx.RevertsWith allowed (fun cd s => wand (rolesAt cd s cd.sender) roles.val = 0) (checkRoles roles).toTx
      fun _ _ => Unauthorized := by
  refine ⟨?_,?_⟩ <;> tarn_spec [-slotOf, rolesAt, held]

/-- `onlyOwnerOrRoles` and `onlyRolesOrOwner`: the owner too. They differ in
    what they read first and not in whom they let through. -/
theorem owner_check (allowed : Allowed) (roles : U256) :
    let isOwner := fun (cd : TxCall) (s : Own) => cd.sender = ownerOf s
    let hasOne := fun (cd : TxCall) (s : Own) => wand (rolesAt cd s cd.sender) roles.val ≠ 0
    let passes := fun (_ : TxCall) (s : Own) (out : List Nat) (t : Own) => out = [] ∧ t = s
    let neither := fun (cd : TxCall) (s : Own) => cd.sender ≠ ownerOf s ∧ wand (rolesAt cd s cd.sender) roles.val = 0
    let refused := fun (_ : TxCall) (_ : Own) => Unauthorized
    Tx.Succeeds allowed isOwner (checkOwnerOrRoles roles).toTx passes ∧
    Tx.Succeeds allowed hasOne (checkOwnerOrRoles roles).toTx passes ∧
    Tx.Succeeds allowed isOwner (checkRolesOrOwner roles).toTx passes ∧
    Tx.Succeeds allowed hasOne (checkRolesOrOwner roles).toTx passes ∧
    Tx.RevertsWith allowed neither (checkOwnerOrRoles roles).toTx refused ∧
    Tx.RevertsWith allowed neither (checkRolesOrOwner roles).toTx refused := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> tarn_spec [-slotOf, ownerOf, rolesAt, held]

/-! ### Nobody but the owner -/

/-- What a call by anyone but the owner leaves: every slot but two of the
    caller's own as it was, that of its request and that of its roles. -/
structure Harmless (cd : TxCall) (s t : Own) : Prop where
  others : ∀ k, k ≠ request cd cd.sender → k ≠ held cd cd.sender → t.slot k = s.slot k
  /-- And it has no role that it had not. -/
  roles : request cd cd.sender ≠ held cd cd.sender →
    ∀ i, (rolesAt cd t cd.sender).testBit i = true → (rolesAt cd s cd.sender).testBit i = true

private theorem harmless_same {cd : TxCall} {s : Own} : Harmless cd s s := ⟨fun _ _ _ => rfl,fun _ _ h => h⟩

/-- A call by anyone but the owner, with any calldata and any value: nobody
    gives itself a role, and nobody touches the owner, the roles of others or
    what others have asked for. -/
theorem stranger (allowed : Allowed) (cd : TxCall) (s : Own) (other : cd.sender ≠ ownerOf s) :
    Run.wp allowed (dispatch cd s) (Leaves (Harmless cd s)) := by
  unfold ownerOf at other
  have quiet {x : Tx Unit} {Q : Unit → Own → Prop} {o : Resolved → Prop} (h : (x cd s).ends allowed Q o)
      (f : ∀ t, Q () t → Harmless cd s t) (g : ∀ r, o r → Leaves (Harmless cd s) r) :
      Run.wp allowed (External.quiet x cd s) (Leaves (Harmless cd s)) :=
    (h.returns fun _ => []).imp fun r h => by
      cases r with
      | returns => exact h.elim fun _ h => f _ h.2
      | _ => exact g _ h
  have reads {α : Type} (x : Query α) (f : α → List Nat) :
      Run.wp allowed ((x.toTx >>= fun a => pure (f a)) cd s) (Leaves (Harmless cd s)) := by
    rw [Tx.bind_apply]
    show Run.wp _ (Run.bind ((x cd s).run s) _) _
    induction x cd s with
    | ok => exact harmless_same
    | ask q r k ih => exact fun a _ => ih a
    | _ => trivial
  have words (x : Query (List Nat)) : Run.wp allowed (x.toTx cd s) (Leaves (Harmless cd s)) := by
    have := reads x id
    rwa [show (x.toTx >>= fun a => (pure (id a) : Tx (List Nat))) = x.toTx from Tx.bind_pure _] at this
  have halt : cd.static = false ∨ cd.static = true := by cases cd.static <;> simp
  refine External.dispatch_all (P := (Run.wp _ · _)) (fun _ => trivial) ?_
  simp only [dispatch.methods, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> intro _ xs _
  · exact quiet ((owner_only allowed).1 _ cd s other) (fun _ h => h.elim) fun r h => by cases r <;> trivial
  · exact quiet ((owner_only allowed).2.1 cd s other) (fun _ h => h.elim) fun r h => by cases r <;> trivial
  · change Run.wp _ (External.quiet requestOwnershipHandover cd s) _
    tarn_spec [External.quiet, -slotOf]
    exact ⟨fun k a _ => by rw [show seeded cd 949646817 cd.sender = request cd cd.sender from rfl]; simp only [a, tx_frame],
      fun apart i h => by simpa only [rolesAt, tx_frame, show seeded cd 949646817 cd.sender = request cd cd.sender from rfl, apart.symm] using h⟩
  · change Run.wp _ (External.quiet cancelOwnershipHandover cd s) _
    tarn_spec [External.quiet, -slotOf]
    exact ⟨fun k a _ => by rw [show seeded cd 949646817 cd.sender = request cd cd.sender from rfl]; simp only [a, tx_frame],
      fun apart i h => by simpa only [rolesAt, tx_frame, show seeded cd 949646817 cd.sender = request cd cd.sender from rfl, apart.symm] using h⟩
  · exact quiet ((owner_only allowed).2.2 _ cd s other) (fun _ h => h.elim) fun r h => by cases r <;> trivial
  · change Run.wp _ (owner.toTx cd s) _
    tarn_spec
    exact harmless_same
  · exact reads (ownershipHandoverExpiresAt _) fun x => [x.val]
  · exact quiet ((admin_only allowed _ _).1 cd s other) (fun _ h => h.elim) fun r h => by cases r <;> trivial
  · exact quiet ((admin_only allowed _ _).2 cd s other) (fun _ h => h.elim) fun r h => by cases r <;> trivial
  · rcases halt with live | static
    · exact quiet (renounce_result allowed _ cd s live) (fun t h => ⟨fun k _ n => h.others k n,fun _ i b => by
        rw [h.roles i, Bool.and_eq_true] at b; exact b.1⟩) fun r h => h.elim
    · change Run.wp _ (External.quiet (renounceRoles _) cd s) _
      tarn_spec [External.quiet, -slotOf]
  · exact reads (rolesOf _) fun x => [x.val]
  all_goals exact words _

/-- What the two questions about roles answer. -/
theorem roles_answers (allowed : Allowed) (user : Address) (roles : U256) :
    Tx.Succeeds allowed (fun _ _ => True) (hasAnyRole user roles).toTx (fun cd s out t =>
      out = [if wand (rolesAt cd s user.val) roles.val = 0 then 0 else 1] ∧ t = s) ∧
    Tx.Succeeds allowed (fun _ _ => True) (hasAllRoles user roles).toTx (fun cd s out t =>
      out = [if wand (rolesAt cd s user.val) roles.val = roles.val then 1 else 0] ∧ t = s) := by
  refine ⟨?_,?_⟩ <;> tarn_spec [-slotOf, rolesAt, held]

/-! ### Of the deployed code -/

/-- Whatever anyone but the owner sends to the runtime. -/
theorem runtime_stranger (cd : TxCall) (s : Own) (other : cd.sender ≠ ownerOf s) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) (Leaves (Harmless cd s)) :=
  ⟨_,Verified.bytecode cd s,stranger _ cd s other⟩

set_option maxRecDepth 2000 in
/-- The runtime called with `grantRoles(address,uint256)` by the owner. Ether
    and bytes after the arguments are allowed. -/
theorem runtime_grant (cd : TxCall) (s : Own) (selected : wshr 224 (cd.toCall 0) = 0x1c10893f)
    (size : 68 ≤ dataSize cd.toCall) (to : cd.toCall 4 < 2^160) (byOwner : cd.sender = ownerOf s)
    (live : cd.static = false) :
    ∃ r, Runs cd s Verified.code r ∧ r.wp (fun _ _ _ => True) fun
      | .returns out t => out = [] ∧ Changed cd s (cd.toCall 4)
          (fun i => (rolesAt cd s (cd.toCall 4)).testBit i || (cd.toCall 36).testBit i) t
      | _ => False := by
  have val := address_val to
  obtain ⟨r,runs,ends⟩ := (grant_result (fun _ _ _ => True) (Address.ofWord (cd.toCall 4))
    (Word256.read cd.toCall 36)).runs (fun _ => [])
    (Verified.bytecode cd s) (External.dispatch_hit (m := dispatch.methods[7]) dispatch.distinct
      (List.getElem_mem _) selected (.inl rfl) size (by
        change (Prelude.checkedAddress (cd.toCall 4)).bind _ = _
        rw [External.checked_address to]
        rfl)) ⟨byOwner,live⟩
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

/-- info: 'RolesSpec.admin_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.admin_only

/-- info: 'RolesSpec.grant_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.grant_result

/-- info: 'RolesSpec.revoke_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.revoke_result

/-- info: 'RolesSpec.renounce_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.renounce_result

/-- info: 'RolesSpec.roles_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.roles_check

/-- info: 'RolesSpec.owner_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.owner_check

/-- info: 'RolesSpec.roles_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.roles_answers

/-- info: 'RolesSpec.stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.stranger

/-- info: 'RolesSpec.runtime_stranger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.runtime_stranger

/-- info: 'RolesSpec.runtime_grant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.runtime_grant

/-- info: 'RolesSpec.runtime_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RolesSpec.runtime_create

end RolesSpec
