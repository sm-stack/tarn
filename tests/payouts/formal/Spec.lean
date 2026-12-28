/- What the two loops of this contract have done when they return, whatever
   each payee and each child answers. A callee may call back in the middle of
   a loop. What is assumed of that is `Preserves (Booked n)`: it does not
   lower the amount booked as paid. `books_last` proves the same of every call
   of this contract, so the assumption holds of a callee that can only call
   the contract back (`Reentered`), and the claims with that name drop it.
   That the chain lets nobody else write the storage, and which address
   CREATE2 gives, is not claimed here. Nothing is said of ether. -/
import Statements
import Tarn.Tx.Inverse
import Tarn.Tx.Rules
import Tarn.Tx.Frame
import Tarn.Tx.Reenter

set_option maxRecDepth 16000

namespace PayoutsSpec
open Tarn hiding dispatch
open Tarn.Tx

/-- At least `n` is booked as paid. -/
def Booked (n : Nat) (s : Own) : Prop := n ≤ s.slot Book.paid % W

/-- Word `i` of an array of the calldata. -/
def word (cd : TxCall) (off i : Nat) : Nat := cd.toCall (wadd off (wmul 32 i))

/-- The first `k` amounts, added without a modulus. -/
def sum (cd : TxCall) (off : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sum cd off k + word cd off k

/-- The events of the first `k` payments, in order. -/
def payments (cd : TxCall) (to amounts : Nat) : Nat → List Log
  | 0 => []
  | k+1 => payments cd to amounts k ++ [⟨[Paid.topic, word cd to k], bytesOf 32 (word cd amounts k)⟩]

/-- `payAll` returned the sum of the amounts. It is booked on top of the `n`
    that were there, and each payment is logged, in order. Between them stand
    the logs of callees that called back. -/
def PaidAll (cd : TxCall) (s : Own) (n : Nat) (to : CallArray Address) (amounts : CallArray U256) : Resolved → Prop
  | .returns out t => to.len = amounts.len ∧ out = [sum cd amounts.off to.len] ∧
      Booked (n + sum cd amounts.off to.len) t ∧
      (s.logs ++ payments cd to.off amounts.off to.len).Sublist t.logs
  | .raw .. | .destroys .. => False
  | .reverts _ | .halts => True

theorem payAll_booked (cd : TxCall) (s : Own) (n : Nat) (to : CallArray Address) (amounts : CallArray U256)
    (before : Booked n s) :
    Run.wp (Preserves (Booked n)) ((payAll to amounts >>= fun total => pure [total.val]) cd s)
      (PaidAll cd s n to amounts) := by
  simp +contextual only [payAll, PaidAll, tx_wp]
  intro len
  refine Run.wp_forIn
    (fun i total t => total.val = sum cd amounts.off i ∧ Booked n t ∧
      (s.logs ++ payments cd to.off amounts.off i).Sublist t.logs)
    (fun total t => total.val = sum cd amounts.off to.len ∧ Booked n t ∧
      (s.logs ++ payments cd to.off amounts.off to.len).Sublist t.logs)
    ⟨rfl,before,by simp [payments]⟩ ?_ (fun _ _ h => len ▸ h) ?_
  · intro i total t next _ ⟨so,booked,logged⟩ again _
    simp +contextual only [Paid.emit, PaidAll, booked, tx_wp]
    intro _ low _ _ _ st added kept _
    refine again _ _ ⟨congrArg (· + _) so,kept,?_⟩
    rw [address_val (Nat.lt_succ_of_le low),payments,← List.append_assoc]
    exact (logged.trans (List.sublist_append_left ..)).append (.refl _)
  · intro total t ⟨so,booked,logged⟩
    simp +contextual only [Book.paid.get, Book.paid.set, PaidAll, tx_wp, tx_frame]
    refine fun fits _ => ⟨len,so ▸ rfl,?_,logged⟩
    simp only [Booked, Book.paid, ← so, fits, tx_frame] at booked ⊢
    exact Nat.add_le_add_right booked _

/-- What is known of each address that CREATE2 answers. -/
def Gives (P : Nat → Nat → List Nat → Nat → Prop) : Allowed
  | .create value (some salt) init, _, .ok addr _ _ => P value salt init addr
  | _, _, _ => True

/-- `makeAll` made `count` children, one for each salt from `salt` on, and
    returned the last of them, or what `last` held if it made none. -/
def MadeAll (P : Nat → Nat → List Nat → Nat → Prop) (s : Own) (count salt x : U256) : Resolved → Prop
  | .returns out _ => ∃ made : List Nat, made.length = count.val ∧
      (∀ i (h : i < made.length), made[i] ≠ 0 ∧
        ∃ a, made[i] = a % 2^160 ∧ P 0 (salt.val + i) (embed Child.code [x.val]) a) ∧
      out = [made.getLastD (s.slot Book.last % W % 2^160)]
  | .raw .. | .destroys .. => False
  | .reverts _ | .halts => True

theorem makeAll_made (P : Nat → Nat → List Nat → Nat → Prop) (cd : TxCall) (s : Own) (count salt x : U256) :
    Run.wp (Gives P) (makeAll count salt x cd s) (MadeAll P s count salt x) := by
  simp only [makeAll, tx_wp]
  let so (i : Nat) (t : Own) := ∃ made : List Nat, made.length = i ∧
    (∀ i (h : i < made.length), made[i] ≠ 0 ∧
      ∃ a, made[i] = a % 2^160 ∧ P 0 (salt.val + i) (embed Child.code [x.val]) a) ∧
    t.slot Book.last % W % 2^160 = made.getLastD (s.slot Book.last % W % 2^160)
  refine Run.wp_forIn (fun i at_ t => at_.val = salt.val + i ∧ so i t) (fun _ t => so count.val t)
    ⟨rfl,[],rfl,nofun,rfl⟩ ?_ (fun _ _ h => h.2) ?_
  · intro i at_ t next _ ⟨here,made,size,all,_⟩ again _
    simp +contextual only [Book.last.set, MadeAll, tx_wp, tx_frame]
    intro _ a st added given some _
    refine again _ _ ⟨congrArg (· + 1) here,made ++ [a % 2^160],by simp [size],fun j h => ?_,?_⟩
    · by_cases old : j < made.length
      · rw [List.getElem_append_left old]; exact all j old
      · have e : j = i := by simp at h; omega
        subst e
        subst size
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self,List.getElem_cons_zero]
        exact ⟨some,a,rfl,here ▸ given⟩
    · simp only [List.getLastD_concat, Book.last, tx_frame]
  · intro _ t ⟨made,size,all,last⟩
    simp only [Book.last.get, tx_wp, tx_frame]
    exact ⟨made,size,all,congrArg (fun a => [a]) last⟩

private theorem payOne_booked (cd : TxCall) (s : Own) (n : Nat) (dst : Address) (amount : U256) (tell : Bool)
    (before : Booked n s) :
    Run.wp (Preserves (Booked n)) ((payOne dst amount tell >>= fun x => pure [x.val]) cd s) (Leaves (Booked n)) := by
  simp +contextual only [payOne, Book.paid.get, Book.paid.set, Book.missed.get, Book.missed.set, before, tx_wp]
  simp +contextual only [Booked, Book.paid, Nat.le_add_right_of_le, tx_frame]

private theorem makeAll_booked (cd : TxCall) (s : Own) (n : Nat) (count salt x : U256) (before : Booked n s) :
    Run.wp (Preserves (Booked n)) (makeAll count salt x cd s) (Leaves (Booked n)) := by
  simp only [makeAll, tx_wp]
  refine Run.wp_forIn (fun _ _ => Booked n) (fun _ => Booked n) before ?_ (fun _ _ h => h) ?_
  · intro i at_ t next _ booked again _
    simp +contextual only [Book.last.set, booked, tx_wp]
    exact fun _ _ _ _ kept _ _ _ => again _ _ kept
  · simp +contextual only [Book.last.get, tx_wp]

/-- No call of this contract lowers what is booked, if none that comes back
    in the middle of it does. So the assumption of `payAll_booked` holds of
    the contract's own methods. -/
theorem books_last (n : Nat) (cd : TxCall) (s : Own) (before : Booked n s) :
    Run.wp (Preserves (Booked n)) (dispatch cd s) (Leaves (Booked n)) := by
  unfold dispatch
  rcases External.dispatch_cases dispatch.methods cd s with ⟨e,h⟩ | ⟨m,mem,xs,h⟩ <;> rw [h]
  · trivial
  simp only [dispatch.methods, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · refine Run.wp_of_list trivial (Run.wp_of_list trivial ?_)
    refine Run.wp_mono (fun _ _ _ ok => ok) (fun r h => ?_) (payAll_booked cd s n _ _ before)
    cases r <;> first | trivial | exact Nat.le_trans (Nat.le_add_right ..) h.2.2.1 | exact h.elim
  · exact payOne_booked cd s n xs.1 xs.2.1 xs.2.2.1 before
  · exact makeAll_booked cd s n xs.1 xs.2.1 xs.2.2.1 before

private theorem booked_same {n : Nat} {s t : Own} (same : Own.Same s t) (h : Booked n s) : Booked n t := by
  unfold Booked
  rwa [same.slot Book.paid (by decide)]

/-- The contract against itself: callees may call any method, and those may
    call out again. -/
theorem books_reentered (n : Nat) (cd : TxCall) (s : Own) (before : Booked n s) :
    Run.wp (Reentered dispatch) (dispatch cd s) (Leaves (Booked n)) :=
  Run.wp_reentered booked_same (books_last n) (books_last n cd s before)

/-- `payAll_booked` for such callees. -/
theorem payAll_reentered (cd : TxCall) (s : Own) (n : Nat) (to : CallArray Address) (amounts : CallArray U256)
    (before : Booked n s) :
    Run.wp (Reentered dispatch) ((payAll to amounts >>= fun total => pure [total.val]) cd s)
      (PaidAll cd s n to amounts) :=
  Run.wp_reentered booked_same (books_last n) (payAll_booked cd s n to amounts before)

/-! ### The runtime

It carries the child's code after its own. The first two are calls in
Solidity's encoding, with the arrays where the encoder puts them. The last is
of any call. -/

theorem runtime_payAll (cd : TxCall) (s : Own) (n : Nat) (before : Booked n s) (vs : List SolidityABI.AbiValue)
    (ok : ABI.Canonical dispatch.methods[0] vs) :
    let sent := External.input dispatch.methods[0] vs cd
    let xs := ABI.decodeArgs dispatch.methods[0].params vs
    ∃ r, Runs sent s (Verified.code ++ Child.code) r ∧
      Run.wp (Preserves (Booked n)) r (PaidAll sent s n (External.list xs.1) (External.list xs.2.1)) :=
  External.encodedCall_wp dispatch.distinct (List.getElem_mem _) ok cd s (.inl rfl) (Verified.bytecode _ s)
    (Run.wp_of_list trivial (Run.wp_of_list trivial (payAll_booked _ s n _ _ before)))

theorem runtime_makeAll (P : Nat → Nat → List Nat → Nat → Prop) (cd : TxCall) (s : Own) (free : cd.value = 0)
    (vs : List SolidityABI.AbiValue) (ok : ABI.Canonical dispatch.methods[2] vs) :
    let xs := ABI.decodeArgs dispatch.methods[2].params vs
    ∃ r, Runs (External.input dispatch.methods[2] vs cd) s (Verified.code ++ Child.code) r ∧
      Run.wp (Gives P) r (MadeAll P s xs.1 xs.2.1 xs.2.2.1) :=
  External.encodedCall_wp dispatch.distinct (List.getElem_mem _) ok cd s (.inr free) (Verified.bytecode _ s)
    (makeAll_made P _ s _ _ _)

theorem runtime_books (n : Nat) (cd : TxCall) (s : Own) (before : Booked n s) :
    ∃ r, Runs cd s (Verified.code ++ Child.code) r ∧ Run.wp (Preserves (Booked n)) r (Leaves (Booked n)) :=
  ⟨_,Verified.bytecode cd s,books_last n cd s before⟩

/-- `runtime_payAll` and `runtime_books` with nothing assumed of a callee but
    that it writes the storage only by calling the contract. -/
theorem runtime_reentered (cd : TxCall) (s : Own) (n : Nat) (before : Booked n s) :
    (∃ r, Runs cd s (Verified.code ++ Child.code) r ∧ Run.wp (Reentered dispatch) r (Leaves (Booked n))) ∧
    ∀ vs (_ : ABI.Canonical dispatch.methods[0] vs),
      let sent := External.input dispatch.methods[0] vs cd
      let xs := ABI.decodeArgs dispatch.methods[0].params vs
      ∃ r, Runs sent s (Verified.code ++ Child.code) r ∧
        Run.wp (Reentered dispatch) r (PaidAll sent s n (External.list xs.1) (External.list xs.2.1)) :=
  ⟨⟨_,Verified.bytecode cd s,books_reentered n cd s before⟩,fun vs ok =>
    External.encodedCall_wp dispatch.distinct (List.getElem_mem _) ok cd s (.inl rfl) (Verified.bytecode _ s)
      (Run.wp_of_list trivial (Run.wp_of_list trivial (payAll_reentered _ s n _ _ before)))⟩

/-- info: 'PayoutsSpec.runtime_payAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_payAll

/-- info: 'PayoutsSpec.runtime_makeAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_makeAll

/-- info: 'PayoutsSpec.runtime_books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_books

/-- info: 'PayoutsSpec.runtime_reentered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_reentered

end PayoutsSpec
