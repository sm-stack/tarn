/- What the setters leave of a shared word, what the constructor returns, and
   that a runtime deployed from those bytes reads them. The chain's part, that
   the account holds what was returned, is the hypothesis `own`. -/
import Statements
import Tarn.Tx.Normalize
import Tarn.Tx.PackedProof

set_option maxRecDepth 16000

namespace VaultSpec
open Tarn hiding dispatch
open Tarn.Tx

/-- The fields of slot 0, in order, and those of slot 2. -/
def first (s : Own) : List Nat :=
  let w := s.slot 0 % W
  [Vault.owner.of w, Vault.paused.of w, Vault.fee.of w, Vault.nonce.of w]

def third (s : Own) : List Nat :=
  let w := s.slot 2 % W
  [Vault.low.of w, Vault.high.of w]

/-- Slot `k` holds `w` and nothing else moved. -/
def Only (k w : Nat) (s t : Own) : Prop := t = s.sstore k w

theorem Only.other {k w s t} (h : Only k w s t) : ∀ q, q ≠ k → t.slot q = s.slot q := by
  subst h
  exact fun q ne => ite_eq_right ne

private theorem put_slot (s : Own) (k v : Nat) : (s.sstore k v).slot k = v := ite_eq_left rfl

private theorem stored {cd : TxCall} {k v : Nat} {s t : Own}
    (h : sstore k v cd s = .pure () t) : t = s.sstore k v := by
  unfold sstore write at h
  split at h
  · cases h
  · injection h with _ e
    exact e.symm

private theorem fitted {cd : TxCall} {v max k : Nat} {f : U256 → Nat} {s t : Own}
    (h : (Core.req (decide (v ≤ max)) [] >>= fun _ => readSlot k >>= fun old => sstore k (f old) :
      Tx Unit) cd s = .pure () t) :
    v ≤ max ∧ t = s.sstore k (f ⟨s.slot k % W,Nat.mod_lt _ (by decide)⟩) := by
  rw [Tx.bind_apply,req_apply] at h
  by_cases fit : v ≤ max
  · rw [decide_eq_true fit] at h
    exact ⟨fit,stored h⟩
  · rw [decide_eq_false fit] at h
    cases h

private theorem kept {k x : Nat} {s t : Own} (e : t = s.sstore k x) (lt : x < W) : t.slot k % W = x := by
  subst e
  rw [put_slot,Nat.mod_eq_of_lt lt]

private theorem bool_lt (b : Bool) : boolWord b < 2^8 := by cases b <;> decide

/-! Each setter replaces its own field and leaves its neighbours, and every
other slot, as they were. -/

theorem owner_set {cd : TxCall} {s t : Own} {v : Address} (h : Vault.owner.set v cd s = .pure () t) :
    first t = (first s).set 0 v.val ∧ ∀ q, q ≠ 0 → t.slot q = s.slot q := by
  have e := stored h
  have lt : v.val < 2^160 := v.bound
  refine ⟨?_,Only.other e⟩
  have w := kept e (by apply withField_lt; decide +kernel)
  simp only [first,w,List.set,List.cons.injEq,and_true]
  exact ⟨field_same 160 (by decide +kernel) lt,
    field_other 160 8 (by decide +kernel) lt,
    field_other 160 16 (by decide +kernel) lt,
    field_other 160 64 (by decide +kernel) lt⟩

theorem paused_set {cd : TxCall} {s t : Own} {v : Bool} (h : Vault.paused.set v cd s = .pure () t) :
    first t = (first s).set 1 (boolWord v) ∧ ∀ q, q ≠ 0 → t.slot q = s.slot q := by
  have e := stored h
  have lt := bool_lt v
  refine ⟨?_,Only.other e⟩
  have w := kept e (by apply withField_lt; decide +kernel)
  simp only [first,w,List.set,List.cons.injEq,and_true]
  exact ⟨field_other 8 160 (by decide +kernel) lt,
    field_same 8 (by decide +kernel) lt,
    field_other 8 16 (by decide +kernel) lt,
    field_other 8 64 (by decide +kernel) lt⟩

theorem fee_set {cd : TxCall} {s t : Own} {v : U256} (h : Vault.fee.set v cd s = .pure () t) :
    v.val < 2^16 ∧ first t = (first s).set 2 v.val ∧ ∀ q, q ≠ 0 → t.slot q = s.slot q := by
  obtain ⟨le,e⟩ := fitted h
  have lt : v.val < 2^16 := by omega
  refine ⟨lt,?_⟩
  refine ⟨?_,Only.other e⟩
  have w := kept e (by apply withField_lt; decide +kernel)
  simp only [first,w,List.set,List.cons.injEq,and_true]
  exact ⟨field_other 16 160 (by decide +kernel) lt,
    field_other 16 8 (by decide +kernel) lt,
    field_same 16 (by decide +kernel) lt,
    field_other 16 64 (by decide +kernel) lt⟩

theorem nonce_set {cd : TxCall} {s t : Own} {v : U256} (h : Vault.nonce.set v cd s = .pure () t) :
    v.val < 2^64 ∧ first t = (first s).set 3 v.val ∧ ∀ q, q ≠ 0 → t.slot q = s.slot q := by
  obtain ⟨le,e⟩ := fitted h
  have lt : v.val < 2^64 := by omega
  refine ⟨lt,?_⟩
  refine ⟨?_,Only.other e⟩
  have w := kept e (by apply withField_lt; decide +kernel)
  simp only [first,w,List.set,List.cons.injEq,and_true]
  exact ⟨field_other 64 160 (by decide +kernel) lt,
    field_other 64 8 (by decide +kernel) lt,
    field_other 64 16 (by decide +kernel) lt,
    field_same 64 (by decide +kernel) lt⟩

theorem low_set {cd : TxCall} {s t : Own} {v : U256} (h : Vault.low.set v cd s = .pure () t) :
    v.val < 2^128 ∧ third t = (third s).set 0 v.val ∧ ∀ q, q ≠ 2 → t.slot q = s.slot q := by
  obtain ⟨le,e⟩ := fitted h
  have lt : v.val < 2^128 := by omega
  refine ⟨lt,?_⟩
  refine ⟨?_,Only.other e⟩
  have w := kept e (by apply withField_lt; decide +kernel)
  simp only [third,w,List.set,List.cons.injEq,and_true]
  exact ⟨field_same 128 (by decide +kernel) lt,
    field_other 128 128 (by decide +kernel) lt⟩

theorem high_set {cd : TxCall} {s t : Own} {v : U256} (h : Vault.high.set v cd s = .pure () t) :
    v.val < 2^128 ∧ third t = (third s).set 1 v.val ∧ ∀ q, q ≠ 2 → t.slot q = s.slot q := by
  obtain ⟨le,e⟩ := fitted h
  have lt : v.val < 2^128 := by omega
  refine ⟨lt,?_⟩
  refine ⟨?_,Only.other e⟩
  have w := kept e (by apply withField_lt; decide +kernel)
  simp only [third,w,List.set,List.cons.injEq,and_true]
  exact ⟨field_other 128 128 (by decide +kernel) lt,
    field_same 128 (by decide +kernel) lt⟩

/-! Deployment and what the runtime then reads. -/

private theorem ran {α β : Type} {x : Tx α} {k : α → Tx β} {cd : TxCall} {s t : Own} {b : β}
    (h : (x >>= k) cd s = .pure b t) : ∃ a u, x cd s = .pure a u ∧ k a cd u = .pure b t := by
  rw [Tx.bind_apply] at h
  cases e : x cd s <;> rw [e] at h
  case pure a u => exact ⟨a,u,rfl,h⟩
  all_goals cases h

private theorem addr_val {x : Nat} (h : x < 2^160) : (Address.ofWord x).val = x := and_mask 160 x h

private theorem addr_eq (a : Address) : Address.ofWord a.val = a := by
  have := addr_val a.bound
  cases a
  simp only [Address.ofWord] at *
  congr

private theorem set_ok {cd : TxCall} (live : cd.static = false) (k v : Nat) (s : Own) :
    sstore k v cd s = .pure () (s.sstore k v) := by
  unfold sstore write
  rw [live]
  rfl

private theorem fit_ok {cd : TxCall} (live : cd.static = false) {v max : Nat} (le : v ≤ max) (k : Nat)
    (f : U256 → Nat) (s : Own) :
    (Core.req (decide (v ≤ max)) [] >>= fun _ => readSlot k >>= fun old => sstore k (f old) : Tx Unit) cd s =
      .pure () (s.sstore k (f ⟨s.slot k % W,Nat.mod_lt _ (by decide)⟩)) := by
  rw [Tx.bind_apply,req_apply,decide_eq_true le]
  exact set_ok live _ _ _

private theorem required {b : Bool} {cd : TxCall} {s t : Own} {u : Unit}
    (h : (Core.req b [] : Tx Unit) cd s = .pure u t) : b = true ∧ s = t := by
  rw [req_apply] at h
  cases b
  · cases h
  · injection h with _ e
    exact ⟨rfl,e⟩

private theorem added {cd : TxCall} {s t : Own} {x y z : U256} (h : (x + y : Tx U256) cd s = .pure z t) :
    z.val = x.val + y.val ∧ s = t := by
  change ((if (x.val + y.val) % W < x.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wadd x.val y.val))) : Tx U256) cd s = _ at h
  rw [Link.packAdd] at h
  have hx : x.val < W := x.bound
  have hy : y.val < W := y.bound
  split at h
  · cases h
  · injection h with e same
    subst e
    refine ⟨?_,same⟩
    change (x.val + y.val) % W = _
    by_cases fit : x.val + y.val < W
    · exact Nat.mod_eq_of_lt fit
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fit),Nat.mod_eq_of_lt (by omega)] at *
      omega

/-- The creation frame returns the proved runtime with the two words after
    it, and sets the two fields it names in a word that held others. -/
theorem runtime_create (cd : TxCall) (s : Own) (admin owner : Address) (cap : U256) (paused : Bool)
    (rest : List Nat) (free : callValue cd.toCall = 0) (live : cd.static = false) :
    let args := wordsBytes [admin.val, owner.val, cap.val, boolWord paused] ++ rest
    let out := create Verified.code args cd s
    Runs cd s (Created.code ++ (Verified.code ++ args)) out ∧
    ∃ t, returnedBytes out = some (Verified.code ++ wordsBytes [admin.val, cap.val],t) ∧
      first t = ((first s).set 0 owner.val).set 1 (boolWord paused) ∧
      ∀ q, q ≠ 0 → t.slot q = s.slot q := by
  dsimp only
  refine ⟨Created.bytecode _ cd s,?_⟩
  have value (k : Nat → External.Entry) : (Core.callValue >>= k) cd s = k (callValue cd.toCall) cd s := by
    unfold Core.callValue; rfl
  have a (i : Nat) (h : i < 4) := wordAt_words rest [admin.val, owner.val, cap.val, boolWord paused] i h
  have a0 : wordAt _ 0 = admin.val := (a 0 (by decide)).trans (Nat.mod_eq_of_lt (Nat.lt_trans admin.bound (by decide)))
  have a1 : wordAt _ 1 = owner.val := (a 1 (by decide)).trans (Nat.mod_eq_of_lt (Nat.lt_trans owner.bound (by decide)))
  have a2 : wordAt _ 2 = cap.val := (a 2 (by decide)).trans (Nat.mod_eq_of_lt cap.bound)
  have a3 : wordAt _ 3 = boolWord paused := (a 3 (by decide)).trans (Nat.mod_eq_of_lt (Nat.lt_trans (bool_lt paused) (by decide)))
  obtain ⟨u,hu⟩ : ∃ u, Vault.owner.set owner cd s = .pure () u := ⟨_,set_ok live _ _ _⟩
  obtain ⟨t,ht⟩ : ∃ t, Vault.paused.set paused cd u = .pure () t := ⟨_,set_ok live _ _ _⟩
  have flag : boolWord paused ≤ 1 := by cases paused <;> decide
  have back : decide (boolWord paused = 1) = paused := by cases paused <;> decide
  have la : admin.val ≤ 2^160-1 := Nat.le_of_lt_succ admin.bound
  have lo : owner.val ≤ 2^160-1 := Nat.le_of_lt_succ owner.bound
  have eq : create Verified.code (wordsBytes [admin.val, owner.val, cap.val, boolWord paused] ++ rest) cd s =
      deploy Verified.code [admin.val,cap.val] cd t := by
    simp only [create,Constructor.unpaid,value,free,decide_true,Tx.bind_apply,req_apply,ite_true,Run.bind,
      Constructor.addr,Constructor.word,Constructor.flag,codeArg,a0,a1,a2,a3,la,lo,flag,back,addr_eq,
      construct,hu,ht,Tx.pure_apply,Config.words]
  refine ⟨t,?_,?_,fun q ne => ((paused_set ht).2 q ne).trans ((owner_set hu).2 q ne)⟩
  · rw [eq]
    exact returned_deploy Verified.codeBytes _ _ _
  · rw [(paused_set ht).1,(owner_set hu).1]

/-- An account whose code is what the constructor returned. -/
def Deployed (cd : TxCall) (admin : Address) (cap : U256) : Prop :=
  cd.chain.codeAt (cd.self % 2^160) = Verified.code ++ wordsBytes [admin.val, cap.val]

private theorem admin_apply {cd : TxCall} {admin : Address} {cap : U256} (own : Deployed cd admin cap)
    (s : Own) : Config.admin.toTx cd s = .pure admin s := by
  have w := immutable_word (n := 2) (i := 0) rfl own (Nat.zero_lt_succ 1)
  change RunWith.pure (Address.ofWord (wordAt (ownData 2 cd) 0)) s = _
  rw [w]
  change RunWith.pure (Address.ofWord (admin.val % W)) s = _
  rw [Nat.mod_eq_of_lt (Nat.lt_trans admin.bound (by decide)),addr_eq]

private theorem cap_apply {cd : TxCall} {admin : Address} {cap : U256} (own : Deployed cd admin cap)
    (s : Own) : Config.cap.toTx cd s = .pure cap s := by
  have w := immutable_word (n := 2) (i := 1) rfl own (Nat.lt_succ_self 1)
  change RunWith.pure (⟨wordAt (ownData 2 cd) 1,_⟩ : U256) s = _
  have e : wordAt (ownData 2 cd) 1 = cap.val := w.trans (Nat.mod_eq_of_lt cap.bound)
  cases cap
  simp only [e]

private theorem onlyAdmin_apply {cd : TxCall} {admin : Address} {cap : U256}
    (own : Deployed cd admin cap) (s : Own) :
    onlyAdmin cd s = if cd.sender = admin.val then .pure cd.sender s else .reverts [] := by
  simp only [onlyAdmin,View.lift_eq,Tx.bind_apply,caller,Run.bind,admin_apply own,req_apply,
    decide_eq_true_eq]
  split <;> rfl

structure FeeCall (cd : TxCall) : Prop where
  selector : wshr 224 (cd.toCall 0) = 0x69fe0e2d
  free : callValue cd.toCall = 0
  size : 36 ≤ dataSize cd.toCall
  live : cd.static = false

private theorem fee_dispatched (cd : TxCall) (s : Own) (h : FeeCall cd) :
    dispatch cd s = setFee (Word256.read cd.toCall 4) cd s := by
  have hit := ABI.paid_hit (α := External.Entry) (.error []) (cd := cd.toCall)
    dispatch.distinct (show dispatch.methods[5] ∈ dispatch.methods from List.getElem_mem _)
    h.selector (.inr h.free) h.size (by change ∀ b ∈ ([] : List Nat), b = 0; simp)
  unfold dispatch External.dispatch
  rw [hit]
  rfl

/-- The admin the constructor fixed changes the fee and nothing beside it. -/
theorem runtime_setFee (cd : TxCall) (s : Own) (admin : Address) (cap : U256) (h : FeeCall cd)
    (own : Deployed cd admin cap) (who : cd.sender = admin.val) (fits : cd.toCall 4 < 2^16) :
    ∃ t, Runs cd s (Verified.code ++ wordsBytes [admin.val,cap.val]) (.pure [1] t) ∧
      first t = (first s).set 2 (cd.toCall 4) ∧ (∀ q, q ≠ 0 → t.slot q = s.slot q) ∧
      t.logs = s.logs ++ [⟨[FeeSet.topic, admin.val], bytesOf 32 (cd.toCall 4)⟩] := by
  have r := Verified.bytecode _ rfl cd s own
  obtain ⟨u,hu⟩ : ∃ u, Vault.fee.set (Word256.read cd.toCall 4) cd s = .pure () u :=
    ⟨_,fit_ok h.live (Nat.le_of_lt_succ fits) _ _ _⟩
  have logs : u.logs = s.logs := by rw [(fitted hu).2]; rfl
  obtain ⟨_,same,other⟩ := fee_set hu
  have sent : (Address.ofWord cd.sender).val = admin.val := (addr_val (sender_lt cd)).trans who
  have eq : dispatch cd s = .pure [1] (u.emit ⟨[FeeSet.topic, admin.val], bytesOf 32 (cd.toCall 4)⟩) := by
    rw [fee_dispatched cd s h]
    simp only [setFee,Tx.bind_apply,onlyAdmin_apply own,who,ite_true,Run.bind,hu,FeeSet.emit,logWords,
      wordsBytes,List.append_nil,Tx.emit,write,h.live,Bool.false_eq_true,ite_false,Tx.pure_apply]
    rw [← who,addr_val (sender_lt cd)]
    rfl
  rw [eq] at r
  exact ⟨_,r,same,other,congrArg (· ++ _) logs⟩

/-- Anybody else is refused, whatever the storage holds. -/
theorem runtime_refused (cd : TxCall) (s : Own) (admin : Address) (cap : U256) (h : FeeCall cd)
    (own : Deployed cd admin cap) (who : cd.sender ≠ admin.val) :
    Runs cd s (Verified.code ++ wordsBytes [admin.val,cap.val]) (.reverts []) := by
  have r := Verified.bytecode _ rfl cd s own
  rw [fee_dispatched cd s h] at r
  simpa only [setFee,Tx.bind_apply,onlyAdmin_apply own,who,ite_false,Run.bind] using r

/-- A deposit writes the last field of slot 0 and both halves of slot 2. The
    first three fields of slot 0 stay, and the total is within the cap. -/
theorem deposit_result {cd : TxCall} {s t : Own} {a b total : U256} {admin : Address} {cap : U256}
    (own : Deployed cd admin cap) (h : deposit a b cd s = .pure total t) :
    first t = (first s).set 3 (Vault.nonce.of (s.slot 0 % W) + 1) ∧ third t = [a.val,b.val] ∧
    t.slot 1 = total.val ∧ total.val ≤ cap.val ∧ total.val = s.slot 1 % W + a.val + b.val ∧
    ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → t.slot q = s.slot q := by
  unfold deposit at h
  obtain ⟨_,_,r,h1⟩ := ran h; cases r
  obtain ⟨_,_,r,h2⟩ := ran h1; obtain ⟨_,rfl⟩ := required r
  obtain ⟨nonce,_,r,h3⟩ := ran h2; cases r
  obtain ⟨next,_,r,h4⟩ := ran h3; obtain ⟨step,rfl⟩ := added r
  obtain ⟨_,s1,r1,h5⟩ := ran h4
  obtain ⟨_,s2,r2,h6⟩ := ran h5
  obtain ⟨_,s3,r3,h7⟩ := ran h6
  obtain ⟨old,_,r,h8⟩ := ran h7; cases r
  obtain ⟨part,_,r,h9⟩ := ran h8; obtain ⟨sum,rfl⟩ := added r
  obtain ⟨total',_,r,h10⟩ := ran h9; obtain ⟨sum',rfl⟩ := added r
  obtain ⟨_,_,r,h11⟩ := ran h10
  rw [View.lift_eq,cap_apply own] at r; cases r
  obtain ⟨_,_,r,h12⟩ := ran h11; obtain ⟨le,rfl⟩ := required r
  obtain ⟨_,s4,r4,h13⟩ := ran h12; cases h13
  obtain ⟨_,a1,b1⟩ := nonce_set r1
  obtain ⟨_,a2,b2⟩ := low_set r2
  obtain ⟨_,a3,b3⟩ := high_set r3
  have e := stored r4
  have b4 : ∀ q, q ≠ 1 → t.slot q = s3.slot q := Only.other e
  clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have f4 : first t = first s3 := by unfold first; rw [b4 0 (by decide)]
  have f3 : first s3 = first s1 := by unfold first; rw [b3 0 (by decide),b2 0 (by decide)]
  have t4 : third t = third s3 := by unfold third; rw [b4 2 (by decide)]
  refine ⟨?_,?_,?_,of_decide_eq_true le,?_,?_⟩
  · rw [f4,f3,a1,step]; rfl
  · rw [t4,a3,a2]; rfl
  · rw [e,put_slot]
  · rw [sum',sum]
    change s3.slot 1 % W + _ + _ = _
    rw [b3 1 (by decide),b2 1 (by decide),b1 1 (by decide)]
  · intro q n0 n1 n2
    rw [b4 q n1,b3 q n2,b2 q n2,b1 q n0]

/-- info: 'VaultSpec.deposit_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deposit_result

/-- info: 'VaultSpec.runtime_create' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_create

/-- info: 'VaultSpec.runtime_setFee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_setFee

/-- info: 'VaultSpec.runtime_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms runtime_refused

end VaultSpec
