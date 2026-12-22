/- What `deploy` returns and writes, given what the chain answers to the
   creation, and that `collect` only ever reaches the caller's own deposit
   address. That the answer is the address of EIP-1014 and that a wallet is
   there is what `bridges/ethlib` proves of EthLib. -/
import Factory
import Tarn.Tx.Cases

set_option maxRecDepth 16000

namespace Factory
open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.External

/-- What `deploy` and `spawn` run: the wallet's initcode and its owner. -/
def initOf (owner : Nat) : List Nat := embed Wallet.initcode [owner]

/-- `P value salt init addr` is known of each address that CREATE2 answers. -/
def Gives (P : Nat → Nat → List Nat → Nat → Prop) : Allowed
  | .create value (some salt) init, _, .ok addr _ _ => P value salt init addr
  | _, _, _ => True

/-- The slot of an account's owner. -/
def ownerKey (cd : TxCall) (wallet : Nat) : Nat := hashPair cd wallet 1

/-- `deploy salt owner` returned `out` and left `t`. -/
structure Deploys (cd : TxCall) (P : Nat → Nat → List Nat → Nat → Prop) (salt : U256) (owner : Address)
    (out : List Nat) (t : Own) : Prop where
  other : owner.val ≠ cd.self % 2^160
  made : ∃ a, P 0 salt.val (initOf owner.val) a ∧ out = [a % 2^160] ∧ a % 2^160 ≠ 0 ∧
    t.slot (ownerKey cd (a % 2^160)) = owner.val ∧
    ∃ logs before after, t.logs = logs ++
      [⟨[Deployed.topic,a % 2^160,owner.val],wordsBytes [before,after,cd.blockCtx.blobhash 0 % W]⟩]

private theorem add_apply (a b : U256) (cd : TxCall) (s : Own) :
    (a + b : Tx U256) cd s = if a.val ≤ wadd a.val b.val then .pure (Link.credit a b) s
      else .reverts (Surface.panicPayload 17) := by
  change ((if wadd a.val b.val < a.val then throw (Surface.panicPayload 17) else
    pure (Surface.Checked.Operand.pack (wadd a.val b.val))) : Tx U256) cd s = _
  rw [Link.packAdd]
  by_cases h : a.val ≤ wadd a.val b.val
  · rw [ite_eq_right (Nat.not_lt.mpr h),ite_eq_left h]; rfl
  · rw [ite_eq_left (Nat.lt_of_not_le h),ite_eq_right h]; rfl

private theorem write_apply (f : Own → Own) (cd : TxCall) (s : Own) :
    Tx.write f cd s = if cd.static then .halts else .pure () (f s) := rfl

private theorem addr_val {n : Nat} (h : n < 2^160) : (Address.ofWord n).val = n :=
  and_mask 160 _ h

private theorem weq_zero {a b : Nat} : weq a b = 0 ↔ a ≠ b := by
  unfold weq; split <;> simp_all

/-- `record` ends with the owner in its slot, or the frame fails. -/
private theorem record_wp {allowed : Allowed} {post : Resolved → Prop} (a : Nat) (owner : Address)
    (k : Tx (List Nat)) (cd : TxCall) (s : Own) (low : a < 2^160) (live : cd.static = false)
    (fails : ∀ bs, post (.reverts bs))
    (h : ∀ t : Own, t.slot (ownerKey cd a) = owner.val → Run.wp allowed (k cd t) post) :
    Run.wp allowed ((record (Address.ofWord a) owner >>= fun _ => k) cd s) post := by
  have write (f : Own → Own) (s : Own) : Tx.write f cd s = .pure () (f s) := by rw [write_apply,live]; rfl
  have get : Book.count.get.toTx cd s = .pure (Word256.ofNat (s.slot 0)) s := rfl
  unfold record
  simp only [Tx.bind_apply,View.lift_eq,get,Run.bind,add_apply]
  split
  case isFalse => exact fails _
  have set0 (v : U256) (s : Own) : Book.count.set v cd s = Tx.write (·.sstore 0 v.val) cd s := rfl
  have set1 (s : Own) : Book.owners.set (Address.ofWord a) owner cd s =
      Tx.write (·.sstore (ownerKey cd a) owner.val) cd s := by
    unfold Book.owners.set
    rw [addr_val low]; rfl
  simp only [Tx.bind_apply,Run.bind,set0,set1,write]
  exact h _ (by simp only [Own.sstore,Own.slot,put,ite_true])

theorem deploy_made (P : Nat → Nat → List Nat → Nat → Prop) (cd : TxCall) (s : Own) (salt : U256) (owner : Address) :
    Run.wp (Gives P) (deploy salt owner cd s) fun
      | .returns out t => Deploys cd P salt owner out t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  unfold deploy
  rw [Tx.bind_apply]
  change Run.wp _ (Run.bind (.pure (cd.self % 2^160) s) _) _
  simp only [Run.bind,Tx.bind_apply,req_apply]
  split
  case isFalse => trivial
  rename_i apart
  have apart : owner.val ≠ cd.self % 2^160 := weq_zero.mp (by simpa using apart)
  simp only [Run.bind]
  intro before _
  simp only [Run.bind,Tx.bind_apply,Tx.create]
  by_cases halts : (cd.static || decide (49152 < (embed Wallet.initcode [owner.val]).length)) = true
  · rw [ite_eq_left halts]; trivial
  rw [ite_eq_right halts]
  have live : cd.static = false := by
    cases h : cd.static
    · rfl
    · rw [h] at halts; exact absurd rfl halts
  intro ans given
  cases ans with
  | failed d => trivial
  | ok a st added =>
    have known : P 0 salt.val (initOf owner.val) a := given
    simp only [Run.bind,Tx.bind_apply,installed]
    split
    · trivial
    rename_i some
    change Run.wp _ (.ask .gas _ _) _
    intro after _
    simp only [Run.bind,Tx.bind_apply,Tx.blobhash,View.toTx,View.blobhash]
    refine record_wp _ owner _ cd _ (Nat.mod_lt _ (by decide)) live (fun _ => trivial) fun t slot => ?_
    simp only [Tx.bind_apply,logWords,Tx.emit,write_apply,live,Bool.false_eq_true,ite_false,Run.bind]
    exact ⟨apart,a,known,rfl,some,slot,t.logs,_,_,rfl⟩

/-- The salt that `collect` derives. No other caller has it, as far as the
    hash is injective. -/
def depositSalt (cd : TxCall) (salt : U256) : Nat :=
  keccakOf cd.toCall [(cd.sender,0,32),(salt.val,0,32)]

/-- What `collect` asks: it makes a wallet of the factory's own at the
    caller's salt, reads a balance and sends a call without value that names
    the heir. -/
def Collects (cd : TxCall) (salt : U256) (heir : Address) : Question → Own → Prop
  | .create value at_ init, _ => value = 0 ∧ at_ = some (depositSalt cd salt) ∧ init = initOf (cd.self % 2^160)
  | .call _ value _ args, _ => value = 0 ∧ args = callData close_ [heir.val]
  | .balance _, _ => True
  | _, _ => False

/-- It asks nothing else, whatever is answered. -/
theorem collect_own (cd : TxCall) (s : Own) (salt : U256) (heir : Address) :
    Run.allAsks (Collects cd salt heir) (collect salt heir cd s) := by
  unfold collect
  have hash (k : Nat → Tx (List Nat)) (s : Own) :
      (Core.hashPacked [(cd.sender,0,32),(salt.val,0,32)] >>= k) cd s = k (depositSalt cd salt) cd s := by
    unfold Core.hashPacked; rfl
  rw [Tx.bind_apply]
  change Run.allAsks _ (Run.bind (.pure cd.sender s) _)
  simp only [Run.bind]
  rw [Tx.bind_apply]
  change Run.allAsks _ (Run.bind (.pure (cd.self % 2^160) s) _)
  simp only [Run.bind,hash]
  rw [Tx.bind_apply]
  unfold Tx.create
  split
  · trivial
  refine ⟨⟨rfl,rfl,rfl⟩,fun ans => ?_⟩
  have rest (a : Nat) (d : List Nat) (t : Own) : Run.allAsks (Collects cd salt heir) ((installed (a,d) >>= fun a => Tx.balance a >>= fun amount =>
      Tx.call a 0 (W-1) (callData close_ [heir.val]) >>= fun q => succeed q >>= fun _ => (pure [amount] : Tx (List Nat))) cd t) := by
    rw [Tx.bind_apply]
    unfold installed
    split
    · trivial
    refine ⟨trivial,fun n => ?_⟩
    change Run.allAsks _ (Run.bind (Tx.call _ _ _ _ cd t) _)
    unfold Tx.call
    split
    · trivial
    refine ⟨⟨rfl,rfl⟩,fun r => ?_⟩
    cases r <;> trivial
  cases ans with
  | failed d => exact rest 0 d s
  | ok a st added => exact rest _ [] _

/-- A call of `deploy(uint256,address)` as Solidity's encoder makes it.
    Trailing bytes are allowed. -/
structure DeployCall (cd : TxCall) : Prop where
  selector : wshr 224 (cd.toCall 0) = 0xdf02995d
  free : callValue cd.toCall = 0
  size : 68 ≤ dataSize cd.toCall
  owner : cd.toCall 36 < 2^160

theorem deploy_dispatched (cd : TxCall) (s : Own) (h : DeployCall cd) :
    dispatch cd s = deploy (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) cd s := by
  have hit := ABI.paid_hit (α := External.Entry) (.error []) (cd := cd.toCall)
    dispatch.distinct (show dispatch.methods[0] ∈ dispatch.methods from List.getElem_mem _)
    h.selector (.inr h.free) h.size (by change ∀ b ∈ ([] : List Nat), b = 0; simp)
  unfold dispatch External.dispatch
  rw [hit]
  change run ((Prelude.checkedAddress (cd.toCall 36)).bind fun x =>
    .ok (deploy (Word256.read cd.toCall 4) (Address.ofWord x))) cd s = _
  have low : cd.toCall 36 < 1 <<< 160 := h.owner
  have one : wlt (cd.toCall 36) (1 <<< 160) = 1 := ite_eq_left low
  simp only [Prelude.checkedAddress,Prelude.checkedWord,one,Nat.succ_ne_zero,ite_false]
  rfl

/-- `deploy_made` for the entry. -/
theorem deploy_entry (P : Nat → Nat → List Nat → Nat → Prop) (cd : TxCall) (s : Own) (h : DeployCall cd) :
    Run.wp (Gives P) (dispatch cd s) fun
      | .returns out t => Deploys cd P (Word256.read cd.toCall 4) (Address.ofWord (cd.toCall 36)) out t
      | .raw .. | .destroys .. => False
      | .reverts _ | .halts => True := by
  rw [deploy_dispatched cd s h]
  exact deploy_made P cd s _ _

/-- info: 'Factory.deploy_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deploy_entry

/-- info: 'Factory.collect_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms collect_own

end Factory
