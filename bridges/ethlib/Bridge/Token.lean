/- Transport the checked ERC-20 dispatch and TokenSpec results to Fusaka
   frames. Deployment and ordering of calls remain external. -/
import Bridge.StateRun
import Spec

namespace Osaka.Tx.Token
open Tarn hiding dispatch
open Tarn.TxProto TokenSpec
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

private def terminal {α : Type} : RunWith α → Prop
  | .calls .. | .asks .. => False
  | _ => True

private def LocalTx {α : Type} (x : TxProto.Tx α) := ∀ cd s, terminal (x cd s)

private theorem bind_local {α β : Type} {x : TxProto.Tx α} {k : α → TxProto.Tx β}
    (hx : LocalTx x) (hk : ∀ a, LocalTx (k a)) : LocalTx (x >>= k) := by
  intro cd s
  rw [Tx.bind_apply]
  specialize hx cd s
  cases he : x cd s <;> rw [he] at hx <;> first | exact hk _ _ _ | trivial | cases hx

private theorem req_local (b : Bool) : LocalTx (Core.req b []) := by
  intro cd s; rw [req_apply]; split <;> trivial

private theorem write_local (f : Own → Own) : LocalTx (TxProto.write f) := by
  intro cd s; unfold TxProto.write; split <;> trivial

private theorem sub_local (a b : U256) : LocalTx (a - b) := by
  change LocalTx (Surface.Checked.sub a b)
  unfold Surface.Checked.sub
  split <;> intro cd s <;> trivial

private theorem add_local (a b : U256) : LocalTx (a + b) := by
  change LocalTx (Surface.Checked.add a b)
  unfold Surface.Checked.add
  dsimp only
  split <;> intro cd s <;> trivial

set_option maxHeartbeats 1200000 in
theorem dispatch_closed (cd : TxCall) (s : Own) : Closed (_root_.dispatch cd s) := by
  have total : LocalTx _root_.dispatch := by
    unfold _root_.dispatch initToken totalSupply balanceOf allowance transfer approve transferFrom
      moveTokens Transfer Approval logWord sstore TxProto.emit Core.callSize Core.callValue Core.callWord
    repeat' first
      | (apply bind_local; rotate_left; intro; rotate_right)
      | apply req_local
      | apply write_local
      | apply add_local
      | apply sub_local
      | (intro c t; trivial)
      | split
  have h := total cd s
  cases he : _root_.dispatch cd s <;> rw [he] at h <;> exact h

variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

theorem runtime (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) :
    Agree msg.currentTarget z (_root_.dispatch cd s) :=
  runs_refines_ethlib_fusaka ex (Verified.bytecode cd s) (dispatch_closed cd s) paid

theorem successful_runtime (ex : Execution cd s Verified.code msg t u g z false)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree msg.currentTarget z (_root_.dispatch cd s) :=
  no_oog_forgery_under_arbitrary_gas ex (Verified.bytecode cd s) (dispatch_closed cd s) guarded success

theorem initialization (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) (h : InitCall cd) (live : cd.static = false)
    (zero : ∀ k, s.slot k = 0) (sep : Ledger.initialized ≠ key cd (cd.toCall 4)) :
    let postInit := initialized cd s
    Agree msg.currentTarget z (.pure [1] postInit) ∧
    postInit.slot Ledger.initialized = 1 ∧ postInit.slot Ledger.totalSupply = cd.toCall 36 ∧
    postInit.slot (key cd (cd.toCall 4)) = cd.toCall 36 ∧
    postInit.logs = s.logs ++ [⟨[Transfer.topic,0,cd.toCall 4],bytesOf 32 (cd.toCall 36)⟩] ∧
    ∀ q, q ≠ Ledger.initialized → q ≠ Ledger.totalSupply → q ≠ key cd (cd.toCall 4) →
      postInit.slot q = 0 := by
  obtain ⟨run,flag,supply,mint,event,other⟩ := runtime_initialize cd s h live (by rw [zero]; rfl) sep
  exact ⟨runs_refines_ethlib_fusaka ex run trivial paid,flag,supply,mint,event,
    fun q a b c => (other q a b c).trans (zero q)⟩

theorem conservation (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z)
    (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb) (free : callValue cd.toCall = 0)
    (ok : Enabled cd s) (different : cd.sender ≠ cd.toCall 4) (safe : Separation cd) :
    Agree msg.currentTarget z (.pure [1] (post cd s)) ∧ Conserved cd s (post cd s) := by
  obtain ⟨run,kept⟩ := runtime_conservation cd s sel free ok different safe
  exact ⟨runs_refines_ethlib_fusaka ex run trivial paid,kept⟩

theorem reinitialization (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) (h : InitCall cd)
    (used : s.slot Ledger.initialized = 1) (parent : Frame) :
    SameOutcome (.reverts []) z ∧ NoCommit t parent z := by
  have run := (runtime_reinitialize cd s h used).1
  have revert : SameOutcome (.reverts []) z := runs_refines_ethlib_fusaka ex run trivial paid
  exact ⟨revert,rollback parent t (by rw [revert.error]; simp [failure])⟩

theorem approval (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z)
    (sel : wshr 224 (cd.toCall 0) = 0x095ea7b3) (ok : CanApprove cd) :
    let k := limitKey cd cd.sender (cd.toCall 4)
    Agree msg.currentTarget z (.pure [1] (approved cd s)) ∧
    (approved cd s).slot k = cd.toCall 36 ∧
    (approved cd s).logs = s.logs ++ [⟨[Approval.topic,cd.sender,cd.toCall 4],bytesOf 32 (cd.toCall 36)⟩] ∧
    ∀ q, q ≠ k → (approved cd s).slot q = s.slot q := by
  obtain ⟨run,effects⟩ := runtime_approve cd s sel ok
  exact ⟨runs_refines_ethlib_fusaka ex run trivial paid,effects⟩

theorem transferFrom_result (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) (h : SpendCall cd)
    (safe : SpendSeparation cd) (ok : CanSpend cd s) :
    Agree msg.currentTarget z (.pure [1] (spent cd s)) ∧ SpendEffects cd s (spent cd s) ∧
    (spent cd s).slot (spendKey cd) =
      if limit cd s = W - 1 then s.slot (spendKey cd) else limit cd s - cd.toCall 68 := by
  split
  · rename_i inf
    obtain ⟨run,effects⟩ := runtime_transferFrom_infinite cd s h safe ok inf
    exact ⟨runs_refines_ethlib_fusaka ex run trivial paid,effects⟩
  · rename_i finite
    obtain ⟨run,effects⟩ := runtime_transferFrom_finite cd s h safe ok finite
    exact ⟨runs_refines_ethlib_fusaka ex run trivial paid,effects⟩

def storage (tx : TransactionState) (a : EthLib.Base.Address) (k : Nat) :=
  (tx.getStorage a (EthLib.Base.U256.toBeBytes (BitVec.ofNat 256 k))).toNat

private theorem read_key {a : EthLib.Base.Address} (w : World a s t u) (owner : Nat) :
    storage t a (key cd owner) = balance cd s owner := by
  have bound : key cd owner < 2^256 := Nat.mod_lt _ (by decide : 0 < W)
  have eq := w.slot (BitVec.ofNat 256 (key cd owner))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at eq
  exact eq.symm

theorem storage_conservation (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z)
    (sel : wshr 224 (cd.toCall 0) = 0xa9059cbb) (free : callValue cd.toCall = 0)
    (ok : Enabled cd s) (different : cd.sender ≠ cd.toCall 4) (safe : Separation cd) :
    let a := msg.currentTarget
    let src := key cd cd.sender
    let dst := key cd (cd.toCall 4)
    z.error = none ∧ bytes z.output = bytesOf 32 1 ∧
    storage z.state a src + storage z.state a dst = storage t a src + storage t a dst ∧
    storage z.state a Ledger.totalSupply = storage t a Ledger.totalSupply := by
  obtain ⟨⟨result,w⟩,sum,supply,_⟩ := conservation ex paid sel free ok different safe
  refine ⟨result.error,result.output,?_,?_⟩
  · rw [read_key w,read_key w,read_key ex.world,read_key ex.world]
    exact sum
  · unfold storage
    rw [← w.slot,← ex.world.slot]
    exact congrArg (· % W) supply

end Osaka.Tx.Token
