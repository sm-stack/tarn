/- Transport the checked ERC-20 constructor, dispatch and TokenSpec results
   to Fusaka frames. The transaction around the creation message and the
   order of later calls remain external. -/
import Bridge.Create
import Spec

namespace Osaka.Tx.Token
open Tarn hiding dispatch
open Tarn.Tx TokenSpec
open EthLib.Execution.Evm (Substate)
open EthLib.Execution.State (TransactionState)

open Tarn.Tx.DAG

private theorem closed_deploy (image ws : List Nat) (cd : TxCall) (s : Own) :
    Closed (deploy image ws cd s) := by
  unfold deploy output
  split <;> trivial

private theorem closed_iterate {turn : Nat → List Nat → (List Nat → Own → Run) → Own → Run}
    {fin : List Nat → Own → Run} (n : Nat)
    (body : ∀ m ys k s, (∀ xs s, Closed (k xs s)) → Closed (turn m ys k s))
    (rest : ∀ xs s, Closed (fin xs s)) : ∀ r xs s, Closed (iterate turn fin n r xs s)
  | 0, xs, s => rest xs s
  | r+1, _, _ => body _ _ _ _ (closed_iterate n body rest r)

-- Every terminal Flow exit is local. Induct also over branch continuations
-- so this argument is independent of selector order and return width.
private theorem closed_eval (v : Tarn.Kernel.Env → Nat → Nat) (cd : TxCall)
    (ex : Extra) (p : Flow) (k : Tail) (hk : ∀ e s, Closed (k e s)) (e : Tarn.Kernel.Env) (s : Own) :
    Closed (p.eval v cd ex k e s) := by
  induction p generalizing ex k e s with
  | branch _ _ _ _ y n rest =>
    simp only [Flow.eval]
    split
    · exact n ex _ (rest ex k hk) _ _
    · exact y ex _ (rest ex k hk) _ _
  | choose _ _ _ y n =>
    simp only [Flow.eval]
    split
    · exact n ex k hk _ _
    · exact y ex k hk _ _
  | pass => exact hk e s
  | read _ _ _ ih | arg _ _ _ ih | method _ ih =>
    simp only [Flow.eval]
    exact ih ex k hk _ _
  | write _ _ _ _ ih | log _ _ _ ih | require _ _ _ ih =>
    simp only [Flow.eval]
    split <;> first | exact ih ex k hk _ _ | trivial
  | revert | finish | buffer => trivial
  | deploy => simp only [Flow.eval]; exact closed_deploy _ _ _ _
  | recover _ _ _ ih =>
    simp only [Flow.eval,recovered]
    split
    · trivial
    · exact ih _ k hk _ _
  | loop h _ _ body rest =>
    simp only [Flow.eval,Head.eval]
    exact closed_iterate _ (fun _ _ _ _ hk => body ex _ (fun _ _ => hk _ _) _ _)
      (fun _ _ => rest ex k hk _ _) _ _ _
  | next => exact hk _ _

private theorem entry_closed (a : DAG.Entry) (image args : List Nat) {f : External.Entry}
    (h : f = a.runWith image args) (cd : TxCall) (s : Own) : Closed (f cd s) := by
  subst f
  exact closed_eval (DAG.value a.nodes cd) cd _ a.body
    (fun _ _ => .halts) (fun _ _ => trivial) Tarn.Kernel.noEnv s

theorem dispatch_closed (cd : TxCall) (s : Own) : Closed (_root_.dispatch cd s) :=
  entry_closed _root_.dispatch.read [] [] _root_.dispatch.stdCore cd s

theorem create_closed (image args : List Nat) (cd : TxCall) (s : Own) :
    Closed (create image args cd s) :=
  entry_closed create.read image args (create.stdCore image args) cd s

-- Execution retains Matching as a hypothesis. The scan establishes opcode
-- coverage, independent of the frame's chain services or gas funding.
variable {cd : TxCall} {s : Own} {msg : Msg} {t : TransactionState} {u : Substate}
  {g : Nat} {z : Frame}

theorem runtime (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  runs_refines_ethlib_fusaka ex (Verified.bytecode cd s) (dispatch_closed cd s) paid

theorem successful_runtime (ex : Execution cd s Verified.code msg t u g z false)
    (guarded : Discipline (start msg t u g) z) (success : z.error = none) :
    Agree (start msg t u g) z (_root_.dispatch cd s) :=
  no_oog_forgery_under_arbitrary_gas ex (Verified.bytecode cd s) (dispatch_closed cd s) guarded success

theorem initialization (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) (h : InitCall cd) (live : cd.static = false)
    (zero : ∀ k, s.slot k = 0) (sep : Ledger.initialized ≠ key cd (cd.toCall 4)) :
    let postInit := initialized cd s
    Agree (start msg t u g) z (.pure [1] postInit) ∧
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
    Agree (start msg t u g) z (.pure [1] (post cd s)) ∧ Conserved cd s (post cd s) := by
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
    Agree (start msg t u g) z (.pure [1] (approved cd s)) ∧
    (approved cd s).slot k = cd.toCall 36 ∧
    (approved cd s).logs = s.logs ++ [⟨[Approval.topic,cd.sender,cd.toCall 4],bytesOf 32 (cd.toCall 36)⟩] ∧
    ∀ q, q ≠ k → (approved cd s).slot q = s.slot q := by
  obtain ⟨run,effects⟩ := runtime_approve cd s sel ok
  exact ⟨runs_refines_ethlib_fusaka ex run trivial paid,effects⟩

theorem transferFrom_result (ex : Execution cd s Verified.code msg t u g z true)
    (paid : Funded (start msg t u g) z) (h : SpendCall cd)
    (safe : SpendSeparation cd) (ok : CanSpend cd s) :
    Agree (start msg t u g) z (.pure [1] (spent cd s)) ∧ SpendEffects cd s (spent cd s) ∧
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

-- Matching (in Execution), Separation and Enabled remain hypotheses.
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
  obtain ⟨⟨result,w,_⟩,sum,supply,_⟩ := conservation ex paid sel free ok different safe
  change World msg.currentTarget _ _ _ at w
  refine ⟨result.error,result.output,?_,?_⟩
  · rw [read_key w,read_key w,read_key ex.world,read_key ex.world]
    exact sum
  · unfold storage
    rw [← w.slot,← ex.world.slot]
    exact congrArg (· % W) supply

open EthLib.Execution.Evm in
/-- A creation message with the init code, the runtime and the encoded owner
    and amount after it. If it succeeds, the account has the proved runtime,
    the owner holds the whole supply, the flag is set and every other slot is
    zero, whatever the storage was before. -/
theorem creation {p : TransactionState} {final : Frame} {held} {owner : Address} {amount : U256}
    {rest : List Nat} (value : msg.value = 0) (ordinary : precompileAddress .fusaka msg = none)
    (run : processCreateMessage .fusaka msg t u = .ok ⟨final,held⟩) (ok : final.error = none)
    (prep : prepareCreation .fusaka t msg.currentTarget = .ok p)
    (ex : Execution cd s (Created.code ++ (Verified.code ++ (wordsBytes [owner.val,amount.val] ++ rest)))
      msg p u msg.gas z false)
    (guarded : Discipline (start msg p u msg.gas) z)
    (free : callValue cd.toCall = 0) (live : cd.static = false)
    (sep : Ledger.initialized ≠ key cd owner.val)
    (real : EthLib.Cryptography.Hash.Keccak.keccak256 z.output ≠ EthLib.Execution.State.EMPTY_CODE_HASH) :
    let a := msg.currentTarget
    ∃ code, bytes code = Verified.code ∧ codeOf final.state a = .ok code ∧
      storage final.state a Ledger.initialized = 1 ∧
      storage final.state a Ledger.totalSupply = amount.val ∧
      storage final.state a (key cd owner.val) = amount.val ∧
      ∀ k : EthLib.Base.U256, k.toNat ≠ Ledger.initialized → k.toNat ≠ Ledger.totalSupply →
        k.toNat ≠ key cd owner.val → storage final.state a k.toNat = 0 := by
  obtain ⟨model,ret,flag,supply,mint,_,other⟩ := runtime_create cd s owner amount rest free live sep
  have agree := no_oog_forgery_under_arbitrary_gas ex model (create_closed _ _ cd s) guarded
    (creation_ran value ordinary run ok prep ex.eth)
  obtain ⟨code,same,installed,w⟩ := creation_installs value ordinary run ok prep ex.eth agree ret real
  have at_ (k : Nat) (lt : k < 2^256) : storage final.state msg.currentTarget k =
      (minted cd s owner.val amount.val).slot k % W := by
    have eq := w.slot (BitVec.ofNat 256 k)
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at eq
    exact eq.symm
  refine ⟨code,same,installed,?_,?_,?_,fun k ha hb hc => ?_⟩
  · rw [at_ _ (by decide),flag]; rfl
  · rw [at_ _ (by decide),supply]; exact Nat.mod_eq_of_lt amount.bound
  · rw [at_ _ (show key cd owner.val < 2^256 from Nat.mod_lt _ (by decide : 0 < W)),mint]; exact Nat.mod_eq_of_lt amount.bound
  · rw [at_ _ k.isLt,other _ ha hb hc,ex.world.slot k,prepared_storage prep]; rfl

end Osaka.Tx.Token
