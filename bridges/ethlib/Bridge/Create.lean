/- A creation message, from its state before preparation to the account it
   leaves. A constructor theorem states what the init code returns. Here the
   chain wipes the storage, runs it and installs those bytes as the account's
   code. Transaction validation, the choice of the address and the nonce of
   the sender remain outside, and so does a message that brings value. -/
import Bridge.StateRun
import Tarn.Tx.Image

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

variable {cd : TxCall} {s s' : Own} {msg : Message fork} {t p : TransactionState} {u : Substate}
  {z final : Evm fork Meter} {out : Run} {a : Address} {bs : List Nat}

theorem Agree.returned {e : Evm fork Meter} (h : Agree e z out) (ret : returnedBytes out = some (bs,s')) :
    z.error = none ∧ bytes z.output = bs ∧ World e.message.currentTarget s' z.state z.substate ∧
      z.message = e.message := by
  cases out <;> simp only [returnedBytes,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at ret
  all_goals
    obtain ⟨rfl,rfl⟩ := ret
    exact ⟨h.2.1.error,h.2.1.output,h.2.2⟩

/-- An account with code stays where its other fields change. -/
private theorem modified {f : Account → Except StateError Account} {b : Account}
    (h : t.modifyState fork a f = .ok p) (eq : f (t.getAccount a) = .ok b)
    (full : b.nonce ≠ 0 ∨ b.codeHash ≠ EMPTY_CODE_HASH) :
    p = (t.recordAccountRead a).setAccount a (some b) := by
  have same : (t.recordAccountRead a).getAccount a = t.getAccount a := rfl
  simp only [TransactionState.modifyState,same,eq] at h
  change (if (decide (fork ≥ Fork.paris) && ((t.recordAccountRead a).setAccount a (some b)).accountExistsAndIsEmpty a) = true
    then Except.ok _ else Except.ok _) = _ at h
  have alive : ((t.recordAccountRead a).setAccount a (some b)).accountExistsAndIsEmpty a = false := by
    simp only [TransactionState.accountExistsAndIsEmpty,TransactionState.getAccountOptional,
      TransactionState.setAccount,Std.ExtTreeMap.getElem?_insert_self]
    rcases full with h | h <;> simp [h]
  rw [alive,Bool.and_false] at h
  simp only [Bool.false_eq_true,ite_false,Except.ok.injEq] at h
  exact h.symm

/-- Preparation wipes the storage of the new account, whatever was there. -/
theorem prepared_storage (h : prepareCreation fork t a = .ok p) (k : Bytes32) :
    p.getStorage a k = 0 := by
  unfold prepareCreation at h
  simp only [show fork ≥ .spuriousDragon from Late.spuriousDragon,ite_true] at h
  cases hn : ((t.destroyStorage a).markAccountCreated a).incrementNonce fork a with
  | error e => rw [hn] at h; cases h
  | ok q =>
    rw [hn] at h
    cases h
    unfold TransactionState.incrementNonce at hn
    rw [modified hn rfl (.inl (by simp))]
    simp [TransactionState.getStorage,TransactionState.setAccount,TransactionState.recordAccountRead,
      TransactionState.markAccountCreated,TransactionState.destroyStorage,StorageMap.slot]

private theorem written {b : Account} {code : ByteArray} (real : b.codeHash ≠ EMPTY_CODE_HASH)
    (kept : t.codeWrites[b.codeHash]? = some code) :
    codeOf ((t.recordAccountRead a).setAccount a (some b)) a = .ok code := by
  have same : ((t.recordAccountRead a).setAccount a (some b)).getAccount a = b := by
    simp [TransactionState.getAccount,TransactionState.getAccountOptional,TransactionState.setAccount]
  have writes : ((t.recordAccountRead a).setAccount a (some b)).codeWrites = t.codeWrites := rfl
  simp only [codeOf,same,TransactionState.getCode,ite_eq_right real,writes,kept]

/-- Installing code changes neither storage nor balance nor logs. -/
theorem installed {code : ByteArray} (w : World a s t u)
    (real : EthLib.Cryptography.Hash.Keccak.keccak256 code ≠ EMPTY_CODE_HASH)
    (h : t.setCode fork a code = .ok p) : codeOf p a = .ok code ∧ World a s p u := by
  unfold TransactionState.setCode at h
  dsimp only at h
  split at h
  · contradiction
  rw [modified h rfl (.inr real)]
  refine ⟨written real Std.ExtTreeMap.getElem?_insert_self,w.slot,w.temp,?_,w.logs⟩
  · rw [w.balance]
    simp [TransactionState.getAccount,TransactionState.getAccountOptional,
      TransactionState.setAccount,TransactionState.recordAccountRead]

/-- The parts of a creation message that brings no value: preparation, the
    frame of the init code, and the deposit of what it returned. -/
theorem creation_parts {held} (value : msg.value = 0)
    (ordinary : precompileAddress fork msg = none)
    (run : processCreateMessage fork msg t u = .ok ⟨final,held⟩) :
    ∃ p z, prepareCreation fork t msg.currentTarget = .ok p ∧ Executes msg p u msg.gas z ∧
      depositCode fork t (rollbackOnError p z) = .ok final := by
  unfold processCreateMessage at run
  rw [processCreateMessageWith.eq_1] at run
  cases hp : prepareCreation fork t msg.currentTarget with
  | error e => rw [hp] at run; cases run
  | ok p =>
    rw [hp] at run
    simp only [liftExcept,Pure.pure,Except.pure,bindOk] at run
    rw [processMessageWith.eq_1] at run
    simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Pure.pure, Except.pure,
      bindOk, ordinary, startState, Late.merged] at run
    generalize hr : runFrameWith (M := Except EvmError) (fork := fork) (Meter := Meter) _ _ _ _ _ _ _ = result at run
    cases result with
    | error => cases run
    | ok f =>
      refine ⟨p,f.val,rfl,congrArg (Functor.map Subtype.val) hr,?_⟩
      simp only [Functor.map,Except.map,bindOk] at run
      split at run
      · cases run
      · rename_i eq; cases run; exact eq

/-- The converse of `creation_parts`: its three parts make up the message. -/
theorem creation_runs (value : msg.value = 0) (ordinary : precompileAddress fork msg = none)
    (prep : prepareCreation fork t msg.currentTarget = .ok p) (eth : Executes msg p u msg.gas z)
    (deposit : depositCode fork t (rollbackOnError p z) = .ok final) :
    ∃ held, processCreateMessage fork msg t u = .ok ⟨final,held⟩ := by
  unfold processCreateMessage
  rw [processCreateMessageWith.eq_1,prep]
  simp only [liftExcept,Pure.pure,Except.pure,bindOk]
  rw [processMessageWith.eq_1]
  simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Pure.pure, Except.pure,
    bindOk, ordinary, startState, Late.merged]
  generalize hr : runFrameWith (M := Except EvmError) (fork := fork) (Meter := Meter) _ _ _ _ _ _ _ = result
  have eq : Subtype.val <$> result = .ok z := by rw [← hr]; exact eth
  cases result with
  | error => cases eq
  | ok f =>
    cases eq
    simp only [Functor.map,Except.map,bindOk]
    split
    · rename_i bad; rw [deposit] at bad; cases bad
    · rename_i good; rw [deposit] at good; cases good
      exact ⟨Nat.le_trans (gasHeld_depositCode_le deposit) (Nat.le_trans (by
        unfold rollbackOnError
        split
        · dsimp only
          split <;> first | exact LawfulGasMeter.gasHeld_rollback _ | exact Nat.le_refl _
        · exact Nat.le_refl _) f.property),rfl⟩

/-- The deposit reports the failure of the init code. -/
theorem creation_ran {held} (value : msg.value = 0) (ordinary : precompileAddress fork msg = none)
    (run : processCreateMessage fork msg t u = .ok ⟨final,held⟩) (ok : final.error = none)
    (prep : prepareCreation fork t msg.currentTarget = .ok p)
    (eth : Executes msg p u msg.gas z) : z.error = none := by
  obtain ⟨p',z',prep',eth',deposit⟩ := creation_parts value ordinary run
  cases prep.symm.trans prep'
  cases Except.ok.inj (eth.symm.trans eth')
  cases bad : z.error with
  | none => rfl
  | some err =>
    unfold depositCode at deposit
    simp only [rollbackOnError,bad,Option.isSome_some,ite_true] at deposit
    cases deposit
    simp at ok

/-- A creation that succeeds installs the bytes its init code returned, with
    the storage and the logs the source ends in. The deposit's gas, EIP-170
    and EIP-3541 can make it fail, which `ok` excludes. -/
theorem creation_installs {held} {code : List Nat}
    (value : msg.value = 0) (ordinary : precompileAddress fork msg = none)
    (run : processCreateMessage fork msg t u = .ok ⟨final,held⟩) (ok : final.error = none)
    (prep : prepareCreation fork t msg.currentTarget = .ok p)
    (eth : Executes msg p u msg.gas z)
    (agree : Agree (start msg p u msg.gas) z out)
    (ret : returnedBytes out = some (code,s'))
    (real : EthLib.Cryptography.Hash.Keccak.keccak256 z.output ≠ EMPTY_CODE_HASH) :
    ∃ runtime, bytes runtime = code ∧ codeOf final.state msg.currentTarget = .ok runtime ∧
      World msg.currentTarget s' final.state final.substate := by
  obtain ⟨p',z',prep',eth',deposit⟩ := creation_parts value ordinary run
  cases prep.symm.trans prep'
  cases Except.ok.inj (eth.symm.trans eth')
  obtain ⟨good,output,w,same⟩ := agree.returned ret
  refine ⟨z.output,output,?_⟩
  have kept : rollbackOnError p z = z := by simp [rollbackOnError,good]
  rw [kept] at deposit
  unfold depositCode at deposit
  simp only [good,Option.isSome_none,Bool.false_eq_true,ite_false] at deposit
  split at deposit
  · cases deposit; cases ok
  split at deposit
  · cases deposit; cases ok
  split at deposit
  · simp only [show fork ≥ .homestead from Late.homestead,ite_true] at deposit
    cases deposit; cases ok
  split at deposit
  · cases deposit; cases ok
  cases hs : z.state.setCode fork z.message.currentTarget z.output with
  | error e => rw [hs] at deposit; cases deposit
  | ok q =>
    rw [hs] at deposit
    cases deposit
    rw [same] at hs
    exact installed w real hs

end Osaka.Tx
