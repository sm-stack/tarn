/- A concrete creation message, proved one step at a time. It shows that the
   assumptions of `creation_installs` can hold together. -/
import Bridge.Create
import BridgeExamples.StoreExample

namespace Osaka.Tx.CreateExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample Drive
open Tarn hiding Address U256 Bytes32

def fresh := toAddressMasked 1024

/-- Init code that returns one zero byte of memory as the runtime. -/
def code : List Nat := [0x60,1,0x5f,0xf3]
def msg : Msg := {StoreExample.msg with
  target := none, currentTarget := fresh, codeAddress := none, code := ⟨#[0x60,1,0x5f,0xf3]⟩}
def cd : TxCall := callOf msg

/-- The state after preparation. -/
def p : TransactionState := match prepareCreation .fusaka tx fresh with | .ok p => p | _ => tx
theorem prepared : prepareCreation .fusaka tx msg.currentTarget = .ok p := rfl

theorem value : msg.value = 0 := rfl
theorem ordinary : precompileAddress .fusaka msg = none := rfl

def root := start msg p .empty 30000
trail run : root [(2,[1],29997), (3,[0,1],29995)]
def z := after (put root (3,[0,1],29995))
theorem trace {H : Msg → Prop} : Trace H root z := run (.last (by decide +kernel))

def final : Frame := match depositCode .fusaka tx (rollbackOnError p z) with | .ok f => f | _ => z
kernel_rfl deposited : depositCode .fusaka tx (rollbackOnError p z) = .ok final

/-- The chain accepts the creation, and the assumptions of
    `creation_installs` hold of it together. The last says that the runtime
    does not hash to the digest of empty code. The kernel evaluates EthLib's
    Keccak-256 of both. -/
theorem assumptions :
    Execution cd pre code msg p .empty 30000 z false ∧ Discipline root z ∧
    (∃ held, processCreateMessage .fusaka msg tx .empty = .ok ⟨final,held⟩) ∧ final.error = none ∧
    EthLib.Cryptography.Hash.Keccak.keccak256 z.output ≠ EMPTY_CODE_HASH := by
  have ex : Execution cd pre code msg p .empty 30000 z false :=
    (trace (H := fun _ => True)).execution rfl ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩ (.inl (by decide +kernel)) _
  exact ⟨ex,(trace (H := fun _ => True)).discipline,
    creation_runs value ordinary prepared ex.eth deposited,by decide +kernel,
    fun h => absurd (congrArg (·[0]?) h) (by decide +kernel)⟩

def tree : Run := .raw [0] pre
theorem model : Runs cd pre code tree := ⟨8,rfl⟩

/-- So the conclusion holds with nothing assumed: the new account has the
    returned byte as its code. -/
theorem installs : ∃ runtime, bytes runtime = [0] ∧ codeOf final.state msg.currentTarget = .ok runtime ∧
    World msg.currentTarget pre final.state final.substate := by
  obtain ⟨ex,guarded,⟨_,run⟩,ok,real⟩ := assumptions
  have eth : Executes msg p .empty msg.gas z := ex.eth
  have agree : Agree (start msg p .empty msg.gas) z tree :=
    no_oog_forgery_under_arbitrary_gas ex model guarded (creation_ran value ordinary run ok prepared eth)
  exact creation_installs value ordinary run ok prepared eth agree (s' := pre) rfl real

end Osaka.Tx.CreateExample
