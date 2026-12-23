/- The codes of StoreExample, DestroyExample and MakeExample in frames of
   Glamsterdam. They show that the premises of that fork can hold together,
   with the state gas of EIP-8037 paid from execution gas (`Store`) and from
   the reservoir (`Make`), with the log that the system address adds for a
   transfer (`Destroy`), and with a creation within the limit of the model. -/
import BridgeExamples.MakeExample
import BridgeExamples.DestroyExample

namespace Osaka.Tx.GlamsterdamExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx Drive
open StoreExample (addr)
open Tarn hiding Address U256 Bytes32

def msg : Glamsterdam.Msg := {
  blockEnv := {
    chainId := 1, coinbase := addr, number := 1, gasLimit := 30000000,
    timestamp := 1, difficulty := 0, blockHashes := [], baseFeePerGas := fun _ => 1,
    prevRandao := fun _ => U256.toBeBytes 0, excessBlobGas := fun _ => 0,
    parentBeaconBlockRoot := fun _ => U256.toBeBytes 0, slotNumber := fun _ => 0}
  txEnv := {origin := addr, gasPrice := 1, blobVersionedHashes := fun _ => []}
  caller := addr, target := some addr, currentTarget := addr, gas := 200000,
  value := 0, data := .empty, codeAddress := some addr, code := ⟨#[0x60,1,0x5f,0x55,0]⟩,
  depth := 0, shouldTransferValue := false, isStatic := false, disablePrecompiles := false }

theorem apart : addr ≠ SYSTEM_ADDRESS := by decide +kernel

/-- `gas` is left, with nothing in the reservoir and nothing spilt. -/
def dry (gas : Nat) : StateGasMeter := ⟨gas,0,0,0,0,0⟩

/-! ### SSTORE, whose state gas comes from the gas left -/

namespace Store

def root : Glamsterdam.Frame := start msg StoreExample.tx .empty 200000
trail run : root [(2,[1],dry 199997), (3,[0,1],dry 199995)]
def stored := after (put root (3,[0,1],dry 199995))
def z := after stored
theorem trace {H : Glamsterdam.Msg → Prop} : Trace H root z :=
  run (.skip (by decide +kernel) (.last (by decide +kernel)))

def tree : Run := .pure [] (StoreExample.pre.sstore 0 1)
theorem model : Runs (callOf msg) StoreExample.pre [0x60,1,0x5f,0x55,0] tree := ⟨5,rfl⟩

theorem assumptions :
    Execution (callOf msg) StoreExample.pre [0x60,1,0x5f,0x55,0] msg StoreExample.tx .empty 200000 z true ∧
    Funded root z :=
  ⟨(trace (H := fun _ => True)).execution rfl ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩ (.inl (by decide +kernel)) _,
    (trace (H := fun _ => True)).funded⟩

/-- 97,920 of state gas for a new slot, all of it spilt. -/
theorem spilt : z.error = none ∧ z.gas.spill = 97920 ∧ z.gas.gasLeft = 89975 ∧
    (z.state.getStorage addr (U256.toBeBytes 0)).toNat = 1 := by decide +kernel

theorem agrees : Agree root z tree :=
  runs_refines_ethlib_glamsterdam assumptions.1 model apart (trace (H := fun _ => True)).small assumptions.2

end Store

/-! ### SELFDESTRUCT, whose transfer the system address logs -/

namespace Destroy
open DestroyExample (code tx pre cd tree)

def msg : Glamsterdam.Msg := {GlamsterdamExample.msg with code := DestroyExample.msg.code}
def root : Glamsterdam.Frame := start msg tx .empty 200000

trail run0 : root [(1,[768],dry 199998)]
def e1 := after (put root (1,[768],dry 199998))
trail run1 : e1 [(4,[32,5],dry 196995), (5,[0,32,5],dry 196993), (6,[0,0,32,5],dry 196991),
  (9,[512,0,0,32,5],dry 196988)]
def e2 := after (put e1 (9,[512,0,0,32,5],dry 196988))
trail run2 : e2 [(13,[512,5],dry 193879)]
def z := after (put e2 (13,[512,5],dry 193879))

theorem trace {H : Glamsterdam.Msg → Prop} : Trace H root z :=
  run0 (.skip (by decide +kernel) (run1 (.skip (by decide +kernel) (run2 (.last (by decide +kernel))))))

theorem assumptions : Execution cd pre code msg tx .empty 200000 z true ∧ Funded root z :=
  ⟨(trace (H := fun _ => True)).execution (by decide +kernel) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩
    (.inl (by decide +kernel)) _,(trace (H := fun _ => True)).funded⟩

/-- The one log of the frame is not of the account, which logged nothing. -/
theorem logged : z.error = none ∧ z.substate.logs.toList.map (·.address) = [SYSTEM_ADDRESS] ∧
    own addr z.substate = [] := by decide +kernel

theorem agrees : Agree root z tree :=
  runs_refines_ethlib_glamsterdam assumptions.1 DestroyExample.model apart
    (trace (H := fun _ => True)).small assumptions.2

end Destroy

/-! ### CREATE2, whose state gas comes from the reservoir -/

namespace Make
open MakeExample (code tx pre cd tree word at_)

def msg : Glamsterdam.Msg :=
  {GlamsterdamExample.msg with code := MakeExample.msg.code, reservoir := 1000000}
def root : Glamsterdam.Frame := start msg tx .empty 200000

/-- The meters of the factory before and after the creation, and of the child. -/
def before (gas : Nat) : StateGasMeter := ⟨gas,1000000,1000000,0,0,1000000⟩
def later (gas : Nat) : StateGasMeter := ⟨gas,813340,1000000,0,0,1000000⟩
def within (gas pool : Nat) : StateGasMeter := ⟨gas,pool,pool,0,0,pool⟩

trail run0 : root [(11,[word],before 199997), (12,[0,word],before 199995)]
def e1 := after (put root (12,[0,word],before 199995))
trail run1 : e1 [(15,[7],before 199986), (17,[10,7],before 199983), (19,[22,10,7],before 199980),
  (20,[0,22,10,7],before 199978)]
def asks := put e1 (20,[0,22,10,7],before 199978)

def b0 := opened asks
trail run2 : b0 [(3,[13311],within 185030 816400), (4,[0,13311],within 185028 816400)]
def b1 := after (put b0 (4,[0,13311],within 185028 816400))
trail run3 : b1 [(7,[2],within 185019 816400), (9,[30,2],within 185016 816400)]
def b2 := after (put b1 (9,[30,2],within 185016 816400))

def e2 := leaves asks b2
trail run4 : e2 [(22,[0,at_],later 187945), (23,[0,0,at_],later 187943), (24,[0,0,0,at_],later 187941),
  (25,[0,0,0,0,at_],later 187939), (26,[0,0,0,0,0,at_],later 187937),
  (27,[at_,0,0,0,0,0,at_],later 187934), (28,[187932,at_,0,0,0,0,0,at_],later 187932)]
def calls_ := put e2 (28,[187932,at_,0,0,0,0,0,at_],later 187932)

def c0 := inside calls_
trail run5 : c0 [(1,[768],within 184896 813340)]
def c1 := after (put c0 (1,[768],within 184896 813340))
def e3 := back calls_ c1
trail run6 : e3 [(30,[0,1,at_],later 179828), (31,[0,0,1,at_],later 179826)]
def z := after (put e3 (31,[0,0,1,at_],later 179826))

theorem trace {H : Glamsterdam.Msg → Prop} (all : ∀ m, H m) : Trace H root z :=
  run0 (.skip (by decide +kernel) (run1 (.birth (by decide +kernel) (by decide +kernel) (all _)
    (run2 (.skip (by decide +kernel) (run3 (.last (by decide +kernel)))))
    (run4 (.child (by decide +kernel) (by decide +kernel) (all _) (run5 (.last (by decide +kernel)))
      (run6 (.last (by decide +kernel))))))))

theorem assumptions : Execution cd pre code msg tx .empty 200000 z true ∧ Funded root z :=
  ⟨(trace (H := fun _ => True) fun _ => trivial).execution (by decide +kernel) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩
    (.inl (by decide +kernel)) _,(trace (H := fun _ => True) fun _ => trivial).funded⟩

/-- The initcode of ten bytes is within the limit of the model. -/
theorem small : SmallInit root z := (trace (H := fun _ => True) fun _ => trivial).small

/-- The child is there where the factory ends, and is to be deleted. -/
theorem born_and_gone : z.error = none ∧ z.gas.spill = 0 ∧
    (codeOf z.state (toAddressMasked at_)).toOption.map bytes = some MakeExample.runtime ∧
    toAddressMasked at_ ∈ z.substate.accountsToDelete := by decide +kernel

theorem agrees : Agree root z tree :=
  runs_refines_ethlib_glamsterdam assumptions.1 MakeExample.model apart small assumptions.2

end Make

end Osaka.Tx.GlamsterdamExample
