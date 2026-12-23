/- One concrete frame that reads its balance, copies the code of another
   account and destroys itself. The account is older than the transaction,
   so it keeps code and storage and sends what it holds. -/
import BridgeExamples.StoreExample

namespace Osaka.Tx.DestroyExample
open EthLib.Base EthLib.Execution.Evm EthLib.Execution.State Tarn.Tx StoreExample Drive
open ReentryExample (other hash otherHash)
open Tarn hiding Address U256 Bytes32

/-- BALANCE of the own address, EXTCODECOPY of 512 and SELFDESTRUCT to it. -/
def code : List Nat := [0x30,0x31,0x60,0x20,0x5f,0x5f,0x61,2,0,0x3c,0x61,2,0,0xff]
def msg : Msg := {StoreExample.msg with code := ⟨(code.map UInt8.ofNat).toArray⟩}
def tx : TransactionState := {ReentryExample.tx with
  accountWrites := ((∅ : Std.ExtTreeMap Address (Option Account)).insert other
    (some ⟨1,0,otherHash⟩)).insert addr (some ⟨1,5,hash⟩)}
def cd : TxCall := callOf msg
def pre : Own := ⟨⟨fun _ => 0,fun _ => 0,5⟩,[]⟩
def root := start msg tx .empty 200000

trail run0 : root [(1,[768],199998)]
def e1 := after (put root (1,[768],199998))
trail run1 : e1 [(4,[32,5],197395), (5,[0,32,5],197393), (6,[0,0,32,5],197391), (9,[512,0,0,32,5],197388)]
def e2 := after (put e1 (9,[512,0,0,32,5],197388))
trail run2 : e2 [(13,[512,5],194779)]
def z := after (put e2 (13,[512,5],194779))

theorem trace {H : Msg → Prop} : Trace H root z :=
  run0 (.skip (by decide +kernel) (run1 (.skip (by decide +kernel) (run2 (.last (by decide +kernel))))))

def tree : Run := .ask (.balance 768) pre fun _ => .ask (.code 512) pre fun _ => .destroys 512 pre

theorem model : Runs cd pre code tree :=
  ⟨2,_,rfl,fun _ => ⟨5,_,rfl,fun _ => ⟨2,rfl⟩⟩⟩

theorem assumptions : Execution cd pre code msg tx .empty 200000 z true ∧ Funded root z :=
  ⟨(trace (H := fun _ => True)).execution (by decide +kernel) ⟨fun _ => rfl,fun _ => rfl,rfl,rfl⟩
    (.inl (by decide +kernel)) _,(trace (H := fun _ => True)).funded⟩

theorem agrees : Agree root z tree := runs_refines_ethlib_fusaka assumptions.1 model assumptions.2

/-- EthLib's own numbers. The account is not one of those to delete. -/
theorem sent : z.error = none ∧ (z.state.getAccount addr).balance = 0 ∧
    (z.state.getAccount other).balance = 5 ∧ ¬ addr ∈ z.substate.accountsToDelete := by
  decide +kernel

/-- BALANCE of the own account is the one the model holds. -/
theorem answered : ∃ a f, Quiet root a ∧ Answered pre a f (.balance 768) 5 := by
  obtain ⟨a,f,n,path,w,answered,_⟩ := agrees
  have msg := (path.reach.keeps (b := addr)).1
  have five : n = 5 := own_balance (cd := cd) ((env _ _ _ _).move msg) (msg ▸ w) answered
  exact ⟨a,f,path,five ▸ answered⟩

/-- A tree in which the account keeps its balance is refused. -/
theorem refuted : ¬ Agree root z (.ask (.balance 768) pre fun _ => .ask (.code 512) pre fun _ => .pure [] pre) := by
  rintro ⟨_,f,_,_,_,_,m1,_,g,_,_,_,_,m2,_,_,w,_⟩
  have eq := w.balance
  rw [m2,m1] at eq
  exact absurd (eq.trans (congrArg BitVec.toNat sent.2.1)) (by decide)

end Osaka.Tx.DestroyExample
