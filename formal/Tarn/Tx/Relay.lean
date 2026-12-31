/- The continuation of a packed satellite call. Both outcomes relay the
   entire buffer. In particular a zero status cannot reach RETURN. -/
import Tarn.Tx.Control
import Tarn.Tx.Open
import Tarn.Tx.Remote

namespace Tarn.Tx.PackedCall
open EVM (From frame fetch)
open DAG (relays cut)

def checked (code : List Nat) (pc target : Nat) : Bool :=
  decide (fetch code pc = some (.push target,pc+3)) &&
  decide (fetch code (pc+3) = some (.jumpi,pc+4)) &&
  EVM.isDest code target &&
  decide (fetch code target = some (.jumpdest,target+1)) &&
  relays code (cut (pc+4) []) false &&
  relays code (cut (target+1) []) true

private theorem relay {cd : TxCall} {own : Own} {code : List Nat}
    {pc : Nat} {ok : Bool} (h : relays code (cut pc []) ok = true)
    (mem : Nat → Nat) (d : List Nat) :
    From cd code (frame ⟨pc,[],mem⟩ own d)
      (if ok then output (replyBytes d) own else .reverts (replyBytes d)) := by
  have run := DAG.relays_ok (cd := cd) (ex := ⟨d,[],[]⟩) (low := []) (z := fun _ => True) h
    Kernel.noEnv own ⟨pc,[],mem⟩ trivial (fun _ => Nat.zero_lt_succ _)
    ⟨rfl,trivial,Kernel.memOk_nil' _⟩
  rw [Extra.full_ret] at run
  exact run

theorem checked_ok {cd : TxCall} {own : Own} {code : List Nat}
    {pc target : Nat} (h : checked code pc target = true)
    (mem : Nat → Nat) (ok : Bool) (d : List Nat) :
    From cd code (frame ⟨pc,[if ok then 1 else 0],mem⟩ own d)
      (if ok then output (replyBytes d) own else .reverts (replyBytes d)) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨push,jump⟩,valid⟩,dest⟩,no⟩,yes⟩ := h
  refine onward (m' := frame ⟨pc+3,[target,if ok then 1 else 0],mem⟩ own d) ?_ ?_
  · simp only [EVM.step,frame,push,EVM.execute]
  cases ok
  · exact onward (by simp only [EVM.step,frame,jump,EVM.execute,ite_true,Bool.false_eq_true,ite_false])
      (relay no mem d)
  · refine onward (m' := frame ⟨target,[],mem⟩ own d) ?_
      (onward ?_ (relay yes mem d))
    · simp [EVM.step,frame,jump,EVM.execute,valid]
    · simp only [EVM.step,frame,dest,EVM.execute]

/-- A terminal satellite is run against a blank account. The caller
    returns its outcome while retaining its own account. -/
theorem tail_ok {cd : TxCall} {code satellite : List Nat} {own : Own}
    {pc after target addr len : Nat} {mem : Nat → Nat} {ret : List Nat} {out : Outcome}
    (call : fetch code pc = some (.staticcall,after))
    (small : addr < 2^160) (plain : Precompile.ofAddr addr = none)
    (pin : cd.chain.codeAt addr = satellite) (known : satellite ≠ [])
    (safe : EVM.Satellite.independent satellite 0 = true)
    (runs : Runs (EVM.callee cd addr mem 0 len) EVM.blank satellite (EVM.ended EVM.blank out))
    (relayOk : checked code after target = true) :
    From cd code (frame ⟨pc,[W-1,addr,0,len,0,0],mem⟩ own ret) (EVM.ended own out) := by
  have shape := EVM.From.shaped (EVM.start_words _) runs
  have via (ok : Bool) (d : List Nat)
      (answer : EVM.answer (EVM.ended EVM.blank out) = some (ok,d))
      (same : (if ok then output (replyBytes d) own else .reverts (replyBytes d)) =
        EVM.ended own out) :
      From cd code (frame ⟨pc,[W-1,addr,0,len,0,0],mem⟩ own ret) (EVM.ended own out) := by
    rw [← same]
    exact step_satellite call small plain pin known safe runs answer (checked_ok relayOk _ ok d)
  cases out with
  | returns ws =>
    obtain ⟨short,words⟩ := shape
    apply via true (wordsBytes ws) (by rw [EVM.ended,EVM.answer,Kernel.flatMap_wordBytes])
    rw [replyBytes_same (by rw [wordsBytes_length]; exact short) (wordsBytes_lt ws),output_words words]
    rfl
  | raw d =>
    obtain ⟨short,odd,bytes⟩ := shape
    apply via true d rfl
    rw [replyBytes_same short bytes,output,ite_eq_right odd]
    rfl
  | reverts d =>
    obtain ⟨short,bytes⟩ := shape
    apply via false d rfl
    rw [replyBytes_same short bytes]
    rfl

end Tarn.Tx.PackedCall
