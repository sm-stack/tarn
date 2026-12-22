/- Review the source in Contracts, the runtimes in Programs, and the
   gasless Runs relation in Tarn/Machine. No assumptions on replies, pre-state
   or calldata. This does not relate the model to an external EVM. -/
import Test.Tx.Relay
import Test.Tx.Diamonds
import Test.Tx.StdDo

namespace Tarn.Tx
open EVM (From)

private def closedTail : Tail := fun _ => .halts

theorem transfer_runs (cd : TxCall) (pre : Own) :
    Runs cd pre transferCode (transfer cd pre) := by
  rw [transfer_normalized closedTail]
  refine check_sound transfer_checked closedTail (Env.start cd pre 0) ?_
  simp [transferPlan, Plan.Ready, Plan.Needs]

theorem withdraw_runs (cd : TxCall) (pre : Own) :
    Runs cd pre withdrawCode (withdraw cd pre) := by
  rw [withdraw_normalized closedTail]
  refine check_sound withdraw_checked closedTail (Env.start cd pre 0) ?_
  simp [withdrawPlan, withdrawPlanWith, release, Plan.Ready, Plan.Needs]

theorem balanceDelta_runs (cd : TxCall) (pre : Own) :
    Runs cd pre deltaCode (balanceDelta cd pre) := by
  rw [balanceDelta_normalized closedTail]
  exact checkSegments_sound delta_segments_checked closedTail (Env.start cd pre 0)
    (by simp [deltaPath, Segments.Ready, Plan.Ready, Plan.Needs, deltaRequest, deltaEnd])

def copyResult (cd : TxCall) (pre : Own) : Run :=
  .ask (.static (cd.toCall 0 % 2^160) (W-2) []) pre fun r =>
    if 33 ≤ r.2.length then .pure [loadWord (fun i => (r.2.drop 1).getD i 0) 0 % W] pre
    else .halts

-- Nothing is assumed of the target. It may be a precompile or a satellite.
theorem copy_runs (cd : TxCall) (pre : Own) :
    Runs cd pre copyCode (copyResult cd pre) := by
  have eq : copyPlan.den closedTail (Env.start cd pre 0) = copyResult cd pre := by
    simp only [copyResult, copyPlan, Plan.den, Plan.eval, SymStore.den, Sym.den, Mem.den, Env.start, Env.reply,
      Input.den, bytesAt, Nat.mod_mod, Option.toList, List.map_cons, List.map_nil, ite_true, ite_self]
    apply congrArg (RunWith.ask _ _)
    funext r
    split
    · rw [copied_word (r.2.drop 1) 32 _ (by simp; omega)]
    · rfl
  rw [← eq]
  refine check_sound copy_checked closedTail (Env.start cd pre 0) ?_
  simp [copyPlan, Plan.Ready, Plan.Needs, Env.start]

theorem loop_calls_sound (cd : TxCall) (n : Nat) (pre : Own) (d : List Nat) (hn : n < W) :
    From cd batchCode ⟨2, [n], fun _ => 0, pre, d⟩ (repeatCalls cd.sender n pre) := by
  induction n generalizing pre d with
  | zero =>
    exact check_sound batch_checked (loopTail cd.sender) (Env.start cd pre 0 d)
      (by simp [batchPlan, countedPlan, Plan.Ready, Plan.Needs, Sym.den, Env.start])
  | succ n ih =>
    have small := Nat.mod_eq_of_lt (show n < W by omega)
    rw [← countedPlan_den 2 .caller cd pre _ d hn (sender_mask cd)]
    refine check_sound batch_checked (loopTail cd.sender) (Env.start cd pre (n+1) d) ?_
    simp [batchPlan, countedPlan, Plan.Ready, Plan.Needs, Sym.den, SymStore.den,
      loopTail, Frame.den, EVM.frame, Mem.den, Env.start, Env.reply, Env.success, SymStore.gen,
      small, ih _ _ (by omega)]

theorem batchCall_runs (cd : TxCall) (pre : Own) :
    Runs cd pre batchCode (batchCall cd pre) := by
  simp only [batchCall_normalized, batchPlan,
    countedPlan_den 2 .caller cd pre _ [] (cd.toCall.word_lt 0) (sender_mask cd)]
  apply onward (m' := ⟨1, [0], fun _ => 0, pre, []⟩) (by rfl)
  exact onward (by rfl) (loop_calls_sound cd (cd.toCall 0) pre [] (cd.toCall.word_lt 0))

end Tarn.Tx

namespace Tarn.Tx.Relay
open EVM (From)

theorem relay_runs (cd : TxCall) (pre : Own) :
    Runs cd pre code (relay cd pre) := by
  have h := checkSegments_sound dispatch_checked (resumeLoop cd) (Env.start cd pre 0)
    (by simp [dispatch, Segments.Ready, Plan.Ready, Plan.Needs, diamond, arm,
      continuation, Sym.den, Env.start, Env.success, Env.reply, SymStore.gen, pending,
      resumeLoop, joined, Frame.den, EVM.frame, Mem.den, payload, SymStore.den,
      notifications_sound cd _ _ _ (cd.toCall.word_lt 0)])
  unfold Runs relay
  cases hs : cd.static <;> by_cases routeFlag : cd.toCall 32 = 0 <;>
    simp [dispatch, Segments.start, entry, Segments.den, Plan.den, Plan.eval, diamond,
      arm, continuation, pending, Env.start, Env.success, Env.reply, SymStore.gen,
      resumeLoop, joined, Frame.den, EVM.frame, Mem.den, payload, Sym.den, SymStore.den, Input.den,
      Kernel.bytesAt_word, Kernel.loadWord_store_same, message, routeFlag, hs] at h ⊢
  all_goals try exact h
  all_goals
    refine Eq.mp (congrArg (From cd code _) ?_) h
    apply congrArg (RunWith.ask _ _)
    funext r
    cases r <;> rfl

end Tarn.Tx.Relay

namespace Tarn.Tx.Diamonds

theorem eight_runs (cd : TxCall) (pre : Own) : Runs cd pre (code 8 0) (.pure [] pre) := by
  have h := meaning 8 0 (Env.start cd pre 0) (fun _ => .halts) (code 8 0)
  have proof := checkSegments_sound eight_checked _ _ h.1
  rw [h.2.1] at proof
  exact proof

end Tarn.Tx.Diamonds
