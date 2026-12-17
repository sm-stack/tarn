import Adder.Core

namespace Adder.Core
open Surface

variable {α β σ : Type}

theorem runRet (a : α) (cd : Call) : (ret a : View α) cd = pure a := by unfold ret; rfl

theorem runSeq (x : View α) (k : α → View β) (cd : Call) :
    seq x k cd = (x cd >>= fun a => k a cd) := by unfold seq; rfl

theorem runFail (data : List Nat) (cd : Call) :
    (fail data : View α) cd = throw data := by unfold fail; rfl

theorem runReq (ok : Bool) (data : List Nat) (cd : Call) :
    (req ok data : View Unit) cd = (if !ok then throw data else pure ()) := by
  unfold req; split <;> rfl

theorem runBranch (p : Prop) [Decidable p] (x y : View α) (cd : Call) :
    branch p x y cd = (if p then x cd else y cd) := by unfold branch; split <;> rfl

theorem runSeqStep (x : View (LoopStep σ)) (k : σ → View (LoopStep σ)) (cd : Call) :
    seqStep x k cd = (x cd >>= fun st =>
      (match st with | .cont s => k s | .brk s => pure (.brk s)) cd) := by
  unfold seqStep; rfl

theorem runLoop (n : Nat) (init : σ) (step : Nat → σ → View (LoopStep σ)) (cd : Call) :
    forLoop n init step cd = forIn (m := May) [0:n] init (fun i s =>
      step i s cd >>= fun st => (match st with
        | .cont t => (pure (.yield t) : View (ForInStep σ))
        | .brk t => pure (.done t)) cd) := by
  unfold forLoop; rfl

theorem runCall (x : May α) (cd : Call) : (call x : View α) cd = x := by
  cases x <;> rw [call.eq_def] <;> rfl

theorem runNew (n : Nat) (v : α) (cd : Call) :
    (arrNew n v : View _) cd = pure (Array.replicate n v) := by unfold arrNew; rfl

theorem runGet [Inhabited α] (a : Array α) (i : Nat) (cd : Call) :
    (arrGet a i : View _) cd = Checked.get a i := by
  unfold arrGet Checked.get; split <;> rfl

theorem runSet (a : Array α) (i : Nat) (v : α) (cd : Call) :
    (arrSet a i v : View _) cd = Checked.set a i v := by
  unfold arrSet Checked.set; split <;> rfl

theorem runTable (a : Array Nat) (i : Nat) (cd : Call) :
    (tableGet a i : View _) cd = Checked.get a i := by
  unfold tableGet Checked.get; split <;> rfl

theorem runWord (off : Nat) (cd : Call) :
    (callWord off : View Nat) cd = pure (cd.word off) := by unfold callWord; rfl

theorem runSize (cd : Call) : (callSize : View Nat) cd = pure (dataSize cd) := by unfold callSize; rfl

theorem runValue (cd : Call) : (callValue : View Nat) cd = pure (Adder.callValue cd) := by
  unfold callValue; rfl

theorem runHash (xs : List Nat) (cd : Call) :
    (hash xs : View Nat) cd = pure (keccak cd xs) := by unfold hash; rfl

theorem runPrecompile (p : Precompile) (xs : List Nat) (cd : Call) :
    (precompile p xs : View _) cd = pure (precompileWord cd p xs) := by unfold precompile; rfl

end Adder.Core
