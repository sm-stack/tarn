/- Resume a closed STATICCALL with the whole return buffer. The satellite
   proof is supplied by the stock simulation, never an open reply oracle. -/
import Bridge.StateDispatch

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx
open Tarn hiding Address U256 Bytes32

/-- The boundaries that StateRun relates to EthLib. A question joins with
    its step. Until then no theorem of the bridge speaks about it. -/
def Known : Boundary → Prop
  | .done _ | .ask .gas .. => True
  | _ => False

theorem closed_child {cd : TxCall} {s : Own} {e c child : Frame} {msg : Msg} {a : Args} {k : Resume}
    (h : StateRel (view e) e) (p : Prepared e c msg k a) (body : ChildRun c msg child)
    (target : Target cd.chain a c msg)
    {fuel : Nat} (satellite : Precompile.ofAddr a.addr.toNat = none →
      ∀ out, exec (a.input e cd.chain) (cd.chain.codeAt a.addr.toNat) fuel
        ⟨0,[],fun _ => 0⟩ = some out →
        child.error = failure out ∧ bytes child.output = payload out ∧
          (effects child = effects (initial c msg)))
    {b : Boundary} (known : Known b)
    (dec : AtCall e)
    (hr : segment cd (bytes e.code) (fuel+1) (state e s) = some b) :
    segment cd (bytes e.code) fuel ⟨a.after e child,s,bytes child.output⟩ = some b ∧
      effects child = effects (initial c msg) := by
  change decode _ = _ at dec
  rw [segment, Tarn.Tx.step] at hr
  simp only [fetch, decodeAt, state, view, dec, Tarn.Tx.execute, baseStep,
    p.stack, Args.stack, List.map_cons] at hr
  by_cases gas : a.gas.toNat = W - 1
  case neg =>
    rw [ite_eq_right gas] at hr
    by_cases small : a.addr.toNat < 2^160
    · rw [ite_eq_left small] at hr; cases hr; cases known
    · rw [ite_eq_right small] at hr; cases hr
  rw [ite_eq_left gas] at hr
  by_cases opened : isOpen cd a.addr.toNat = true
  · rw [ite_eq_left opened] at hr; cases hr
  · rw [ite_eq_right opened] at hr
    simp only [execI,baseRet] at hr
    simp only [gas, ne_eq, not_true_eq_false, ↓reduceIte] at hr
    by_cases high : a.addr.toNat ≥ 2^160
    · rw [ite_eq_left high] at hr; cases hr
    rw [ite_eq_right high] at hr
    unfold Target at target
    cases hp : Precompile.ofAddr a.addr.toNat with
    | some pre =>
      rw [hp] at target hr
      obtain ⟨addr,enabled,t,run,oracle⟩ := target
      obtain ⟨err,output,empty,safe⟩ := precompile_result_effects body (by rw [p.target]; rfl)
        p.zero addr enabled run
      refine ⟨?_,safe⟩
      rw [← err, ← output, input_eq h p] at oracle
      simp only [oracle] at hr
      cases he : child.error.isNone with
      | true =>
        simp only [he, ↓reduceIte,liftStep,Option.getD] at hr
        have cap (l : List Nat) (o n : Nat) (m : Nat → Nat) :
            copyBytes l o (min n l.length) m = copyBytes l o n m := by
          unfold copyBytes; rw [Nat.min_assoc, Nat.min_self]
        rw [cap] at hr
        simp only [Args.after, status, he, ↓reduceIte]
        exact hr
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte,liftStep,Option.getD] at hr
        have copy : copyBytes (bytes child.output) a.dst.toNat a.cap.toNat (mem e.memory) =
            mem e.memory := by
          rw [empty he]
          funext i
          simp [copyBytes]
          omega
        simp only [Args.after, status, he, Bool.false_eq_true, ↓reduceIte, copy]
        rw [empty he]
        exact hr
    | none =>
      simp only [hp] at hr
      by_cases empty : (cd.chain.codeAt a.addr.toNat).isEmpty = true
      · simp only [empty, ↓reduceIte] at hr; cases hr
      simp only [empty, Bool.false_eq_true, ↓reduceIte,liftStep] at hr
      split at hr
      · rename_i y hy
        have eq := satellite hp y hy
        refine ⟨?_,eq.2.2⟩
        unfold Args.after status
        rw [eq.1,eq.2.1]
        cases y <;> exact hr
      · cases hr

end Osaka.Tx
