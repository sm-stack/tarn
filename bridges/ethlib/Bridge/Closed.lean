/- A closed STATICCALL, from the caller's side. The model computes the answer
   and goes on with the whole return buffer. What a callee computes is taken
   as a hypothesis here and proved in Satellite. -/
import Bridge.StateDispatch
import Bridge.Open

namespace Osaka.Tx
open EthLib.Base EthLib.Execution.Evm Tarn.Tx
open Tarn hiding Address U256 Bytes32

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] [Exact Meter]
  [Late fork] [Metered fork Meter]

open EVM (closed blank)

/-- The step at a closed STATICCALL, whose callee ended as `child`. Where the
    model goes on, it does as EthLib does, and the callee left no effects. -/
theorem closed_child {cd : TxCall} {s : Own} {e c child : Evm fork Meter} {msg : Message fork} {a : Args}
    {k : Resume fork Meter}
    (h : StateRel (view e) e) (p : Prepared e c msg k a) (body : ChildRun c msg child)
    (target : Target cd.chain a c msg) (shut : Sealed e)
    {fuel : Nat} (satellite : Precompile.ofAddr a.addr.toNat = none → ∀ ans,
      closed (EVM.callee cd a.addr.toNat (mem e.memory) a.src.toNat a.len.toNat)
        (cd.chain.codeAt a.addr.toNat) fuel (EVM.start blank) = some ans →
      ans = told (some child) ∧ effects child = effects (initial c msg)) :
    let next := EVM.frame (a.after e child) s (bytes child.output)
    EVM.step cd (bytes e.code) (state e s) = .stuck ∨
    (EVM.step cd (bytes e.code) (state e s) = .next next ∧ effects child = effects (initial c msg)) ∨
    ∃ input code back, EVM.step cd (bytes e.code) (state e s) = .invoke input code back ∧
      ∀ ans, closed input code fuel (EVM.start blank) = some ans →
        back ans = next ∧ effects child = effects (initial c msg) := by
  obtain ⟨dec,full⟩ := shut
  rw [p.stack] at full
  have gas : a.gas.toNat = W - 1 := Option.some.inj full
  dsimp only
  rw [steps (EVM.fetch_stock dec)]
  simp only [EVM.execute,EVM.ofStock,state,EVM.frame,view,p.stack,Args.stack,List.map_cons,gas,ne_eq,
    not_true_eq_false,ite_false,Args.after,EVM.reply_eq]
  by_cases high : 2^160 ≤ a.addr.toNat
  · exact .inl (ite_eq_left high)
  rw [ite_eq_right high]
  unfold Target at target
  cases hp : Precompile.ofAddr a.addr.toNat with
  | some pre =>
    rw [hp] at target
    obtain ⟨addr,enabled,t,run,oracle⟩ := target
    obtain ⟨err,output,empty,safe⟩ := precompile_result_effects body (by rw [p.target]; rfl)
      p.zero addr enabled run
    refine .inr (.inl ⟨?_,safe⟩)
    rw [← err, ← output, input_eq h p] at oracle
    simp only [oracle,status]
    cases he : child.error.isNone with
    | true => simp only [ite_true]; rfl
    | false => simp only [Bool.false_eq_true,ite_false,empty he]; rfl
  | none =>
    dsimp only
    cases hc : cd.chain.codeAt a.addr.toNat with
    | nil => exact .inl rfl
    | cons b rest =>
      refine .inr (.inr ⟨_,_,_,rfl,fun ans run => ?_⟩)
      obtain ⟨rfl,safe⟩ := satellite hp ans (by rw [hc]; exact run)
      refine ⟨?_,safe⟩
      simp only [told,status]
      rcases Bool.eq_false_or_eq_true child.error.isNone with ok | ok <;>
        simp only [ok,Bool.false_eq_true,ite_true,ite_false] <;> rfl

end Osaka.Tx
