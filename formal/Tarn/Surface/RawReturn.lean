/-
A checked exit for an entry that returns a fixed number of bytes, which
need not be a whole number of words. The words lie at 0 in memory and the
RETURN takes the first `n` bytes of them. What the call returns is stated
by `RawReturn.result` in `Tarn/DynamicReturnDef.lean`. No method of an ABI
table returns so.
-/
import Lean
import Tarn.Proof.CountedReturn

namespace Tarn.Kernel.RawReturn

/-- The bytes that the type of an entry says it returns. -/
def bytes? (entry : Lean.Name) : Lean.MetaM (Option Nat) := do
  let type := (← Lean.getConstInfo entry).type.getForallBody
  let some t := type.find? (·.isAppOfArity ``Surface.RawReturn 1) | return none
  let n ← Lean.Meta.whnf t.appArg!
  let some n := n.rawNatLit? <|> n.nat? | throwError "{entry}: RawReturn takes a literal number of bytes"
  return some n

def program (n : Nat) : List Instr := [.push n, .push 0]

def check (n μ : Nat) (c : Ctx) (s : CState) : Bool :=
  decide (n ≤ 32 * c.outs.length) &&
    checkOuts μ c s.mem 0 c.outs &&
    match Rom.trace c (program n) s.pc with
    | some pc => c.instr pc == some (.ret,1)
    | none => false

theorem taken (m : Nat → Nat) (n k : Nat) (h : n ≤ 32 * k) :
    (wordsBytes (readWords m 0 k)).take n = bytesAt m 0 n := by
  rw [← bytesAt_words, ← Nat.add_sub_of_le h, bytesAt_add]
  exact List.take_left' (bytesAt_length m n 0)

variable {μ n : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
  {m : Machine} {s : CState}

theorem sound [Modulus μ] (hc : CtxOk g c) (ok : check n μ c s = true)
    (hm : StateOk μ cd L env g s m) :
    Reaches cd c.code m (result n (.returns (c.outs.map (den μ cd L env g)))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨size,outs⟩,trace⟩ := ok
  split at trace
  · rename_i last ht
    have ret := eq_of_beq trace
    have read := checkOuts_sound hc hm.2.2 c.outs 0 outs
    rw [← hm.1] at ht
    apply Rom.Block.back hc (back_reaches cd c.code _)
      (.cons (t := n::m.stack) (n := m.mem) (fun _ _ => rfl) <|
        .cons (t := 0::n::m.stack) (n := m.mem) (fun _ _ => rfl) .nil) ht
    apply reaches_done
    simp only [step, instr_decode hc ret, execI, ← read, result]
    split
    · rw [CountedReturn.takeWords _ _ _ _ (by omega)]
    · rw [taken _ _ _ size]
  · cases trace

theorem last_held [Modulus μ] (hc : CtxOk g c) (ok : check n μ c s = true)
    (hm : StateOk μ cd L env g s m) {reqs} (hr : Held μ cd L env g reqs) :
    Reaches cd c.code m (result n (outcomeOf μ cd L env g c.outs (upReqs reqs))) := by
  rw [outcomeOf_held hr]
  exact sound hc ok hm

theorem last_asked [Modulus μ] (hc : CtxOk g c) (ok : check n μ c s = true)
    (hm : StateOk μ cd L env g s m) {reqs} (hr : Asked μ cd L env g reqs) :
    Reaches cd c.code m (result n (outcomeOf μ cd L env g c.outs reqs)) := by
  rw [outcomeOf_asked hr]
  exact sound hc ok hm

theorem refused {reqs data outs} (hf : Refused μ cd L env g reqs data) :
    result n (outcomeOf μ cd L env g outs reqs) = .reverts data := by
  rw [outcomeOf_refused hf]; rfl

theorem revert_at {reqs data outs code} (hf : FailsAt μ cd L env g reqs data)
    (h : Reaches cd code m (.reverts data)) :
    Reaches cd code m (result n (outcomeOf μ cd L env g outs (upReqs reqs))) := by
  rw [outcomeOf_failsAt hf]; exact h

theorem revert_asked {reqs data outs code} (hf : Refused μ cd L env g reqs data)
    (h : Reaches cd code m (.reverts data)) :
    Reaches cd code m (result n (outcomeOf μ cd L env g outs reqs)) := by
  rw [refused hf]; exact h

end Tarn.Kernel.RawReturn
