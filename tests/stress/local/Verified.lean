import CheckChild
import FirstSite
import SecondSite
import BadReturn
import BadQuiet
import BadBody

open Tarn Tarn.Tx Tarn.Tx.DAG Tarn.Kernel Tarn.Tx.Procedure.ArrayCall.Local Probe

namespace Verified
-- Keep elaboration from evaluating the concrete loops during composition.
attribute [local irreducible] first second
set_option maxHeartbeats 220000
set_option maxRecDepth 4096

def initial : Env := {word := fun _ => 8, arr := fun _ => bytesAt (fun _ => 0) 0 256}
def middle : Grow := .poke 0 6 4 6 21 (.done 5)
def result : Tail := fun e => output (contents e)
def lastCall (cd : TxCall) := second.eval (value outer cd) cd {} result
def between (cd : TxCall) := middle.eval (value outer cd) cd {} (lastCall cd)
def program (cd : TxCall) := first.eval (value outer cd) cd {} (between cd)

theorem bytecode (cd : TxCall) (own : Own) :
    Runs cd own code (program cd initial own) := by
  have way := way_ok (l := caller) (code := code) (base := 0) (cd := cd) outerValid
  have run : Going outer w (.first 0) (5 : Nat) code cd {} (cut 0 []) (initial = ·) (program cd) := by
    have step0 : (caller.way w code 0).go (cut 0 []) = some jumpOne := by decide +kernel
    refine way.go rfl step0 ?_
    refine Site.call (r := one) (ex := {}) (t := resumeAt 11)
      outerValid words words childOk innerValid rfl firstOk (by decide +kernel)
      [] (initial = ·) (between cd) (by rintro _ rfl; exact ⟨Low.nil,bytesAt_length ..,rfl⟩) ?_
    have step1 : (caller.way w code 0).go (resumeAt 11) =
        some (cut 15 [.lit 0,.lit 7,.lit 42]) := by decide +kernel
    refine way.go rfl step1 ?_
    refine poke_ok (d := 0) (i := 6) (x := 21) (a := 6) (cap := 256) (t := resumeAt 16)
      (k := lastCall cd) outerValid words words (by decide +kernel) ?_ ?_ ?_
    · intro e h _ _ _
      refine ⟨.inl rfl, Nat.zero_le _, ?_, ?_⟩
      · rw [show value outer cd e 6 = 0 from den_num _ _ _ _ _ (c := 0) rfl]; rfl
      · rw [show value outer cd e 6 = 0 from den_num _ _ _ _ _ (c := 0) rfl, h.2.1]
        decide
    · intro e h
      rw [h.2.1]
      decide
    have step2 : (caller.way w code 0).go (resumeAt 16) = some jumpTwo := by decide +kernel
    refine way.go rfl step2 ?_
    refine Site.call (r := two) (ex := {}) (t := resumeAt 25)
      outerValid words words childOk innerValid rfl secondOk (by decide +kernel) [] _ result ?_ ?_
    · rintro _ ⟨a,h,rfl⟩
      exact ⟨Low.nil,(splice_length ..).trans h.2.1,h.2.2⟩
    have step3 : (caller.way w code 0).go (resumeAt 25) =
        some (cut 31 [.lit 0,.lit 256]) := by decide +kernel
    refine way.go rfl step3 ?_
    intro e owner m h _ at_ held
    have bytes := held.2.1
    rw [h.2.1] at bytes
    unfold result
    rw [Extra.full_ret,← bytes,output_mem]
    have stack : m.stack = [0,256] := by
      obtain ⟨x,xs,a,hx,rest⟩ := rel_cons at_.2.1
      obtain ⟨y,ys,b,hy,last⟩ := rel_cons rest
      cases ys <;> try contradiction
      exact a.trans (congr (congrArg List.cons hx) (b.trans (congrArg (· :: []) hy)))
    refine ⟨1,step_done (i := .ret) (pc := 32) (out := .returns (readWords m.mem 0 8)) ?_ ?_⟩
    · rw [at_.1]; rfl
    · simp only [execI,stack]; rfl
  have init : Held outer cd (.first 0) (5 : Nat) initial (fun _ => 0) := by
    refine ⟨⟨?_,nofun⟩,?_,fun _ => nofun,nofun⟩
    · change value outer cd initial 5 = 0 + (contents initial).length
      rw [show (contents initial).length = 256 from bytesAt_length ..]
      exact den_num _ _ _ _ _ (c := 256) rfl
    · rw [show (contents initial).length = 256 from bytesAt_length ..]; rfl
  exact run initial own ⟨0,[],fun _ => 0⟩ rfl (fun _ => by change 8 < W; decide +kernel)
    ⟨rfl,trivial,memOk_nil' _⟩ init

/-- info: 'Tarn.Tx.Procedure.ArrayCall.Local.Site.call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Site.call
/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms bytecode

end Verified
